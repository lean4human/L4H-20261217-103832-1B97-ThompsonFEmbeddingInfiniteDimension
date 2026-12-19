-- From wanghuan-520, CC BY 4.0. See README.md.
import FiniteImages
import Mathlib.GroupTheory.Solvable

open scoped commutatorElement

namespace ThompsonFinite

theorem commute_of_metabelian_relations {G : Type*} [Group G] (x y : G)
    (first : Commute y (shifted x y 1)) (second : Commute y (shifted x y 2))
    (metabelian : ∀ a b c d : G, Commute ⁅a,b⁆ ⁅c,d⁆) :
    Commute x y := by
  let z := y * x⁻¹
  let v := ⁅x,z⁆
  have h1 : shifted x y 1 = x * z * x⁻¹ := by simp [shifted, z]
  have h2 : shifted x y 2 = x * shifted x y 1 * x⁻¹ := shifted_succ x y 1
  have hv : shifted x y 2 * (shifted x y 1)⁻¹ = x * v * x⁻¹ := by
    rw [h2, h1]
    dsimp [v, commutatorElement_def]
    group
  have hc := second.mul_right first.inv_right
  rw [hv] at hc
  have ha : Commute (x⁻¹ * y * x) v := by
    have h := congrArg (fun t : G => x⁻¹ * t * x) hc.eq
    change (x⁻¹ * y * x) * v = v * (x⁻¹ * y * x)
    calc
      _ = x⁻¹ * (y * (x * v * x⁻¹)) * x := by group
      _ = x⁻¹ * ((x * v * x⁻¹) * y) * x := h
      _ = _ := by group
  have hd : Commute ⁅x⁻¹,y⁆ v := metabelian _ _ _ _
  have he : y = ⁅x⁻¹,y⁆⁻¹ * (x⁻¹ * y * x) := by
    simp only [commutatorElement_def]
    group
  have hcy : Commute y v := he ▸ (hd.inv_left.mul_left ha)
  have hz : z = v⁻¹ * shifted x y 1 := by
    rw [h1]
    dsimp [v, commutatorElement_def]
    group
  have hyz : Commute y z := by
    rw [hz]
    exact hcy.inv_right.mul_right first
  have he' : y * (y * x⁻¹) = y * (x⁻¹ * y) := by
    simpa only [z, ← mul_assoc] using hyz.eq
  exact Commute.inv_left_iff.mp (show Commute x⁻¹ y from (mul_left_cancel he').symm)

theorem generators_commute_of_metabelian {G : Type*} [Group G]
    (f : ThompsonF →* G) (hm : derivedSeries G 2 = ⊥) :
    Commute (f genX) (f genY) := by
  have first : shifted (f genX) (f genY) 1 = f (genX * genY * (genX ^ 2)⁻¹) := by
    simp [shifted]
    group
  have second : shifted (f genX) (f genY) 2 = f (genX ^ 2 * genY * (genX ^ 3)⁻¹) := by
    simp [shifted]
    group
  apply commute_of_metabelian_relations _ _ (first.symm ▸ rel_one.map f)
    (second.symm ▸ rel_two.map f)
  intro a b c d
  apply commutatorElement_eq_one_iff_commute.mp
  apply Subgroup.mem_bot.mp
  rw [← hm]
  exact Subgroup.commutator_mem_commutator
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top d))

theorem all_images_commute_of_generators {G : Type*} [Group G]
    (f : ThompsonF →* G) (hab : Commute (f genX) (f genY)) (a b : ThompsonF) :
    Commute (f a) (f b) := by
  have generator_commutes (i j : Bool) :
      Commute (f (PresentedGroup.of (rels := thompsonRelations) i))
        (f (PresentedGroup.of j)) := by
    cases i <;> cases j
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  have center_on_generators (i : Bool) (y : ThompsonF) :
      Commute (f (PresentedGroup.of i)) (f y) := by
    let H := (Subgroup.centralizer {f (PresentedGroup.of i)}).comap f
    have hm := PresentedGroup.generated_by thompsonRelations H (fun j =>
      Subgroup.mem_centralizer_iff.mpr (by
        intro z hz
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact (generator_commutes i j).eq)) y
    exact Subgroup.mem_centralizer_iff.mp hm _ (Set.mem_singleton _)
  let H := (Subgroup.centralizer {f b}).comap f
  have ha := PresentedGroup.generated_by thompsonRelations H (fun j =>
    Subgroup.mem_centralizer_iff.mpr (by
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact (center_on_generators j b).symm.eq)) a
  exact (show Commute (f b) (f a) from
    Subgroup.mem_centralizer_iff.mp ha _ (Set.mem_singleton _)).symm

theorem derived_series_stabilizes :
    derivedSeries ThompsonF 1 = derivedSeries ThompsonF 2 := by
  let D := derivedSeries ThompsonF 2
  let f := QuotientGroup.mk' D
  have hm : derivedSeries (ThompsonF ⧸ D) 2 = ⊥ := by
    rw [← map_derivedSeries_eq (f := f) (QuotientGroup.mk'_surjective D)]
    apply le_bot_iff.mp
    rintro _ ⟨a, ha, rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff a).mpr ha)
  apply le_antisymm ?_ (derivedSeries_antitone (G := ThompsonF) (show 1 ≤ 2 by decide))
  change ⁅(⊤ : Subgroup ThompsonF), ⊤⁆ ≤ D
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  apply (QuotientGroup.eq_one_iff _).mp
  change f ⁅a,b⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr
    (all_images_commute_of_generators f (generators_commute_of_metabelian f hm) a b)

theorem commutator_in_solvable_kernel {G : Type*} [Group G] [Group.IsSolvable G]
    (f : ThompsonF →* G) : f ⁅genX, genY⁆ = 1 := by
  have stable (n : ℕ) : derivedSeries ThompsonF (n+1) = derivedSeries ThompsonF 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [derivedSeries_succ, ih]
      exact derived_series_stabilizes.symm
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  have hn' : derivedSeries G (n+1) = ⊥ := by simp [derivedSeries_succ, hn]
  have hm : ⁅genX, genY⁆ ∈ derivedSeries ThompsonF (n+1) := by
    rw [stable]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact Subgroup.mem_bot.mp (hn' ▸ (map_derivedSeries_le_derivedSeries f (n+1)
    (Subgroup.mem_map_of_mem f hm)))

theorem no_embedding_into_residually_solvable {G : Type} [Group G]
    (separates : ∀ g : G, g ≠ 1 → ∃ (N : Type) (_ : Group N)
      (_ : Group.IsSolvable N) (q : G →* N), q g ≠ 1)
    (f : ThompsonF →* G) : ¬ Function.Injective f := by
  intro hf
  have h : f ⁅genX, genY⁆ ≠ 1 := by
    intro he
    exact generator_commutator_ne_one (hf (he.trans (map_one f).symm))
  obtain ⟨N, _, _, q, hq⟩ := separates _ h
  exact hq (commutator_in_solvable_kernel (q.comp f))

end ThompsonFinite

#print axioms ThompsonFinite.commute_of_metabelian_relations

#print axioms ThompsonFinite.derived_series_stabilizes
#print axioms ThompsonFinite.commutator_in_solvable_kernel
#print axioms ThompsonFinite.no_embedding_into_residually_solvable
