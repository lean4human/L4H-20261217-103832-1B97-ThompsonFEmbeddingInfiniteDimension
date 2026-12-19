import SolvableImages
import Mathlib.GroupTheory.IsPerfect

open scoped commutatorElement

namespace ThompsonFinite

theorem derived_subgroup_isPerfect : Group.IsPerfect (derivedSeries ThompsonF 1) := by
  rw [Subgroup.isPerfect_iff, ← derivedSeries_succ]
  exact derived_series_stabilizes.symm

theorem derived_subgroup_ne_bot : derivedSeries ThompsonF 1 ≠ ⊥ := by
  intro equality
  have member : ⁅genX, genY⁆ ∈ derivedSeries ThompsonF 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [equality] at member
  exact generator_commutator_ne_one (Subgroup.mem_bot.mp member)

/-- The image of the first derived subgroup lies in the kernel of each finite quotient. -/
theorem derived_subgroup_le_finite_kernel {Q : Type*} [Group Q] [Finite Q]
    (q : ThompsonF →* Q) : derivedSeries ThompsonF 1 ≤ q.ker := by
  have commute : Commute (q genX) (q genY) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact commutator_in_finite_kernel q
  change ⁅(⊤ : Subgroup ThompsonF), ⊤⁆ ≤ q.ker
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  change q ⁅a, b⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr (all_images_commute_of_generators q commute a b)

/-- A finite quotient with no nontrivial perfect subgroup in its kernel obstructs embeddings. -/
theorem no_embedding_of_finite_quotient_with_hypoabelian_kernel
    {G Q : Type*} [Group G] [Group Q] [Finite Q] (q : G →* Q)
    (noPerfect : ∀ P : Subgroup G, P ≤ q.ker → Group.IsPerfect P → P = ⊥)
    (f : ThompsonF →* G) : ¬ Function.Injective f := by
  intro injective
  let D := derivedSeries ThompsonF 1
  have underKernel : D.map f ≤ q.ker := by
    rintro _ ⟨x, hx, rfl⟩
    exact derived_subgroup_le_finite_kernel (q.comp f) hx
  have : Group.IsPerfect D := derived_subgroup_isPerfect
  have perfectImage : Group.IsPerfect (D.map f) := Group.IsPerfect.map f
  have bottom := noPerfect (D.map f) underKernel perfectImage
  apply derived_subgroup_ne_bot
  apply le_bot_iff.mp
  intro x hx
  have memImage : f x ∈ D.map f := Subgroup.mem_map_of_mem f hx
  rw [bottom] at memImage
  exact Subgroup.mem_bot.mpr (injective ((Subgroup.mem_bot.mp memImage).trans (map_one f).symm))

/-- A finite-index subgroup with no nontrivial perfect subgroups obstructs embeddings. -/
theorem no_embedding_of_finiteIndex_hypoabelian_subgroup {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex]
    (noPerfect : ∀ P : Subgroup G, P ≤ H → Group.IsPerfect P → P = ⊥)
    (f : ThompsonF →* G) : ¬ Function.Injective f := by
  apply no_embedding_of_finite_quotient_with_hypoabelian_kernel (QuotientGroup.mk' H.normalCore) _ f
  intro P contained perfect
  rw [QuotientGroup.ker_mk'] at contained
  exact noPerfect P (contained.trans H.normalCore_le) perfect

/-- No embedding exists when a finite quotient has residually solvable kernel. -/
theorem no_embedding_of_finite_quotient_with_residually_solvable_kernel
    {G Q : Type*} [Group G] [Group Q] [Finite Q] (q : G →* Q)
    (separates : ∀ z : q.ker, z ≠ 1 → ∃ (S : Type*) (_ : Group S)
      (_ : Group.IsSolvable S) (p : q.ker →* S), p z ≠ 1)
    (f : ThompsonF →* G) : ¬ Function.Injective f := by
  apply no_embedding_of_finite_quotient_with_hypoabelian_kernel q _ f
  intro P underKernel perfect
  apply le_bot_iff.mp
  intro g hg
  apply Subgroup.mem_bot.mpr
  by_contra nontrivial
  let element : P := ⟨g, hg⟩
  let inclusion : P →* q.ker := Subgroup.inclusion underKernel
  have distinct : inclusion element ≠ 1 := by
    intro same
    exact nontrivial (congrArg Subtype.val same)
  obtain ⟨S, _, _, p, detects⟩ := separates (inclusion element) distinct
  let image : P →* S := p.comp inclusion
  obtain ⟨n, stops⟩ := Group.IsSolvable.solvable (G := S)
  have all : derivedSeries P n = ⊤ := Group.IsPerfect.derivedSeries_eq_top P n
  have inSeries : element ∈ derivedSeries P n := all.symm ▸ Subgroup.mem_top _
  have mapped := map_derivedSeries_le_derivedSeries image n
    (Subgroup.mem_map_of_mem image inSeries)
  exact detects (Subgroup.mem_bot.mp (stops ▸ mapped))

theorem disprove_of_candidate_with_hypoabelian_finite_kernel
    {G Q : Type} [Group G] [Group Q] [Finite Q] (q : G →* Q)
    (noPerfect : ∀ P : Subgroup G, P ≤ q.ker → Group.IsPerfect P → P = ⊥)
    (torsionFree : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1)
    (presented : Group.IsFinitelyPresented G) (resolution : hasInfiniteResolution G) :
    ¬ wishpool_target_prop := by
  intro claim
  obtain ⟨f, injective⟩ := claim G torsionFree presented resolution
  exact no_embedding_of_finite_quotient_with_hypoabelian_kernel q noPerfect f injective

end ThompsonFinite

#print axioms ThompsonFinite.derived_subgroup_isPerfect
#print axioms ThompsonFinite.derived_subgroup_ne_bot
#print axioms ThompsonFinite.no_embedding_of_finite_quotient_with_hypoabelian_kernel
#print axioms ThompsonFinite.no_embedding_of_finite_quotient_with_residually_solvable_kernel
#print axioms ThompsonFinite.disprove_of_candidate_with_hypoabelian_finite_kernel
#print axioms ThompsonFinite.no_embedding_of_finiteIndex_hypoabelian_subgroup
