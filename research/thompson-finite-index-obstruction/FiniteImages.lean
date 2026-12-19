-- From ElonSG, CC BY 4.0. See README.md.
import Target
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Tactic

open scoped commutatorElement

namespace ThompsonFinite

def shifted {G : Type*} [Group G] (x y : G) (n : ℕ) : G :=
  x ^ n * (y * x⁻¹) * (x ^ n)⁻¹

lemma shifted_succ {G : Type*} [Group G] (x y : G) (n : ℕ) :
    shifted x y (n + 1) = x * shifted x y n * x⁻¹ := by
  simp only [shifted, pow_succ', mul_inv_rev]
  group

lemma shifted_closed {G : Type*} [Group G] (x y : G)
    (first : Commute y (shifted x y 1)) (second : Commute y (shifted x y 2)) :
    ∀ n : ℕ, Commute y (shifted x y (n + 1)) := by
  let z := shifted x y
  have recurrence (k : ℕ) (h : Commute y (z k)) : z (k + 1) = (z 0)⁻¹ * z k * z 0 := by
    rw [show z (k + 1) = x * z k * x⁻¹ from shifted_succ _ _ _]
    have hx : x = (z 0)⁻¹ * y := by dsimp [z, shifted]; group
    calc
      x * z k * x⁻¹ = (z 0)⁻¹ * (y * z k) * x⁻¹ := by
        rw [← mul_assoc, ← hx]
      _ = (z 0)⁻¹ * (z k * y) * x⁻¹ := by rw [h.eq]
      _ = (z 0)⁻¹ * z k * z 0 := by
        have he : y * x⁻¹ = z 0 := by simp [z, shifted]
        rw [← he]
        group
  have pair (n : ℕ) : Commute y (z (n + 1)) ∧ Commute y (z (n + 2)) := by
    induction n with
    | zero => exact ⟨first, second⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := congrArg (fun g : G => x * g * x⁻¹) (recurrence (n + 1) ih.1)
      have eq : z (n + 1 + 2) = (z 1)⁻¹ * z (n + 2) * z 1 := by
        rw [show z (n + 1 + 2) = x * z (n + 1 + 1) * x⁻¹ from shifted_succ _ _ _, h]
        rw [show z (n + 2) = x * z (n + 1) * x⁻¹ from shifted_succ _ _ _,
          show z 1 = x * z 0 * x⁻¹ from shifted_succ _ _ _]
        group
      rw [eq]
      exact (first.inv_right.mul_right ih.2).mul_right first
  exact fun n => (pair n).1

theorem finite_generators_commute {G : Type*} [Group G] [Finite G] (x y : G)
    (first : Commute y (shifted x y 1)) (second : Commute y (shifted x y 2)) :
    Commute x y := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := G)).ne'
  have h := shifted_closed x y first second n
  change Commute y (shifted x y n.succ) at h
  rw [← hn, shifted, pow_card_eq_one', one_mul, inv_one, mul_one] at h
  have he : y * (y * x⁻¹) = y * (x⁻¹ * y) := by simpa only [← mul_assoc] using h.eq
  exact Commute.inv_left_iff.mp (show Commute x⁻¹ y from (mul_left_cancel he).symm)

def genX : ThompsonF := PresentedGroup.of false
def genY : ThompsonF := PresentedGroup.of true

lemma rel_one : Commute genY (genX * genY * (genX ^ 2)⁻¹) := by
  apply commutatorElement_eq_one_iff_commute.mp
  let x := FreeGroup.of false
  let y := FreeGroup.of true
  have h := PresentedGroup.one_of_mem (rels := thompsonRelations)
    (x := ⁅y, x * y * (x ^ 2)⁻¹⁆) (by simp [thompsonRelations, x, y, commutatorElement_def])
  simpa [genX, genY, PresentedGroup.of, x, y, commutatorElement_def] using h

lemma rel_two : Commute genY (genX ^ 2 * genY * (genX ^ 3)⁻¹) := by
  apply commutatorElement_eq_one_iff_commute.mp
  let x := FreeGroup.of false
  let y := FreeGroup.of true
  have h := PresentedGroup.one_of_mem (rels := thompsonRelations)
    (x := ⁅y, x ^ 2 * y * (x ^ 3)⁻¹⁆) (by simp [thompsonRelations, x, y, commutatorElement_def])
  simpa [genX, genY, PresentedGroup.of, x, y, commutatorElement_def] using h

theorem commutator_in_finite_kernel {G : Type*} [Group G] [Finite G] (f : ThompsonF →* G) :
    f ⁅genX, genY⁆ = 1 := by
  have first : shifted (f genX) (f genY) 1 = f (genX * genY * (genX ^ 2)⁻¹) := by
    simp [shifted]
    group
  have second : shifted (f genX) (f genY) 2 = f (genX ^ 2 * genY * (genX ^ 3)⁻¹) := by
    simp [shifted]
    group
  have h := finite_generators_commute (f genX) (f genY)
    (first.symm ▸ rel_one.map f) (second.symm ▸ rel_two.map f)
  simpa [commutatorElement_def] using commutatorElement_eq_one_iff_commute.mpr h

def X : Equiv.Perm ℚ where
  toFun q := q + 1
  invFun q := q - 1
  left_inv q := by ring
  right_inv q := by ring

def Y : Equiv.Perm ℚ where
  toFun q := if q ≤ -1 then q + 1 else if q ≤ 1 then (q + 1) / 2 else q
  invFun q := if q ≤ 0 then q - 1 else if q ≤ 1 then 2 * q - 1 else q
  left_inv q := by dsimp; split_ifs <;> linarith
  right_inv q := by dsimp; split_ifs <;> linarith

lemma X_pow_apply (n : ℕ) (q : ℚ) : (X ^ n) q = q + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change q + n + 1 = q + (n + 1 : ℕ)
    push_cast
    ring

lemma X_inv_pow_apply (n : ℕ) (q : ℚ) : ((X ^ n)⁻¹) q = q - n := by
  have h : (X ^ n) (((X ^ n)⁻¹) q) = (X ^ n) (q - n) := by
    rw [X_pow_apply n (q - n), sub_add_cancel]
    exact Equiv.apply_symm_apply _ _
  exact (X ^ n).injective h

lemma Y_fixed (q : ℚ) (h : 1 ≤ q) : Y q = q := by
  change (if q ≤ -1 then _ else if q ≤ 1 then _ else _) = q
  split_ifs <;> linarith

lemma Y_below (q a : ℚ) (ha : 1 ≤ a) (h : q ≤ a) : Y q ≤ a := by
  change (if q ≤ -1 then _ else if q ≤ 1 then _ else _) ≤ a
  split_ifs <;> linarith

lemma model_rel (n : ℕ) (hn : 1 ≤ n) : Commute Y (X ^ n * Y * (X ^ (n + 1))⁻¹) := by
  have fixed (q : ℚ) (hq : q ≤ n) : Y (q - (n + 1 : ℕ)) + n = q := by
    change (if q - ((n + 1 : ℕ) : ℚ) ≤ -1 then _ else _) + n = q
    have hle : q - ((n + 1 : ℕ) : ℚ) ≤ -1 := by push_cast; linarith
    rw [ite_eq_left hle]
    push_cast
    ring
  have nonneg (q : ℚ) (hq : -1 ≤ q) : 0 ≤ Y q := by
    change 0 ≤ (if q ≤ -1 then _ else if q ≤ 1 then _ else _)
    split_ifs <;> linarith
  have above (q : ℚ) (hq : (n : ℚ) ≤ q) : (n : ℚ) ≤ Y (q - (n + 1 : ℕ)) + n := by
    have h : (-1 : ℚ) ≤ q - ((n + 1 : ℕ) : ℚ) := by push_cast; linarith
    linarith [nonneg _ h]
  have hnq : (1 : ℚ) ≤ n := by exact_mod_cast hn
  show Y * _ = _ * Y
  ext q
  simp only [Equiv.Perm.mul_apply, X_pow_apply, X_inv_pow_apply]
  by_cases hq : q ≤ n
  · rw [fixed q hq, fixed _ (Y_below q n hnq hq)]
  · have ge : (n : ℚ) ≤ q := le_of_not_ge hq
    rw [Y_fixed q (hnq.trans ge), Y_fixed _ (hnq.trans (above q ge))]

def modelGenerators : Bool → Equiv.Perm ℚ := fun b => if b then Y else X

def model : ThompsonF →* Equiv.Perm ℚ := PresentedGroup.toGroup (f := modelGenerators) (by
  intro r hr
  simp only [thompsonRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · simpa only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, modelGenerators,
      Bool.false_eq_true, ite_false, ite_true, commutatorElement_def] using
      commutatorElement_eq_one_iff_commute.mpr (by simpa using model_rel 1 (by decide))
  · simpa only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, modelGenerators,
      Bool.false_eq_true, ite_false, ite_true, commutatorElement_def] using
      commutatorElement_eq_one_iff_commute.mpr (by simpa using model_rel 2 (by decide)))

theorem generator_commutator_ne_one : ⁅genX, genY⁆ ≠ 1 := by
  intro h
  have hm : Commute (model genX) (model genY) := (commutatorElement_eq_one_iff_commute).mp (by
    simpa [commutatorElement_def] using congrArg model h)
  have hx : model genX = X := by
    simp [genX, model, modelGenerators]
  have hy : model genY = Y := by
    simp [genY, model, modelGenerators]
  rw [hx, hy] at hm
  have value := congrArg (fun g : Equiv.Perm ℚ => g (-1)) hm.eq
  norm_num [Equiv.Perm.mul_apply, X, Y] at value

theorem no_embedding_into_residuallyFinite {G : Type*} [Group G] [Group.ResiduallyFinite G]
    (f : ThompsonF →* G) : ¬ Function.Injective f := by
  intro injective
  have hn : f ⁅genX, genY⁆ ≠ 1 := by
    rw [← map_one f]
    exact fun h => generator_commutator_ne_one (injective h)
  obtain ⟨Q, hQ⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hn
  let π := QuotientGroup.mk' Q.toSubgroup
  exact hQ ((QuotientGroup.eq_one_iff _).mp (commutator_in_finite_kernel (π.comp f)))

end ThompsonFinite

#print axioms ThompsonFinite.commutator_in_finite_kernel
#print axioms ThompsonFinite.generator_commutator_ne_one
#print axioms ThompsonFinite.no_embedding_into_residuallyFinite
