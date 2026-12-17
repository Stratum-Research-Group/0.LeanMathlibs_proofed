import Desingularization.FunctorialResolution.FormalTubes.HahnNormConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ValuativeCriterion

section
variable (hOF : HahnNormProperties.{u}) {κ : Type u} [Field κ]
include hOF

theorem hahnNorm_mul (x y : HahnRing κ) : hahnNorm (x * y) = hahnNorm x * hahnNorm y := by
  exact (hOF κ).1 x y

theorem hahnNorm_add_le_max (x y : HahnRing κ) : hahnNorm (x + y) ≤ max (hahnNorm x) (hahnNorm y) := by
  exact (hOF κ).2.1 x y

theorem hahnNorm_nonneg (x : HahnRing κ) : 0 ≤ hahnNorm x := by
  exact ((hOF κ).2.2.1 x).1

theorem hahnNorm_le_one (x : HahnRing κ) : hahnNorm x ≤ 1 := by
  exact ((hOF κ).2.2.1 x).2

theorem hahnNorm_one : hahnNorm (1 : HahnRing κ) = 1 := by
  exact (hOF κ).2.2.2.1

theorem hahnNorm_neg (x : HahnRing κ) : hahnNorm (-x) = hahnNorm x := by
  exact (hOF κ).2.2.2.2.1 x

theorem hahnNorm_eq_zero_iff (x : HahnRing κ) : hahnNorm x = 0 ↔ x = 0 := by
  exact (hOF κ).2.2.2.2.2.1 x

theorem residue_eq_zero_iff (x : HahnRing κ) : residue x = 0 ↔ hahnNorm x < 1 := by
  exact (hOF κ).2.2.2.2.2.2.2.2.2.2.1 x

theorem hahnNorm_zero : hahnNorm (0 : HahnRing κ) = 0 := by
  exact (hahnNorm_eq_zero_iff hOF 0).2 rfl

theorem hahnNorm_pow (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simpa using hahnNorm_one hOF
  | succ n ih => rw [pow_succ, hahnNorm_mul hOF, ih, pow_succ]

theorem hahnNorm_sum_lt {ι : Type*} (s : Finset ι) (x : ι → HahnRing κ) {d : ℝ} (hd : 0 < d)
    (h : ∀ i ∈ s, hahnNorm (x i) < d) : hahnNorm (∑ i ∈ s, x i) < d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hahnNorm_zero hOF] using hd
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hahnNorm_add_le_max hOF _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

section
variable (hOF : HahnNormProperties.{u}) {k κ A : Type u} [Field k] [Field κ] [Algebra k κ] [CommRing A]
  [Algebra k A] {T : A}
include hOF

theorem bddAbove_hahnNorm_image (y : HahnArc k κ A T) (S : Set A) : BddAbove ((fun a => hahnNorm (y.toAlgHom a)) '' S) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, -, rfl⟩
  exact hahnNorm_le_one hOF _

theorem hahnNorm_apply_le_supNorm (y : HahnArc k κ A T) (I : Ideal A) {a : A} (ha : a ∈ I) :
    hahnNorm (y.toAlgHom a) ≤ supNorm y (I : Set A) := by
  unfold supNorm
  exact le_csSup (bddAbove_hahnNorm_image hOF y _) ⟨a, ha, rfl⟩

omit hOF in
theorem supNorm_le (y : HahnArc k κ A T) (I : Ideal A) {c : ℝ} (h : ∀ a ∈ I, hahnNorm (y.toAlgHom a) ≤ c) :
    supNorm y (I : Set A) ≤ c := by
  unfold supNorm
  refine csSup_le ⟨_, ⟨0, I.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact h a ha

theorem supNorm_nonneg (y : HahnArc k κ A T) (I : Ideal A) : 0 ≤ supNorm y (I : Set A) := by
  exact (hahnNorm_nonneg hOF _).trans (hahnNorm_apply_le_supNorm hOF y I I.zero_mem)

theorem hahnNorm_le_supNorm_pow_of_mem_pow (y : HahnArc k κ A T) (I : Ideal A) :
    ∀ (j : ℕ) {c : A}, c ∈ I ^ j → hahnNorm (y.toAlgHom c) ≤ supNorm y (I : Set A) ^ j := by
  intro j
  induction j with
  | zero => intro c _; simpa using hahnNorm_le_one hOF (y.toAlgHom c)
  | succ j ih =>
    intro c hc
    rw [pow_succ] at hc
    refine Submodule.mul_induction_on hc ?_ ?_
    · intro a ha b hb
      rw [map_mul, hahnNorm_mul hOF, pow_succ]
      exact mul_le_mul (ih ha) (hahnNorm_apply_le_supNorm hOF y I hb) (hahnNorm_nonneg hOF _)
        (pow_nonneg (supNorm_nonneg hOF y I) _)
    · intro a b ha hb
      rw [map_add]
      exact (hahnNorm_add_le_max hOF _ _).trans (max_le ha hb)

end

end ValuativeCriterion
end Desingularization.FunctorialResolution.FormalTubes
