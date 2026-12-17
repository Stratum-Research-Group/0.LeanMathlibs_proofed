import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.ReesCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.PowerIdeals
open Polynomial
open scoped Pointwise

section

variable {R : Type*} [CommRing R] {𝒜 : ℤ → Submodule ℤ R} [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.inv_mem_grade {u : Rˣ} {e : ℤ} (hu : (u : R) ∈ 𝒜 e) : ((u⁻¹ : Rˣ) : R) ∈ 𝒜 (-e) := by
  classical
  set v := ((u⁻¹ : Rˣ) : R)
  set v' := GradedRing.proj 𝒜 (-e) v with hv'def
  have hv' : v' ∈ 𝒜 (-e) := by
    rw [hv'def, GradedRing.proj_apply]
    exact (DirectSum.decompose 𝒜 v (-e)).2
  have hterm : ∀ j : ℤ, GradedRing.proj 𝒜 0 ((u : R) * (DirectSum.decompose 𝒜 v j : R))
      = if j = -e then (u : R) * v' else 0 := by
    intro j
    have hm : (u : R) * (DirectSum.decompose 𝒜 v j : R) ∈ 𝒜 (e + j) :=
      SetLike.mul_mem_graded hu (DirectSum.decompose 𝒜 v j).2
    rw [GradedRing.proj_apply]
    split_ifs with hj
    · subst hj
      rw [add_neg_cancel] at hm
      rw [DirectSum.decompose_of_mem_same 𝒜 hm, hv'def, GradedRing.proj_apply]
    · exact DirectSum.decompose_of_mem_ne 𝒜 hm (by omega)
  have h0 : GradedRing.proj 𝒜 0 ((u : R) * v) = (u : R) * v' := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 v, Finset.mul_sum, map_sum]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have : v' = 0 := by
        rw [hv'def, GradedRing.proj_apply]
        simpa [DFinsupp.mem_support_iff] using hs
      rw [this, mul_zero]
  have h1 : (u : R) * v' = 1 := by
    rw [← h0, Units.mul_inv, GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem
  have : v = v' := Units.inv_eq_of_mul_eq_one_right h1
  rw [this]
  exact hv'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.zpow_mem_grade {u : Rˣ} {e : ℤ} (hu : (u : R) ∈ 𝒜 e) (d : ℤ) : ((u ^ d : Rˣ) : R) ∈ 𝒜 (d * e) := by
  rcases d with k | k
  · have := SetLike.pow_mem_graded k hu
    simpa [smul_eq_mul, Units.val_pow_eq_pow_val] using this
  · rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    have := SetLike.pow_mem_graded (k + 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.inv_mem_grade hu)
    convert this using 2
    simp only [Int.negSucc_eq]
    ring

variable (𝒜) in
def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.weightIdeal (J : Ideal R) (r0 : ℕ) : Ideal R := Ideal.span {y | y ∈ J ^ r0 ∧ y ∈ 𝒜 0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.pow_mem_weightIdeal (r0 : ℕ) {w : R} (hw : IsUnit w) (hw0 : w ∈ 𝒜 (-(r0 : ℤ))) (J : Ideal R) {g : R} {d : ℤ}
    (hgJ : g ∈ J) (hg : g ∈ 𝒜 d) : g ^ r0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.weightIdeal 𝒜 J r0 := by
  obtain ⟨u, rfl⟩ := hw
  have h1 : g ^ r0 * ((u ^ d : Rˣ) : R) ∈ {y | y ∈ J ^ r0 ∧ y ∈ 𝒜 0} := by
    refine ⟨Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hgJ r0), ?_⟩
    have := SetLike.mul_mem_graded (SetLike.pow_mem_graded r0 hg) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.zpow_mem_grade hw0 d)
    convert this using 2
    simp only [nsmul_eq_mul]
    ring
  have : g ^ r0 = (g ^ r0 * ((u ^ d : Rˣ) : R)) * ((u ^ (-d) : Rˣ) : R) := by
    rw [mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.pow_mem_weightIdeal_pow_of_mem_setPow (r0 : ℕ) {w : R} (hw : IsUnit w) (hw0 : w ∈ 𝒜 (-(r0 : ℤ))) (J : Ideal R) (k : ℕ) :
    ∀ s ∈ ({g | g ∈ J ∧ SetLike.IsHomogeneousElem 𝒜 g} : Set R) ^ k, s ^ r0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.weightIdeal 𝒜 J r0 ^ k := by
  induction k with
  | zero =>
    intro s hs
    rw [pow_zero, Set.mem_one] at hs
    subst hs
    simp
  | succ k ih =>
    intro s hs
    rw [pow_succ] at hs
    obtain ⟨y, hy, g, ⟨hgJ, d, hgd⟩, rfl⟩ := Set.mem_mul.mp hs
    rw [mul_pow, pow_succ]
    exact Ideal.mul_mem_mul (ih y hy) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.pow_mem_weightIdeal r0 hw hw0 J hgJ hgd)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.le_span_homogeneous (J : Ideal R) (hJ : J.IsHomogeneous 𝒜) :
    J ≤ Ideal.span {g | g ∈ J ∧ SetLike.IsHomogeneousElem 𝒜 g} := by
  classical
  intro g hg
  rw [← DirectSum.sum_support_decompose 𝒜 g]
  exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨hJ i hg, i, (DirectSum.decompose 𝒜 g i).2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.PowerIdeals
