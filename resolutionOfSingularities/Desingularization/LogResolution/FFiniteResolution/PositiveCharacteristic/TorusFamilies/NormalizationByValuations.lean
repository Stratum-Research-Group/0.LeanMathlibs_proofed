import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ValuationSetSpans
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  have : (x : K) = algebraMap A K ⟨x, hx⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem mem_normalization_of_forall_isValuationSubalgebra (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {x : K}
    (h : ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O) : x ∈ GlobalPresentations.normalization A :=
  Algebra.subset_adjoin (hB.normal_val.2 h)

theorem normalization_le_normalization_of_forall_valuation (hB : SubalgebraSpecProperties k) {A C : Subalgebra k K} (h : ∀ O, IsValuationSubalgebra O → C ≤ O → A ≤ O) :
    GlobalPresentations.normalization A ≤ GlobalPresentations.normalization C := by
  apply Algebra.adjoin_le
  intro x hx
  exact mem_normalization_of_forall_isValuationSubalgebra hB fun O hO hC => hB.normal_val.1 hx O hO (h O hO hC)

theorem normalization_le_of_isValuationSubalgebra (hB : SubalgebraSpecProperties k) {A O : Subalgebra k K} (hO : IsValuationSubalgebra O) (h : A ≤ O) :
    GlobalPresentations.normalization A ≤ O := by
  apply Algebra.adjoin_le
  intro x hx
  exact hB.normal_val.1 hx O hO h

theorem normalization_le_of_isNormal (hB : SubalgebraSpecProperties k) {A R : Subalgebra k K} (hR : BirationalSubalgebras.IsNormal R) (h : A ≤ R) :
    GlobalPresentations.normalization A ≤ R := by
  apply Algebra.adjoin_le
  intro x hx
  apply hR
  exact hB.normal_val.2 fun O hO hRO => hB.normal_val.1 hx O hO (h.trans hRO)

theorem normalization_eq_self_of_isAffineChart {A : Subalgebra k K} (hA : GlobalPresentations.IsAffineChart A) : GlobalPresentations.normalization A = A := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    exact hA.2.2 x hx
  · exact le_normalization A

theorem isNormal_normalization (hB : SubalgebraSpecProperties k) (A : Subalgebra k K) : BirationalSubalgebras.IsNormal (GlobalPresentations.normalization A) := by
  intro x hx
  apply mem_normalization_of_forall_isValuationSubalgebra hB
  intro O hO hAO
  exact hB.normal_val.1 hx O hO (normalization_le_of_isValuationSubalgebra hB hO hAO)

theorem mem_of_pow_mem_of_isNormal {R : Subalgebra k K} (hR : BirationalSubalgebras.IsNormal R) {x : K} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ R) : x ∈ R := by
  apply hR
  apply IsIntegral.of_pow hn
  have : x ^ n = algebraMap R K ⟨_, h⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_comap_of_isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K'} {x : K} (h : IsUnitIn R (i x)) : IsUnitIn (R.comap i) x := by
  refine ⟨h.1, fun hx => h.2.1 (by rw [hx, map_zero]), ?_⟩
  show i x⁻¹ ∈ R
  rw [map_inv₀]; exact h.2.2

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R : Subalgebra k K'} (hR : IsLocalSubalgebra R) : IsLocalSubalgebra (R.comap i) := by
  intro x hx
  rcases hR (i x) hx with h | h
  · exact Or.inl (isUnitIn_comap_of_isUnitIn_map i h)
  · right; apply isUnitIn_comap_of_isUnitIn_map i; rw [map_sub, map_one]; exact h

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.AdjoinUnitAndElement
