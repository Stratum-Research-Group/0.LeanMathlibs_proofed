import Desingularization.SemistableReduction.SeriesFamilies.ValuativeSpanIn
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  have hx' : (x : K) = algebraMap A K ⟨x, hx⟩ := rfl
  rw [hx']
  exact isIntegral_algebraMap

theorem mem_normalize_of_forall_isValuationSubalgebra (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} {x : K}
    (h : ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O) : x ∈ Desingularization.LogRegularModels.normalization A :=
  Algebra.subset_adjoin (hB.normal_val.2 h)

theorem normalize_le_normalize_of_forall_valuation (hB : SubalgebraSpectrumProperties k) {A C : Subalgebra k K} (h : ∀ O, IsValuationSubalgebra O → C ≤ O → A ≤ O) :
    Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization C := by
  apply Algebra.adjoin_le
  intro x hx
  exact mem_normalize_of_forall_isValuationSubalgebra hB fun O hO hC => hB.normal_val.1 hx O hO (h O hO hC)

theorem normalize_le_of_isValuationSubalgebra (hB : SubalgebraSpectrumProperties k) {A O : Subalgebra k K} (hO : IsValuationSubalgebra O) (h : A ≤ O) :
    Desingularization.LogRegularModels.normalization A ≤ O := by
  apply Algebra.adjoin_le
  intro x hx
  exact hB.normal_val.1 hx O hO h

theorem normalize_le_of_isNormal (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (hR : BirationalAlgebra.IsNormal R) (h : A ≤ R) :
    Desingularization.LogRegularModels.normalization A ≤ R := by
  apply Algebra.adjoin_le
  intro x hx
  apply hR
  exact hB.normal_val.2 fun O hO hRO => hB.normal_val.1 hx O hO (h.trans hRO)

theorem normalize_eq_self_of_isChart {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) : Desingularization.LogRegularModels.normalization A = A := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    exact hA.2.2 x hx
  · exact le_normalize A

theorem isNormal_normalize (hB : SubalgebraSpectrumProperties k) (A : Subalgebra k K) : BirationalAlgebra.IsNormal (Desingularization.LogRegularModels.normalization A) := by
  intro x hx
  apply mem_normalize_of_forall_isValuationSubalgebra hB
  intro O hO hAO
  exact hB.normal_val.1 hx O hO (normalize_le_of_isValuationSubalgebra hB hO hAO)

theorem mem_of_pow_mem_of_isNormal {R : Subalgebra k K} (hR : BirationalAlgebra.IsNormal R) {x : K} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ R) : x ∈ R := by
  apply hR
  apply IsIntegral.of_pow hn
  have hx : x ^ n = algebraMap R K ⟨_, h⟩ := rfl
  rw [hx]
  exact isIntegral_algebraMap

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R'' R') (h2 : Desingularization.LogRegularModels.Dominates R' R) :
    Desingularization.LogRegularModels.Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnit_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnit_comap_of_isUnit_map (i : K →ₐ[k] K') {R : Subalgebra k K'} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R (i x)) : Desingularization.LogRegularModels.IsUnitIn (R.comap i) x := by
  refine ⟨h.1, fun hx => h.2.1 (by rw [hx, map_zero]), ?_⟩
  show i x⁻¹ ∈ R
  rw [map_inv₀]
  exact h.2.2

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R : Subalgebra k K'} (hR : IsLocalSubalgebra R) : IsLocalSubalgebra (R.comap i) := by
  intro x hx
  rcases hR (i x) hx with h | h
  · exact Or.inl (isUnit_comap_of_isUnit_map i h)
  · right
    apply isUnit_comap_of_isUnit_map i
    rw [map_sub, map_one]
    exact h

end
end Desingularization.SemistableReduction.BallFamilies.NormalizedCharts
