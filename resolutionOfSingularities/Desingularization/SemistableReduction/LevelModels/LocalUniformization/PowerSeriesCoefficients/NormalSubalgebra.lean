import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ValuationSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  have hx' : (x : K) = algebraMap A K ⟨x, hx⟩ := rfl
  rw [hx']
  exact isIntegral_algebraMap

theorem mem_normalization_of_forall_valuation (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} {x : K}
    (h : ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O) : x ∈ GlobalPrincipalization.normalization A :=
  Algebra.subset_adjoin (hB.normal_val.2 h)

theorem normalization_le_normalization_of_forall (hB : SpecLocalizationProperties vk) {A C : Subalgebra vk.integer K} (h : ∀ O, IsValuationSubalgebra O → C ≤ O → A ≤ O) :
    GlobalPrincipalization.normalization A ≤ GlobalPrincipalization.normalization C := by
  apply Algebra.adjoin_le
  intro x hx
  exact mem_normalization_of_forall_valuation hB fun O hO hC => hB.normal_val.1 hx O hO (h O hO hC)

theorem normalization_le_of_isValuationSubalgebra (hB : SpecLocalizationProperties vk) {A O : Subalgebra vk.integer K} (hO : IsValuationSubalgebra O) (h : A ≤ O) :
    GlobalPrincipalization.normalization A ≤ O := by
  apply Algebra.adjoin_le
  intro x hx
  exact hB.normal_val.1 hx O hO h

theorem normalization_le_of_isNormal (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (hR : CommutativeAlgebra.IsNormal R) (h : A ≤ R) :
    GlobalPrincipalization.normalization A ≤ R := by
  apply Algebra.adjoin_le
  intro x hx
  apply hR
  exact hB.normal_val.2 fun O hO hRO => hB.normal_val.1 hx O hO (h.trans hRO)

theorem normalization_eq_self_of_isAffineChart {A : Subalgebra vk.integer K} (hA : GlobalPrincipalization.IsAffineChart A) : GlobalPrincipalization.normalization A = A := by
  refine le_antisymm ?_ (le_normalization A)
  apply Algebra.adjoin_le
  intro x hx
  exact hA.2.2 x hx

theorem isNormal_normalization (hB : SpecLocalizationProperties vk) (A : Subalgebra vk.integer K) : CommutativeAlgebra.IsNormal (GlobalPrincipalization.normalization A) := by
  intro x hx
  apply mem_normalization_of_forall_valuation hB
  intro O hO hAO
  exact hB.normal_val.1 hx O hO (normalization_le_of_isValuationSubalgebra hB hO hAO)

theorem mem_of_pow_mem_of_isNormal {R : Subalgebra vk.integer K} (hR : CommutativeAlgebra.IsNormal R) {x : K} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ R) : x ∈ R := by
  apply hR
  apply IsIntegral.of_pow hn
  have hx : x ^ n = algebraMap R K ⟨_, h⟩ := rfl
  rw [hx]
  exact isIntegral_algebraMap

theorem dominates_trans {R R' R'' : Subalgebra vk.integer K} (h1 : Dominates R'' R') (h2 : Dominates R' R) :
    Dominates R'' R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_comap (i : K →ₐ[k] K') {R : Subalgebra vk.integer K'} {x : K} (h : IsUnitIn R (i x)) : IsUnitIn (R.comap (i.restrictScalars vk.integer)) x := by
  refine ⟨h.1, fun hx => h.2.1 (by rw [hx, map_zero]), ?_⟩
  show i x⁻¹ ∈ R
  rw [map_inv₀]
  exact h.2.2

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {R : Subalgebra vk.integer K'} (hR : IsLocalSubalgebra R) : IsLocalSubalgebra (R.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases hR (i x) hx with h | h
  · exact Or.inl (isUnitIn_comap i h)
  · right
    apply isUnitIn_comap i
    rw [map_sub, map_one]
    exact h

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
