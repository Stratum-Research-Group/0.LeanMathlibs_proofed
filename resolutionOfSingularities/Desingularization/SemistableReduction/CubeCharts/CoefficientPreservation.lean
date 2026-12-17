import Desingularization.SemistableReduction.CubeCharts.CoordinateTranslations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} {j : ℕ}

theorem hasCoeffsIn_C_mul_of_bot {S : Subalgebra k K} {m : K} {u : MvPowerSeries σ K} (hm : m ∈ S)
    (hu : HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) u) : HasCoeffsIn (S : Set K) (C m * u) := by
  intro d
  rw [coeff_C_mul]
  exact S.mul_mem hm ((bot_le : (⊥ : Subalgebra k K) ≤ S) (hu d))

theorem hasCoeffsIn_apply_of_mapsToUnitMultiple_bot {S : Subalgebra k K} {t : K → MvPowerSeries σ K} {m : K} (hm : m ∈ S)
    (h : MapsToUnitMultiple ((⊥ : Subalgebra k K) : Set K) t m) : HasCoeffsIn (S : Set K) (t m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  rw [hτ]
  exact hasCoeffsIn_C_mul_of_bot hm hu

theorem hasCoeffsIn_sum {S : Subalgebra k K} {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, HasCoeffsIn (S : Set K) (F i)) : HasCoeffsIn (S : Set K) (∑ i ∈ s, F i) := by
  intro d
  rw [map_sum]
  exact Subalgebra.sum_mem _ fun i hi => h i hi d

theorem preservesCoeffs_of_isInvariant (hGrad : GradingProperties k) (G : Desingularization.LogRegularModels.TorusGrading k K j) (t : SeriesAlgHom k K σ)
    (hsc : ∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f → MapsToUnitMultiple ((⊥ : Subalgebra k K) : Set K) t f) {A : Subalgebra k K} (hA : G.IsInvariant A) :
    PreservesCoeffs t A := by
  intro f hf
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hA hf
  rw [map_sum]
  exact hasCoeffsIn_sum s _ fun l _ => hasCoeffsIn_apply_of_mapsToUnitMultiple_bot (hc l).2 (hsc _ ⟨l, (hc l).1⟩)

theorem preservesCoeffs_of_mem_spec (hGrad : GradingProperties k) (hBase : SubalgebraSpectrumProperties k) (hKeep : CoeffPreservationProperties k) (G : Desingularization.LogRegularModels.TorusGrading k K j) (t : SeriesAlgHom k K σ)
    (hmove : IsDeformation t) (hsc : ∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f → MapsToUnitMultiple ((⊥ : Subalgebra k K) : Set K) t f) {A R : Subalgebra k K}
    (hA : G.IsInvariant A) (hR : R ∈ Desingularization.LogRegularModels.spec A) : PreservesCoeffs t R :=
  hKeep.kloc t hmove (preservesCoeffs_of_isInvariant hGrad G t hsc hA) (hBase.spec_iff.1 hR).2

theorem hasCoeffsIn_of_mul_eq (hA : CoeffSpanProperties k) {S : Subalgebra k K} {F G H : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) (hU : Desingularization.LogRegularModels.IsUnitIn S (constantCoeff G)) (h : H * G = F) : HasCoeffsIn (S : Set K) H := by
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hG hU
  have hH : H = F * G⁻¹ := by rw [← h, mul_assoc, hmul, mul_one]
  rw [hH]
  exact hasCoeffsIn_mul hF hinv
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
