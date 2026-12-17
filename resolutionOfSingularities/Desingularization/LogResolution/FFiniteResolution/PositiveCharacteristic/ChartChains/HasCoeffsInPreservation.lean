import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CoordinateTranslationExtension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} {j : ℕ}

theorem hasCoeffsIn_C_mul_of_hasCoeffsIn_bot {S : Subalgebra k K} {m : K} {u : MvPowerSeries σ K} (hm : m ∈ S)
    (hu : HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) u) : HasCoeffsIn (S : Set K) (C m * u) := by
  intro d
  rw [coeff_C_mul]
  exact S.mul_mem hm (GlobalPresentations.mem_of_mem_primeSubfield_bot S (hu d))

theorem hasCoeffsIn_apply_of_isUnitMultiple_bot {S : Subalgebra k K} {t : K → MvPowerSeries σ K} {m : K} (hm : m ∈ S)
    (h : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) t m) : HasCoeffsIn (S : Set K) (t m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  rw [hτ]
  exact hasCoeffsIn_C_mul_of_hasCoeffsIn_bot hm hu

theorem hasCoeffsIn_sum {S : Subalgebra k K} {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, HasCoeffsIn (S : Set K) (F i)) : HasCoeffsIn (S : Set K) (∑ i ∈ s, F i) := by
  intro d
  rw [map_sum]
  exact Subalgebra.sum_mem _ fun i hi => h i hi d

theorem preserves_of_isUnitMultiple_of_isHomogeneous (hGrad : GradedSubalgebraProperties k) (G : TorusGrading k K j) (t : PowerSeriesHom k K σ)
    (hsc : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) t f) {A : Subalgebra k K} (hA : G.IsGradedSubalgebra A) :
    Preserves t A := by
  intro f hf
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hA hf
  rw [map_sum]
  exact hasCoeffsIn_sum s _ fun l _ => hasCoeffsIn_apply_of_isUnitMultiple_bot (hc l).2 (hsc _ ⟨l, (hc l).1⟩)

theorem preserves_of_mem_spec (hGrad : GradedSubalgebraProperties k) (hBase : SubalgebraSpecProperties k) (hKeep : PreservationProperties k) (G : TorusGrading k K j) (t : PowerSeriesHom k K σ)
    (hmove : IsConstantCoeffSection t) (hsc : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) t f) {A R : Subalgebra k K}
    (hA : G.IsGradedSubalgebra A) (hR : R ∈ spec A) : Preserves t R :=
  hKeep.kloc t hmove (preserves_of_isUnitMultiple_of_isHomogeneous hGrad G t hsc hA) (hBase.spec_iff.1 hR).2

theorem hasCoeffsIn_of_mul_eq (hA : PowerSeriesMapProperties k) {S : Subalgebra k K} {F G H : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) (hU : IsUnitIn S (constantCoeff G)) (h : H * G = F) : HasCoeffsIn (S : Set K) H := by
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hG hU
  have hH : H = F * G⁻¹ := by rw [← h, mul_assoc, hmul, mul_one]
  rw [hH]
  exact hasCoeffsIn_mul hF hinv
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
