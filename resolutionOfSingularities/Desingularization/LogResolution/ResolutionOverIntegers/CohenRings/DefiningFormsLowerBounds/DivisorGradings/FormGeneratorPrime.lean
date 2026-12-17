import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UniformCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionInvariantCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerSncStructureDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SupportImageRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftedPointLevel
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PreimageLocalSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointOverUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FormIdealMonotone
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftsNonempty
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.IdealNormValues
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace FormIdealMonotonicity
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdealMonotonicity.one_mem_boundaryIdeal_of_restrictsTo (D : DivisorConstructionData Λ p e t) {wHp : LocalSeminorm Λ D.Hp.K} {wH : LocalSeminorm Λ D.H.K} (hR : wHp.R ∈ D.Hp.F.X) (hres : wHp.RestrictsTo wH)
    (hwH : wH.R ∈ D.H.F.X) (h1 : (1 : D.H.K) ∈ D.H.F.π wH.R) : (1 : D.Hp.K) ∈ D.Hp.F.π wHp.R := by
  rw [D.isRadiusTorsorFrame.2.2.2.1 _ hR]
  have h1' : (1 : D.H.K) ∈ pullback D.H.F.X D.H.F.π wH.R := by
    unfold pullback spanIn
    exact Submodule.subset_span ⟨wH.R, hwH, ⟨le_rfl, fun _ h => h⟩, h1⟩
  have hd : Dominates (comapBase (K := D.H.K) wHp.R) wH.R := by
    rw [← hres.1]
    exact ⟨le_rfl, fun _ h => h⟩
  unfold pullToExtension spanIn
  exact Submodule.subset_span ⟨(1 : D.H.K), ⟨wH.R, hwH, hd, h1'⟩, map_one _⟩

end FormIdealMonotonicity

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.formGeneratorIsPrime_of_modelProperties (hM : ModelProperties Λ) (hC : TorsorPointHasCenter Λ p κ red s t φ) (hU : SpecializesGenericTorsorPoint Λ p κ red s t φ) : FormGeneratorIsPrime Λ p κ red s t φ := by
  intro hb
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hb
  haveI := hb.isDomain
  haveI := hb.isNoetherianRing_of_frobeniusLiftBase
  haveI := hb.charZero
  intro D X f hf hgen
  have hw₀ : D.S.w ∈ D.C' := D.nb.2.1
  have hL : D.S.w ∈ D.S.F.normSphere := D.nb.1 hw₀
  obtain ⟨w'', hw''⟩ := liftsNonempty Λ p κ red s t φ hb D.S D.XT D.j D.S.w hL
  have hst := D.levelHypotheses
  obtain ⟨wH, hwH, hov, hcH⟩ := hst.2.2.2.2.2.2.2.2.2 D.S.w (D.sub hw₀) w'' hw''
  have hoffH : (1 : D.H.K) ∈ D.H.F.π wH.R :=
    ImageLocalRing.one_mem_boundaryIdeal_of_mem_lifts hst.2.2.2.2.2.2.2.1 hw'' hov hwH hL.1.1 hL.1.2.1
  have hc : 0 < idealNorm D.S.F.X D.S.F.π D.S.w := by
    rw [hL.2]
    exact Real.exp_pos _
  have hr : 0 < D.S.radiusExponent := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent
    omega
  obtain ⟨wHp, hwHp, hres, hT⟩ := gaussExtension_exists Λ p κ red s t φ hb D.H.K D.Hp.K D.j D.H.F D.H.F.X D.H.F.π unitIdeal D.S.radiusExponent D.Tp
    D.Hp.F hr D.H.F.inv D.thyp D.isRadiusTorsorFrame wH hwH hoffH _ hc
  have hoffp := FormIdealMonotonicity.one_mem_boundaryIdeal_of_restrictsTo D hwHp hres hwH hoffH
  obtain ⟨Rc, hRc, hcen⟩ := hC hb D D.S.w hw₀ w'' hw'' wH hwH hov hcH wHp hwHp hres hT
  have hmod : D.Hp.F.IsBlowupModel D.blowupSpace := hM.isModel_blowup (hM.self D.Hp.F).1 D.q
  have htube : wHp ∈ D.Hp.F.tube D.Hp.F.X := ⟨hwHp, hoffp, Rc, hRc, hcen⟩
  obtain ⟨x, ⟨hxV, hxc⟩, -⟩ := hM.centre hmod htube
  have hle : wHp.R ≤ X.ξ := hU hb D X wHp.R hwHp hoffp (by rw [← hres.1]; exact hov.1)
  have hxξ : x ≤ X.ξ := hxc.1.trans hle
  obtain ⟨m, f', hm, hf', hfI, ⟨L, hLs, j', hj'⟩, -⟩ :=
    D.ord D.S.w hw₀ w'' hw'' wH hwH hov wHp hwHp hres hT x hxV hxc
  subst hj'
  have hvar := (hM.var hmod).1
  have hξV : X.ξ ∈ D.blowupSpace := (((hM.var hmod).2.2.2.2.2 X.ξ).mpr ⟨X.ξmem, X.ξoff⟩).1
  have hξx : X.ξ ∈ spec x := ImagePointLocalRing.mem_spec_of_le hvar hxV hξV hxξ
  have hloc : IsLocalizationOf x X.ξ := (NormalAffineChart.mem_spec_iff.1 hξx).2
  have hxpt : IsChartPoint x := ImagePointLocalRing.isChartPoint_of_mem hvar hxV
  obtain ⟨hPx, hy0⟩ := PrimeParameterIdeals.isPrime_span_parameters_and_ne_zero hxpt L hLs j'
  have hfI' : pullback D.Hp.F.X D.formIdeal x = spanIn x {m * L.y j'} := hfI
  have hmf : m * L.y j' ∈ D.formIdeal X.ξ := FormIdealMonotonicity.pullback_formIdeal_subset_of_le X hxξ (by
    rw [hfI']
    unfold spanIn
    exact Submodule.subset_span rfl)
  rw [hgen] at hmf
  unfold spanIn at hmf
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hmf
  obtain ⟨a, ha⟩ := hmf
  have ha' : (a : D.Hp.K) * f = m * L.y j' := by
    rw [← ha, Subalgebra.smul_def, smul_eq_mul]
  have hxV' : x ∈ normalizedBlowup D.Hp.F.X D.JJ := hxV
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom0⟩ := hxV'
  have hmu : IsUnitIn X.ξ m := PrimeParameterIdeals.isUnitIn_of_mem_boundaryMonoid D.Hp.F hR0 hdom0 X.ξmem X.ξoff hxξ hm
  set b : D.Hp.K := m⁻¹ * a with hbdef
  have hb : b ∈ X.ξ := mul_mem hmu.2.2 a.2
  have he : L.y j' = b * f := by
    rw [hbdef, mul_assoc, ha', ← mul_assoc, inv_mul_cancel₀ hmu.2.1, one_mul]
  have hf'ξ : L.y j' ∈ X.ξ := hxξ (L.yR j')
  have hf'N : L.y j' ∈ nonUnitsIn X.ξ := by
    refine ⟨hf'ξ, fun hu => hf.2 ⟨hf.1, ?_, ?_⟩⟩
    · rintro h0
      rw [h0, mul_zero] at he
      exact hy0 he
    · have h1 : f * (b * (L.y j')⁻¹) = 1 := by
        rw [← mul_assoc, mul_comm f b, ← he, mul_inv_cancel₀ hy0]
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact mul_mem hb hu.2.2
  have hPξ := PrimeParameterIdeals.isPrime_span_of_isLocalizationOf hloc (L.yR j') hPx hf'N
  exact PrimeParameterIdeals.ne_zero_and_isPrime_span_of_eq_mul hf hf'N.1 hb he hy0 hPξ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
