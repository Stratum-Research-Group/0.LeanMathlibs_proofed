import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GradedMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FormIdealMonotone
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalizationMemSpace
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousChartAtDivisorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals

open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace FormIdealMonotonicity
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PrimeParameterIdeals
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdealMonotonicity.exists_ne_zero_mem_formIdeal_piece_zero {D : DivisorConstructionData Λ p e t} (X : TorsorPointExtension.GenericTorsorPoint D) {f : D.Hp.K} (hgen : D.formIdeal X.ξ = spanIn X.ξ {f}) (hf0 : f ≠ 0) :
    ∃ z ∈ D.formIdeal X.ξ, z ≠ 0 ∧ z ∈ D.Hp.F.G.pc 0 := by
  set Gen : Set D.H.K := {z | ∃ x : D.ym.η, ∃ RY ∈ D.S.FY.X, RY ≤ D.ym.η ∧ (x : D.S.KY) ∈ D.fd.ideal ⟨D.j, D.hj⟩ RY ∧
    (∀ y : D.ym.η, (y : D.S.KY) ∈ RY → D.ym.ρ y ∈ D.xm.η) ∧ z = D.ym.ρ x} with hGen
  have hdom : Dominates (comapBase (K := D.H.K) X.ξ) D.xm.η := by rw [X.ξover]; exact ⟨le_rfl, fun _ h => h⟩
  have hsub : D.formIdeal X.ξ ⊆ spanIn X.ξ (algebraMap D.H.K D.Hp.K '' Gen) := by
    apply PrimeParameterIdeals.spanIn_subset_of_subset_spanIn le_rfl
    rintro _ ⟨g, ⟨R, -, hRd, hg⟩, rfl⟩
    have hRη : R ≤ D.xm.η := by rw [← X.ξover]; exact hRd.1
    have hg' := pullbackAlong_mono D.S.FY.X D.ym.η D.ym.ρ (D.fd.ideal ⟨D.j, D.hj⟩) hRη hg
    exact algebraMap_mem_spanIn_image (fun r hr => by rw [← X.ξover] at hr; exact hr) hg'
  have hfmem : f ∈ D.formIdeal X.ξ := by rw [hgen]; unfold spanIn; exact Submodule.subset_span rfl
  obtain ⟨z, ⟨_, ⟨x, RY, hRY, hle, hx, hρ, rfl⟩, rfl⟩, hz0⟩ :
      ∃ z ∈ algebraMap D.H.K D.Hp.K '' Gen, z ≠ 0 := by
    by_contra hno
    push Not at hno
    have h0 : spanIn X.ξ (algebraMap D.H.K D.Hp.K '' Gen) ⊆ {0} := by
      intro y hy
      unfold spanIn at hy
      rw [SetLike.mem_coe, Submodule.span_eq_bot.2 hno] at hy
      exact hy
    exact hf0 (h0 (hsub hfmem))
  refine ⟨_, ?_, hz0, ?_⟩
  · unfold DivisorConstructionData.formIdeal pullToExtension spanIn
    refine Submodule.subset_span ⟨D.ym.ρ x, ⟨D.xm.η, D.xm.mem, hdom, ?_⟩, rfl⟩
    unfold pullbackAlong spanIn
    exact Submodule.subset_span ⟨x, RY, hRY, hle, hx, hρ, rfl⟩
  · have := D.isRadiusTorsorFrame.2.2.2.2.2.1 0 _ (D.ym.deg0 x)
    rwa [snoc_zero_zero] at this

end FormIdealMonotonicity

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.genericSlicePrimeHomogeneous_of_modelProperties (hM : ModelProperties Λ) : GenericSlicePrimeHomogeneous Λ p κ red s t φ := by
  intro hFrobeniusLiftBase
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hFrobeniusLiftBase; haveI := hFrobeniusLiftBase.isDomain; haveI := hFrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase; haveI := hFrobeniusLiftBase.charZero
  intro D X f hf hgen hf0 hP
  have hG : GradingProperties Λ := gradingProperties_of_chartAxioms Λ (chartAxioms_of_isNoetherianRing Λ)
  set η := TorsorPointExtension.localizationAtForm X f hf.1 with hηdef
  have hmod : D.Hp.F.IsBlowupModel D.blowupSpace := hM.isModel_blowup (hM.self D.Hp.F).1 D.q
  have hvar := hM.var hmod
  have hξV : X.ξ ∈ D.blowupSpace := ((hvar.2.2.2.2.2 X.ξ).mpr ⟨X.ξmem, X.ξoff⟩).1
  obtain ⟨A, hA, hAinv, hξA, hAV⟩ := hvar.2.1 X.ξ hξV
  have hηA : η ∈ spec A := NormalAffineChart.mem_spec_trans hξA ⟨_, hP, rfl⟩
  refine ⟨A, hA, hAinv, hηA, hAV, ?_⟩
  intro a haA haN
  have hloc : IsLocalSubalgebra η := TorsorPointExtension.localization_isLocal hP
  have hAη : IsLocalizationOf A η := (NormalAffineChart.mem_spec_iff.1 hηA).2
  have hmax : nonUnitsIn η = spanIn η {f} := TorsorPointExtension.nonUnits_localization_eq_spanIn hP
  have hξη : X.ξ ≤ η := TorsorPointExtension.point_le_localization X hf.1
  have hfN : f ∈ nonUnitsIn η := ⟨hξη hf.1, TorsorPointExtension.generator_not_isUnitIn_localization hP⟩
  have hηpt : IsChartPoint η := ⟨A, hA, hηA⟩
  obtain ⟨z, hzI, hz0, hzpc⟩ := FormIdealMonotonicity.exists_ne_zero_mem_formIdeal_piece_zero X hgen hf0
  rw [hgen] at hzI
  have hzξ : z ∈ X.ξ := by
    unfold spanIn at hzI
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hzI
    rw [← hc, Subalgebra.smul_def, smul_eq_mul]; exact mul_mem c.2 hf.1
  have hzN : z ∈ nonUnitsIn η := by
    rw [hmax]; exact PrimeParameterIdeals.spanIn_mono hξη le_rfl hzI
  have h1 : z ∈ spanIn X.ξ {1} := by
    unfold spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨z, hzξ⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  obtain ⟨h, hhA, ⟨l, hl⟩, hhu, hhz⟩ := hG.denom hAinv hξA (S := {1})
    (fun y hy => ⟨0, by rw [Set.mem_singleton_iff.1 hy]; exact D.Hp.F.G.one⟩) ⟨0, hzpc⟩ h1
  have hgA : h * z ∈ A := by
    unfold spanIn at hhz
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hhz
    rw [← hc, Subalgebra.smul_def, smul_eq_mul, mul_one]; exact c.2
  have hgpc : h * z ∈ D.Hp.F.G.pc (l + 0) := D.Hp.F.G.mul _ _ _ _ hl hzpc
  rw [add_zero] at hgpc
  have hg0 : h * z ≠ 0 := mul_ne_zero hhu.2.1 hz0
  have hgN : ¬ IsUnitIn η (h * z) := by
    intro hu
    rw [mul_comm] at hu
    exact hzN.2 (NormalAffineChart.IsUnitIn.of_mul_left hu hzN.1 (hξη hhu.1))
  letI : DecidableEq (Lex (Fin (D.j + 1) → ℤ)) := fun a b => LinearOrder.toDecidableEq a b
  letI : GradedRing (LexGrading.lexGrading D.Hp.F.G A) := PrimeParameterIdeals.gradedRingOfIsHomogeneous hG D.Hp.F.G hAinv
  set P := NormalAffineChart.comapMaximalIdeal hAη.1 hloc with hPdef
  have hP'p : ((P.homogeneousCore (LexGrading.lexGrading D.Hp.F.G A)).toIdeal).IsPrime :=
    (NormalAffineChart.comapMaximalIdeal_isPrime hAη.1 hloc).homogeneousCore
  have hgP' : (⟨h * z, hgA⟩ : A) ∈ (P.homogeneousCore (LexGrading.lexGrading D.Hp.F.G A)).toIdeal :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨toLex l, hgpc⟩ ((NormalAffineChart.mem_comapMaximalIdeal_iff hAη.1 hloc _).2 hgN)
  have hle := PrimeParameterIdeals.comapMaximalIdeal_le_of_ne_zero_mem hηpt hloc hAη hfN hmax hP'p (Ideal.toIdeal_homogeneousCore_le _ _) hgP' hg0
  have haP : (⟨a, haA⟩ : A) ∈ P := (NormalAffineChart.mem_comapMaximalIdeal_iff hAη.1 hloc _).2 haN.2
  exact PrimeParameterIdeals.mem_closure_of_mem_maxHomogeneousSubideal hG D.Hp.F.G hAinv P (fun x => x ∈ nonUnitsIn η)
    (fun y hy => ⟨hAη.1 y.2, (NormalAffineChart.mem_comapMaximalIdeal_iff hAη.1 hloc y).1 hy⟩) ⟨a, haA⟩ (hle haP)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
