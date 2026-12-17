import Desingularization.FunctorialResolution.JetTubes.ChartNormalization.IntegralPullbacks
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

end JetSetup
end
end Desingularization.FunctorialResolution.JetTubes

namespace Desingularization.FunctorialResolution.JetTubes.ChartNormalization
open Desingularization.FunctorialResolution.JetTubes.JetSetup
noncomputable section
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

variable {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.toField hh b ≠ 0)

theorem exists_mem_normalization_of_isIntegral (𝔞 : Ideal (S.DilatationPolynomialRing h)) {x : S.AmbientFunctionField} (hx : IsIntegral (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.adjoinedBlowupChart hh 𝔞 b) x) :
    ∃ y : S.ParameterAwayLocalization h b, y ∈ S.normalizedChart h 𝔞 b ∧ _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb y = x := by
  let _ : Algebra (S.adjoinedChart h 𝔞 b) S.AmbientFunctionField :=
    ((_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb).comp (algebraMap (S.adjoinedChart h 𝔞 b) (S.ParameterAwayLocalization h b))).toAlgebra
  have hA : ∀ d : S.adjoinedChart h 𝔞 b, algebraMap (S.adjoinedChart h 𝔞 b) S.AmbientFunctionField d = _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.localizedRingToField hh b hb d.1 :=
    fun _ => rfl
  have hxC := isIntegral_normalizedPatch_of_prepatch hh b hb 𝔞 hA hx
  obtain ⟨y, rfl⟩ := mem_range_of_isIntegral hh b hb (R := S.adjoinedChart h 𝔞 b) (fun r => ⟨r.1, (hA r).symm⟩) hxC
  exact ⟨y, (mem_integralClosure_iff _ _).2 (isIntegral_of_isIntegral_localizedMap hh b hb 𝔞 hA hxC), rfl⟩

end
end Desingularization.FunctorialResolution.JetTubes.ChartNormalization

namespace Desingularization.FunctorialResolution.JetTubes
open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
noncomputable section
namespace JetSetup
variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

set_option maxHeartbeats 4000000 in
theorem normalizedPatch_iso (S : JetSetup k A K Q q m) : S.BlowupRingEmbeds := by
  intro h hh 𝔞 b hb
  refine ⟨(Desingularization.FunctorialResolution.JetTubes.ChartNormalization.localizedMap_injective hh b hb).comp Subtype.val_injective, ?_⟩
  let Im : Subalgebra k S.AmbientFunctionField :=
    { (blowupRingToField hh 𝔞 b hb).range.toSubsemiring with
      algebraMap_mem' := fun c => ⟨algebraMap (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b)
          (Desingularization.FunctorialResolution.JetTubes.ChartNormalization.chartEval S h (MvPolynomial.C c)), by
        show localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (Desingularization.FunctorialResolution.JetTubes.ChartNormalization.chartEval S h (MvPolynomial.C c))) = _
        rw [localizedRingToField_algebraMap, Desingularization.FunctorialResolution.JetTubes.ChartNormalization.toFunctionField_chartEval, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply]⟩ }
  have hle : idealBlowupChart hh 𝔞 b ≤ Im := by
    refine Algebra.adjoin_le ?_
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Desingularization.FunctorialResolution.JetTubes.ChartNormalization.exists_mem_normalization_of_isIntegral hh b hb 𝔞 hy
    exact ⟨⟨w, hw⟩, rfl⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact blowupRingToField_mem hh 𝔞 b hb z
  · intro hx
    exact hle hx

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
