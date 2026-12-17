import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchParameters.PatchParameters
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
def PatchDataExists (Hm : S.AmbientFunctionField → Prop) : Prop :=
  ∀ _T6 : S.TubeCover, S.SmoothChartsExist → S.NormalizedIdealsExist → S.CenterSpansAgree → S.FactorSpansAgree → S.ToFieldInjective →
  Hm 1 → (∀ n : ℕ, Hm (S.tCoordinate ^ n)) →
  (∃ Hs : Finset (MvPolynomial (Fin S.L) k), (∀ h ∈ Hs, h ∈ S.quotientIdealA ∧ Hm (S.baseEmbedding h)) ∧
    S.quotientIdealA ≤ (Ideal.span (Hs : Set (MvPolynomial (Fin S.L) k)) ⊔ S.quotientIdealI).radical) →
  (∀ h ∈ S.quotientIdealA, ∀ hh : S.baseEmbedding h ≠ 0, Hm (S.baseEmbedding h) →
    ∃ (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (Bs : Finset (S.DilatationPolynomialRing h)), S.chartParameter h ^ S.innerBound ∈ 𝔞 ∧
      (∀ φ', S.IsCoordinateCompatible h φ' → S.BlowupChartCharacterizesFrameLocus h φ' 𝔞 𝔟) ∧ (Bs : Set (S.DilatationPolynomialRing h)) ⊆ 𝔟 ∧ (∀ b ∈ Bs, Hm (toField hh b)) ∧
      𝔟 ≤ (Ideal.span (Bs : Set (S.DilatationPolynomialRing h))).radical) →
  ∃ D : S.PatchAtlas, D.IsAdmissible ∧ D.AllPatchesStandardOrTrivial ∧ D.IsCovering ∧ ∀ a, Hm (D.firstDenominator a) ∧ Hm (D.secondDenominator a)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
