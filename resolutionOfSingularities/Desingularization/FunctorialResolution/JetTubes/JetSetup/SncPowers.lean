import Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.FramePowers
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoherenceProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

noncomputable section

namespace JetSetup

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem powers_snc {ι : Type} [Finite ι] (Ach : ι → Subalgebra k S.AmbientFunctionField) (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2))
    (hch : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal F.X J) (hsnc : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R) :
    ∃ d : ℕ, 1 ≤ d ∧ S.PowersRegularOver Ach hco J d := by
  have : Desingularization.PerfectBaseField k := ⟨S.perfectField⟩
  obtain ⟨d, hd, hreg⟩ :=
    Desingularization.FunctorialResolution.JetTubes.BlowupChartPowers.powers_snc_of_frame F Ach hch J hJ hsnc
  exact ⟨d, hd, fun i => hreg i _⟩

theorem powers_snc_of_equivariantResolvingIdeal {ι Λ : Type} [Finite ι] (gY : Desingularization.FunctorialResolution.VectorExtensionGroup.LinearRepresentationData k S.jetData.rank (S.L + S.jetData.rank))
    (aY : S.AmbientFunctionField →ₐ[k] Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2))
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
    (hch : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (hER : S.EquivariantResolvingIdeal gY aY F Ach ci cj hh J) : ∃ d : ℕ, 1 ≤ d ∧ S.PowersRegularOver Ach hco J d := by
  obtain ⟨hadm, -, -, hsnc⟩ := hER
  exact S.powers_snc Ach hco F hch J hadm.1 hsnc

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
