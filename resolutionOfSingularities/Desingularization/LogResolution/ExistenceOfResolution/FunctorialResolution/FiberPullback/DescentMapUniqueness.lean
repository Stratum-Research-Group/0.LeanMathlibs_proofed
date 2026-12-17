import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.DescentMapUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.descent_map_unique (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hFl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsFlatAlongDescent.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.DescentMapUnique.{u} p := by
  intro Tr hTr κ δ E E' D D' hE hE' hD hD' a b hab
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, -⟩ := hD'
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E' D' := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  have hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E' := ⟨D'.Er, D'.q, D'.t, a1, a2, a3, a4, D'.U, a5⟩
  obtain ⟨hred, hp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isReduced_and_char_ne_zero_of_flat hRS hFl hTr hE' hA D' h0
  have hab' : a ≫ D.ν = b ≫ D.ν := by
    rw [← cancel_mono D.Er.I.subschemeι]
    simpa only [Category.assoc] using hab
  haveI := hred
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.normalization_mono_of_char_ne_zero hD.2.2.2.2.2.1 hp a b hab'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.DescentMapUniqueness
