import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BaseDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.RegularStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NonUnitInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EquivariantBoundaryVarietySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.ModelBaseExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.model_base_exists_of_snc_models (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.FunctionFieldModelsAreSnc.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ModelBaseExists.{u} p := by
  intro sB Bs UB _ hcl Kf _ _ _ MB hs
  obtain ⟨-, -, -, -, hreg, hpπ, hnd, -, hcl', hun', hgood⟩ := Bs.X.crs
  have hregU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isRegularLocalRing_stalk_opens hreg UB
  have hic : ∀ x, IsIntegrallyClosed (MB.point x) := fun x => by
    have := hregU x
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkRegularityIffImage _ Kf UB MB x).2).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.isIntegrallyClosed_of_isRegularLocalRing _)
  have hvar : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety MB.pointSpace := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.isNormalVarietyOfIntegrallyClosed _ Kf UB MB hic
  have hne : Bs.X.π.comap UB.ι ≠ ⊥ := by
    intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty UB)
    have hsub : (UB : Set Bs.X.V) ⊆ Bs.X.π.support := fun y hy => by
      have : (⟨y, hy⟩ : UB) ∈ ((Bs.X.π.comap UB.ι).support : Set UB) := by
        rw [h, Scheme.IdealSheafData.support_bot]; trivial
      rw [Scheme.IdealSheafData.support_comap] at this
      exact this
    have hi : (UB : Set Bs.X.V) ⊆ interior (closure (Bs.X.π.support : Set Bs.X.V)) :=
      interior_maximal (hsub.trans subset_closure) UB.2
    have hnd' := hnd
    unfold IsNowhereDense at hnd'
    rw [hnd'] at hi
    exact hi x.2
  have hidl : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal MB.pointSpace (MB.idealOfSheaf (Bs.X.π.comap UB.ι)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isCoherentIdealOfIdealSheaf_of_isNoetherianRing _ Kf UB MB _ hne hvar
  have hp : ∀ R ∈ MB.pointSpace, (p : Kf) ∈ MB.idealOfSheaf (Bs.X.π.comap UB.ι) R := by
    rintro _ ⟨x, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.natCast_mem_modelIdeal MB _ p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.natCast_mem_comap UB.ι Bs.X.π p hpπ) x
  have hrg : ∀ R ∈ MB.pointSpace, (1 : Kf) ∈ MB.idealOfSheaf (Bs.X.π.comap UB.ι) R → IsRegularLocalRing R := by
    rintro _ ⟨x, rfl⟩ -
    have := hregU x
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkRegularityIffImage _ Kf UB MB x).1).1 this
  obtain ⟨F, hFX, hFπ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.existsEquivariantBoundaryVariety_of_prime p Kf MB.pointSpace _ hvar hidl hp hrg
  have hpF : ∀ R ∈ F.X, (p : Kf) ∈ F.π R := by rw [hFX, hFπ]; exact hp
  let F' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf 0 :=
    { F with p := p, p_prime := Fact.out, p_nonunit := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.notIsUnitAndNeZeroInLocalization.{u} p).1, pπ := hpF }
  refine ⟨{ F := F', N := Bs.N, N_pos := Bs.one_le_N, snc := ?_ }, hFX, hFπ, rfl, rfl⟩
  intro R hR
  change R ∈ F.X at hR
  rw [hFX] at hR
  obtain ⟨x, rfl⟩ := hR
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal F.π _
  rw [hFπ]
  exact hS Bs.X.V Bs.X.π Bs.X.B hreg hcl' hun' hgood UB UB.ι Kf MB x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.ModelBaseExistence
