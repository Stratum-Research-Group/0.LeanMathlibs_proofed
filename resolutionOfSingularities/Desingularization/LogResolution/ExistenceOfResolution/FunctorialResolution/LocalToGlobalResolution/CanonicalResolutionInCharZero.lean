import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalResolutionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CanonicalResolutionInCharZero
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isNormalScheme_of_isRegularLocalRing {X : Scheme.{u}} (h : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X := fun x =>
  haveI := h x
  ⟨_root_.IsRegularLocalRing.isDomain _, _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isNormalizedBlowup_of_isBlowup_of_normal {S W : Scheme.{u}} (π : W ⟶ S) (I : S.IdealSheafData) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I)
    (hn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I := by
  refine ⟨W, π, 𝟙 W, h, Category.id_comp _, inferInstance, hn, ⊤, ?_, inferInstance, ?_⟩
  · simp [dense_univ]
  · simp [dense_univ]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.allLocallyCanonicalCharZero_of_localResolution (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalResolutionAtCharZeroPoints.{u}) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsLocallyCanonicalOfNormalizedBlowup.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllLocallyCanonicalCharZero.{u} := by
  intro j R V ξ hgen hchar
  obtain ⟨K, Xp, π, hbl, hreg, hsupp, hoff, hinv⟩ := hL j R V ξ hgen hchar
  have hnbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isNormalizedBlowup_of_isBlowup_of_normal π K hbl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isNormalScheme_of_isRegularLocalRing hreg)
  obtain ⟨J, hJok, hJinv⟩ := hA j R V ξ hgen K K Xp π hnbl hreg hbl.1
    (fun x hx => by
      by_contra hxK
      apply hx
      haveI := hoff x hxK
      exact ⟨_root_.IsRegularLocalRing.isDomain _, _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _⟩)
    (fun _ h => h) hsupp hinv hinv
  exact ⟨V, ⟨𝟙 V.X, inferInstance⟩, ξ, rfl, J, hJok, hJinv⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CanonicalResolutionInCharZero
