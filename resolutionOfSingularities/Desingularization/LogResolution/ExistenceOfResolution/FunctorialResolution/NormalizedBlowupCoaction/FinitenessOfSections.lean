import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.IntegrallyClosedLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.FinitenessOfSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isFinite_of_isNormalizedBlowup {X Y : Scheme.{u}} {ν : Y ⟶ X} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) : IsFinite ν := by
  obtain ⟨B, b, ν', hb, hcomp, hfin, -⟩ := h
  have : IsIso b := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isIso_of_isBlowup_unitIdeal hb
  have : IsFinite ν' := hfin
  subst hcomp
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_isIntegral {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE} {t} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t)
    {Nu : Scheme.{u}} {ν : Nu ⟶ Er.I.subscheme} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) (U : E.EE.affineOpens) :
    ((ν ≫ Er.I.subschemeι).app (q ⁻¹ᵁ U.1)).hom.IsIntegral := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isFinite_of_isNormalizedBlowup hN
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf h
  have hA : IsAffineOpen (q ⁻¹ᵁ U.1) := U.2.preimage q
  exact IsIntegralHom.isIntegral_app _ _ hA

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mem_range_of_isIntegral_away {X Nu : Scheme.{u}} {ν : Nu ⟶ X} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤)
    {W : Nu.Opens} (hW : IsAffineOpen W) (τ : Γ(Nu, W)) (hτ : τ ∈ nonZeroDivisors Γ(Nu, W))
    (x : Localization.Away τ) (hx : IsIntegral Γ(Nu, W) x) : x ∈ (algebraMap Γ(Nu, W) (Localization.Away τ)).range := by
  obtain ⟨-, -, -, hNn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.finiteType_quasiCompact_separated_normal_of_normalizedBlowup_unitIdeal hN
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.integrallyClosed_away_of_localizations _ hτ ?_ x hx
  intro P hP
  let y : PrimeSpectrum Γ(Nu, W) := ⟨P, hP⟩
  have hy : hW.fromSpec y ∈ W := by
    have : hW.fromSpec.base y ∈ Set.range hW.fromSpec.base := ⟨y, rfl⟩
    rw [hW.range_fromSpec] at this
    exact this
  let _ := TopCat.Presheaf.algebra_section_stalk Nu.presheaf ⟨hW.fromSpec y, hy⟩
  exact ⟨Nu.presheaf.stalk (hW.fromSpec y), inferInstance, _, hW.isLocalization_stalk' y hy, (hNn _).1, (hNn _).2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_injective_of_isNormalizedBlowup (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Nu : Scheme.{u}} {ν : Nu ⟶ Er.I.subscheme} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤)
    (V : Er.I.subscheme.Opens) : Function.Injective (ν.app V) := by
  have := Er.red
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isIso_restrict_basicOpen_boundaryFunction (Er := Er) hN
  set O := Er.I.subscheme.basicOpen (Er.I.subschemeι.appTop Er.T') with hO
  have hOd : Dense (O : Set Er.I.subscheme) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.dense_basicOpen_of_germ_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.germ_subscheme_parameter_ne_zero Er)
  have hOr : ∀ z ∈ O, ∃ w : Nu, ν.base w = z := by
    intro z hz
    let z' : O.toScheme := ⟨z, hz⟩
    refine ⟨((inv (ν ∣_ O)).base z').1, ?_⟩
    have e1 := congrArg (fun f : O.toScheme ⟶ O.toScheme => f.base z') (IsIso.inv_hom_id (ν ∣_ O))
    have e2 := congrArg (fun f : (ν ⁻¹ᵁ O).toScheme ⟶ Er.I.subscheme => f.base ((inv (ν ∣_ O)).base z'))
      (morphismRestrict_ι ν O)
    simp only [Scheme.Hom.comp_base, TopCat.comp_app, Scheme.Hom.id_base, TopCat.id_app] at e1 e2
    rw [e1] at e2
    exact e2.symm
  rw [injective_iff_map_eq_zero]
  intro s hs
  apply AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot
  by_contra hne
  obtain ⟨z0, hz0⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne
  obtain ⟨z, hzs, hzO⟩ := hOd.inter_open_nonempty _ (Er.I.subscheme.basicOpen s).2 ⟨z0, hz0⟩
  obtain ⟨w, rfl⟩ := hOr z hzO
  have : w ∈ ν ⁻¹ᵁ Er.I.subscheme.basicOpen s := hzs
  rw [Scheme.preimage_basicOpen, hs, Scheme.basicOpen_zero] at this
  exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.FinitenessOfSections
