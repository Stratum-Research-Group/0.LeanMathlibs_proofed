import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.IdealSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.GluingCoactionData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.StandardWeights
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE} {t} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t) :
    IsAffineHom q :=
  MorphismProperty.of_isPullback h.1.flip inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isNormalizedBlowup {X Y : Scheme.{u}} {ν : Y ⟶ X} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) : IsAffineHom ν := by
  obtain ⟨B, b, ν', hb, hcomp, hfin, -⟩ := h
  have : IsIso b := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isIso_of_isBlowup_unitIdeal hb
  have : IsFinite ν' := hfin
  subst hcomp
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.preimage_isAffineOpen {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE} {t} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t)
    {Nu : Scheme.{u}} {ν : Nu ⟶ Er.I.subscheme} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) (U : E.EE.affineOpens) :
    IsAffineOpen (q ⁻¹ᵁ U.1) ∧ IsAffineOpen ((ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U.1)) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isUpOf h
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isAffineHom_of_isNormalizedBlowup hN
  have h1 : IsAffineOpen (q ⁻¹ᵁ U.1) := U.2.preimage q
  exact ⟨h1, h1.preimage _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.inf_isAffineOpen (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (U₁ U₂ : E.EE.affineOpens) : IsAffineOpen (U₁.1 ⊓ U₂.1) := by
  have := E.sep
  have : IsSeparated (terminal.from E.EE) := by
    rw [show terminal.from E.EE = E.s ≫ terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  exact U₁.2.inf U₂.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection_nonZeroDivisor (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Nu : Scheme.{u}} {ν : Nu ⟶ Er.I.subscheme} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤)
    (V : Nu.Opens) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er (ν ≫ Er.I.subschemeι) V ∈ nonZeroDivisors Γ(Nu, V) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isReduced_of_normalizedBlowup_unitIdeal hN
  have := Er.red
  have hD : Dense (Nu.basicOpen ((ν ≫ Er.I.subschemeι).appTop Er.T') : Set Nu) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← Scheme.preimage_basicOpen_top]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentNowhereDense.dense_preimage_normalized_blowup hN (Er.I.subscheme.basicOpen _).2
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.dense_basicOpen_of_germ_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.germ_subscheme_parameter_ne_zero Er))
  have key : ∀ x : Γ(Nu, V), x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection Er (ν ≫ Er.I.subschemeι) V = 0 → x = 0 := by
    intro x hx
    apply AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot
    have h0 : Nu.basicOpen x ⊓ Nu.basicOpen ((ν ≫ Er.I.subschemeι).appTop Er.T') = ⊥ := by
      have := congrArg Nu.basicOpen hx
      rw [Scheme.basicOpen_mul, Scheme.basicOpen_zero] at this
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.tSection at this
      rw [Scheme.basicOpen_res] at this
      rw [← this, ← inf_assoc, inf_eq_left.mpr (Nu.basicOpen_le x)]
    by_contra hne
    obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne
    obtain ⟨w, hw1, hw2⟩ := hD.inter_open_nonempty _ (Nu.basicOpen x).2 ⟨z, hz⟩
    have : w ∈ (Nu.basicOpen x ⊓ Nu.basicOpen ((ν ≫ Er.I.subschemeι).appTop Er.T')) := ⟨hw1, hw2⟩
    rw [h0] at this
    exact this
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.AffinePreimages
