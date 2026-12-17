import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.SmallOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TorsionFreeness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.BoundaryFunctionIso
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.EquivariantComparisonMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.comparisonMap_isHom {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {q : Er.EE ⟶ E.EE} {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er}
    (hRH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U) {Nu : Scheme.{u}} {ν : Nu ⟶ Er.I.subscheme} (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤)
    (φ : U.Ifff.subscheme ⟶ Nu) (hφ : φ ≫ ν ≫ Er.I.subschemeι = U.Ifff.subschemeι ≫ U.secondTowerToBase)
    (cN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu) (hcN : cN.IsAdmissible) (hNu : cN.IsWeightedOver Er q (ν ≫ Er.I.subschemeι))
    (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.Ifff.subscheme) (hcY : cY.IsAdmissible) (hYu : cY.IsWeightedOver Er q (U.Ifff.subschemeι ≫ U.secondTowerToBase))
    (href : ∀ W ∈ cN.charts, ∀ V ∈ cY.charts, ∀ y : U.Ifff.subscheme, y ∈ V.1 → φ y ∈ W.1 →
      ∃ V' ∈ cY.charts, y ∈ V'.1 ∧ V'.1 ≤ V.1 ∧ V'.1 ≤ φ ⁻¹ᵁ W.1) :
    ∃ cY' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.Ifff.subscheme, cY'.IsAdmissible ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cN cY' φ := by
  have hRH' := hRH
  obtain ⟨-, -, hUp, -, -, -, hRun⟩ := hRH'
  have hP := hUp.1.1
  have hT := hUp.1.2.1
  have hw := hUp.1.2.2.1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupGenericIso.isIso_restrict_basicOpen_boundaryFunction (Er := Er) hν
  have hs := hRun.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htf : ∀ (V : U.Ifff.subscheme.Opens) (a : Γ(U.Ifff.subscheme, V)),
      U.Ifff.subscheme.presheaf.map (homOfLE le_top).op ((U.Ifff.subschemeι ≫ U.secondTowerToBase).appTop Er.T') * a = 0 →
        a = 0 := by
    intro V a ha
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.torsionFree_of_saturated U.Ifff (U.secondTowerToBase.appTop Er.T') (fun W g hg => ?_) V a ha
    obtain ⟨k, hk⟩ := (hs W _).mp hg
    exact (hs W g).mpr ⟨k + 1, by rw [pow_succ, mul_assoc]; exact hk⟩
  have hcompat : ∀ W ∈ cN.charts, ∀ V ∈ cY.charts, ∀ h : V.1 ≤ φ ⁻¹ᵁ W.1, ∀ (s : Γ(Nu, W.1)) (l : ℤ),
      (cY.coaction V (φ.appLE W.1 V.1 h s)).coeff l = φ.appLE W.1 V.1 h ((cN.coaction W s).coeff l) := by
    intro W hW V hV h s l
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq V.1 _ _ fun y hy => ?_
    obtain ⟨W1, hW1, U0, -, hyW1, hW1le⟩ := hNu.1 (φ y)
    obtain ⟨W2, hW2, hyW2, hW2W, hW2W1⟩ := hcN.2.1 W hW W1 hW1 (φ y) (h hy) hyW1
    obtain ⟨V2, hV2, hyV2, hV2V, hV2W2⟩ :=
      href W2 hW2 V hV y hy hyW2
    refine ⟨V2.1, hV2V, hyV2, ?_⟩
    rw [← hcY.2.2.2.2.1 V hV V2 hV2 hV2V, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE_of_le φ hW2W hV2V h hV2W2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE_of_le φ hW2W hV2V h hV2W2,
      ← hcN.2.2.2.2.1 W hW W2 hW2 hW2W s l]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.coaction_compat_on_small_opens hP hT hw ν φ _ hφ cN hcN hNu cY hcY hYu htf U0 W2 hW2 (hW2W1.trans hW1le) V2 hV2
      hV2W2 _ l
  refine ⟨⟨{V | V ∈ cY.charts ∧ ∃ W ∈ cN.charts, V.1 ≤ φ ⁻¹ᵁ W.1}, cY.coaction⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y
    obtain ⟨W, hW, hyW⟩ := hcN.1 (φ y)
    obtain ⟨V, hV, hyV⟩ := hcY.1 y
    obtain ⟨V', hV', hyV', -, hV'W⟩ :=
      href W hW V hV y hyV hyW
    exact ⟨V', ⟨hV', W, hW, hV'W⟩, hyV'⟩
  · rintro V1 ⟨hV1, W, hW, hV1W⟩ V2 ⟨hV2, -⟩ x hx1 hx2
    obtain ⟨V3, hV3, hx3, h31, h32⟩ := hcY.2.1 V1 hV1 V2 hV2 x hx1 hx2
    exact ⟨V3, ⟨hV3, W, hW, h31.trans hV1W⟩, hx3, h31, h32⟩
  · intro V hV f; exact hcY.2.2.1 V hV.1 f
  · intro V hV f l; exact hcY.2.2.2.1 V hV.1 f l
  · intro V1 hV1 V2 hV2 h f l; exact hcY.2.2.2.2.1 V1 hV1.1 V2 hV2.1 h f l
  · rintro V ⟨hV, W, hW, hVW⟩ l f hf
    exact ⟨hcY.2.2.2.2.2 V hV l f hf, W, hW, (U.Ifff.subscheme.basicOpen_le f).trans hVW⟩
  · intro y
    obtain ⟨W, hW, hyW⟩ := hcN.1 (φ y)
    obtain ⟨V, hV, hyV⟩ := hcY.1 y
    obtain ⟨V', hV', hyV', -, hV'W⟩ :=
      href W hW V hV y hyV hyW
    exact ⟨V', ⟨hV', W, hW, hV'W⟩, W, hW, hyV', hV'W⟩
  · rintro W hW V ⟨hV, -⟩ h s l
    exact hcompat W hW V hV h s l

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.comparisonMapEquivariant_of_upComp_of_refinement (hUC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.IsUpStableUnderEquivariantMaps.{u} p) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.StandardOpensRefineAlongComparison.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.CoactionTransfersAlongLift.{u} p := by
  intro Tr κ E Er q t U hRH Nu ν hν φ hφ cN hcN hNu cW hcW hWu cY hcY hYW
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.comparisonMap_isHom hRH hν φ hφ cN hcN hNu cY hcY (hUC Er q cW cY _ _ hcW hcY hYW hWu)
    (fun W hW V hV y hy hyW => hR Tr κ E Er q t U hRH Nu ν hν φ hφ cN hcN hNu cW hcW hWu cY hcY hYW W hW V hV y hy hyW)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.EquivariantComparisonMap
