import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.RestrictionIsomorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.TransferredGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.WeightsOfSigma
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
  {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.app_comp_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (U : C.Opens) (b : Γ(C, U)) :
    f.app (g ⁻¹ᵁ U) (g.app U b) = (f ≫ g).app U b := by
  rw [Scheme.Hom.comp_app]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.mem_weight_of_sigma (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) {V : X.FS.Opens} {c : Γ(X.FS, V)} {m : ℤ}
    (hc : ∀ V'' ∈ X.D.gY.St, ∀ (_ : V''.1 ≤ X.D.φ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ)) (h2 : X.σ ⁻¹ᵁ V''.1 ≤ V),
      ∃ s ∈ X.D.gY.wt V'' m, X.σ.app V''.1 s = X.FS.presheaf.map (homOfLE h2).op c) :
    c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ V m := by
  obtain ⟨-, -, -, -, -, -, -, hgN, hgY, -, hφ, -, -⟩ := hX.2.2.1.1
  have Hσ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_hypotheses hRS hX).1
  have Hπ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.projection_hypotheses hX
  intro U'' hU'' hU''O hU''V
  obtain ⟨t, ht⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_bijective Hπ hU''O).2 (X.FS.presheaf.map (homOfLE hU''V).op c)
  refine ⟨t, ?_, ht⟩
  intro W hW hWU
  have hWO : W.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ) := hWU.trans hU''O
  have hπW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_bijective Hπ hWO
  have hinj : Function.Injective (X.D.φ.app W.1) := by
    intro a b hab
    apply hπW.1
    show (X.σ ≫ X.D.φ).app W.1 a = (X.σ ≫ X.D.φ).app W.1 b
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.app_comp_apply, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.app_comp_apply, hab]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.mem_weight_of_local hgN hgY hφ hW hinj
  intro z hz
  obtain ⟨V0, hV0, hzV0⟩ := hgY.1 z
  obtain ⟨V'', hV'', W', -, hzV'', -, hW'W, hV''W'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_graded_cover hgN hgY hφ hW hV0 z hz hzV0
  have hV''W : V''.1 ≤ X.D.φ ⁻¹ᵁ W.1 := hV''W'.trans (X.D.φ.preimage_mono hW'W)
  have h1 : V''.1 ≤ X.D.φ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ) := hV''W.trans (X.D.φ.preimage_mono hWO)
  have h2 : X.σ ⁻¹ᵁ V''.1 ≤ V := fun y hy => hU''V (hWU (hV''W hy))
  obtain ⟨s, hs, hse⟩ := hc V'' hV'' h1 h2
  refine ⟨V'', hV'', hV''W, hzV'', ?_⟩
  have hσinj := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_bijective Hσ (h1.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.preimage_complement_le X δ))).1
  convert hs using 1
  apply hσinj
  rw [hse, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict X.σ hV''W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.app_comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict (X.σ ≫ X.D.φ) hWU]
  change X.FS.presheaf.map _ (X.FS.presheaf.map _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X).app U''.1 t)) = _
  rw [ht, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  erw [← Functor.map_comp, ← Functor.map_comp]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.WeightsOfSigma
