import Desingularization.SemistableReduction.SncBlowups.LogRegularNormalCrossings
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isNormalVariety_normalizedBlowup (hN : NormalizedBlowupChartDescription k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {I : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : A.IsStable I) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space I) :=
  (hN.var A.F.var hI.1.1).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isPrincipalAt_pullback_of_hasCenter_of_dominates (hI : CoherentIdealProperties k) (hP : SeminormPointProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {I₁ Ψ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI₁ : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space I₁))
    (hN : NormalizedBlowupChartDescription k) (hIΨ : A.IsStable I₁) {w : A.Point} {R R₁ : Subalgebra k A.K} (hR₁ : R₁ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₁)
    (hc : w.HasCenter R) (hd : Desingularization.LogRegularModels.Dominates R R₁) (hpr : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space Ψ) R₁) :
    IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space Ψ) R := by
  have hloc : BirationalAlgebra.IsLocalSubalgebra R := hP.cen_loc hc
  have hov : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I₁) A.space := (hN.var A.F.var hIΨ.1.1).2.1.1
  have e1 := hI.pull_pull (J := Ψ) A.F.var hI₁ hov hloc ⟨R₁, hR₁, hd⟩
  have e2 := hI.pull_at (J := Desingularization.LogRegularModels.pullback A.space Ψ) hI₁ hR₁ hloc hd
  obtain ⟨g, hg⟩ := hpr
  refine ⟨g, ?_⟩
  rw [← e1, e2, hg, Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_spanIn_of_le hd.1]

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.boundsMutually_and_exists_snc_center_of_modelBounds (hPrincipalizationCalculus : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hP : SeminormPointProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    {Z Ψ I₁ I₂ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hZ : A.IsStable Z) (hΨ : A.IsStable Ψ) (h1 : A.IsStable I₁) (h2 : A.IsStable I₂)
    (h1e : ∀ w ∈ A.F.link, (A.ModelBoundsTaylorNorm Z A.unitIdeal w → A.BoundsMutually I₁ Z w) ∧ (A.ModelBoundsTaylorNorm Z Ψ w → IsPrincipalAtCenterOnBlowup A.F I₁ Ψ w))
    (h2o : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) (Desingularization.LogRegularModels.normalizedBlowup A.space I₁))
    (h2s : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₁, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R')
    (h2e : ∀ w ∈ A.F.link, A.ModelBoundsTaylorNorm I₁ A.unitIdeal w → A.BoundsMutually I₂ I₁ w)
    {w : A.Point} (hw : w ∈ A.F.link) (hs : A.ModelBoundsTaylorNorm Z Ψ w) :
    A.BoundsMutually I₂ Z w ∧ ∃ R, IsCenterOnNormalizedBlowup A.F I₂ w R ∧ Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space Ψ) R := by
  have c := hPrincipalizationCalculus A w hw
  have hv1 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isNormalVariety_normalizedBlowup hN A h1
  have hv2 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isNormalVariety_normalizedBlowup hN A h2
  have hZ1 : A.ModelBoundsTaylorNorm Z A.unitIdeal w := (c Z Z Ψ hZ hZ hΨ).2.1 hs
  have e1 : A.BoundsMutually I₁ Z w := (h1e w hw).1 hZ1
  obtain ⟨R₁, ⟨hR₁, hc₁⟩, hpr⟩ := (h1e w hw).2 hs
  have hI1one : A.ModelBoundsTaylorNorm I₁ A.unitIdeal w := (c I₁ I₁ Z h1 h1 hZ).2.1 e1.1
  obtain ⟨R₁', ⟨hR₁', hc₁'⟩, hg₁⟩ := (c I₁ I₁ Z h1 h1 hZ).2.2.1 e1.1
  have hE₁ : R₁' = R₁ := hP.cen_uniq hv1 hR₁' hR₁ hc₁' hc₁
  subst hE₁
  have e2 : A.BoundsMutually I₂ I₁ w := h2e w hw hI1one
  obtain ⟨R, ⟨hR, hcR⟩, _⟩ := (c I₂ I₂ I₁ h2 h2 h1).2.2.1 e2.1
  obtain ⟨R₁'', hR₁'', hd⟩ := h2o R hR
  have hE₂ : R₁'' = R₁' := hP.cen_uniq hv1 hR₁'' hR₁' (hasCenter_of_dominates hcR hd) hc₁'
  subst hE₂
  refine ⟨⟨(c I₂ I₁ Z h2 h1 hZ).1 e2.1 e1.1, (c Z I₁ I₂ hZ h1 h2).1 e1.2 e2.2⟩, R, ⟨hR, hcR⟩,
    h2s R hR R₁'' hR₁'' hd hg₁, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.NormalCrossingsModels.isPrincipalAt_pullback_of_hasCenter_of_dominates hI hP A hv1 hN h1 hR₁'' hcR hd hpr⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels
