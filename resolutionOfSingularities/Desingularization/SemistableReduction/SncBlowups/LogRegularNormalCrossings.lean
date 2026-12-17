import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} {R R₁ : Subalgebra k K}
    (hc : w.HasCenter R) (hd : Desingularization.LogRegularModels.Dominates R R₁) : w.HasCenter R₁ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ?_⟩
  have hfR := hd.1 hf
  refine ⟨(hc.2 f hfR).1, ?_⟩
  rw [(hc.2 f hfR).2]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn
    exact (hd.2 ⟨hf, hn⟩).2

theorem isRegularWithNormalCrossings_congr {K : Type u} [Field K] [Algebra k K] {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : π R = π' R) (hs : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings at *
  rw [← h]
  exact hs

theorem isLogRegular_of_isRegularWithNormalCrossings {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (hs : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) : Desingularization.LogRegularModels.IsLogRegular π R := ⟨hs.choose⟩

theorem isOpenSubspace_self (hV : BirationalAlgebra.NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    (h : Desingularization.LogRegularModels.IsNormalVariety W) : Desingularization.LogRegularModels.IsOpenSubspace W W :=
  ⟨le_rfl, fun _ hR => hV.pt h hR⟩

theorem isNormalVariety_normalizedBlowup (hN : NormalizedBlowupChartDescription k) (A : LocalizedFrame k) {I : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI : A.IsStable I) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space I) :=
  (hN.var A.F.var hI.1.1).1

theorem isPrincipalAt_pullback_of_hasCenter_of_dominates (hI : CoherentIdealProperties k) (hP : SeminormPointProperties k) (A : LocalizedFrame k) {I₁ Ψ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hI₁ : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space I₁))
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

theorem boundsMutually_and_exists_snc_center_of_modelBounds (hPrincipalizationCalculus : PrincipalizationCalculus k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hP : SeminormPointProperties k) (A : LocalizedFrame k)
    {Z Ψ I₁ I₂ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hZ : A.IsStable Z) (hΨ : A.IsStable Ψ) (h1 : A.IsStable I₁) (h2 : A.IsStable I₂)
    (h1e : ∀ w ∈ A.F.link, (A.ModelBoundsTaylorNorm Z A.unitIdeal w → A.BoundsMutually I₁ Z w) ∧ (A.ModelBoundsTaylorNorm Z Ψ w → IsPrincipalAtCenterOnBlowup A.F I₁ Ψ w))
    (h2o : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I₂) (Desingularization.LogRegularModels.normalizedBlowup A.space I₁))
    (h2s : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₂, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₁, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R')
    (h2e : ∀ w ∈ A.F.link, A.ModelBoundsTaylorNorm I₁ A.unitIdeal w → A.BoundsMutually I₂ I₁ w)
    {w : A.Point} (hw : w ∈ A.F.link) (hs : A.ModelBoundsTaylorNorm Z Ψ w) :
    A.BoundsMutually I₂ Z w ∧ ∃ R, IsCenterOnNormalizedBlowup A.F I₂ w R ∧ Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space Ψ) R := by
  have c := hPrincipalizationCalculus A w hw
  have hv1 := isNormalVariety_normalizedBlowup hN A h1
  have hv2 := isNormalVariety_normalizedBlowup hN A h2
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
    h2s R hR R₁'' hR₁'' hd hg₁, isPrincipalAt_pullback_of_hasCenter_of_dominates hI hP A hv1 hN h1 hR₁'' hcR hd hpr⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.NormalCrossingsModels
