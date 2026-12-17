import Desingularization.SemistableReduction.SncBlowups.StableNormalizedBlowup
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableTaylorNormBound
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.exists_isStable_liesOver_normalizedBlowup (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k) (hLS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupPrincipalizesGoodLocus k) (hLR : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J I : Desingularization.LogRegularModels.IdealSheaf k A.K)
    (hJ : A.IsStable J) (hI : A.IsStable I) (hsee : ∀ w ∈ A.F.link, A.ModelBoundsTaylorNorm I J w) :
    ∃ I₁ a, A.IsStable I₁ ∧ A.IsStable a ∧ BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space a) (Desingularization.LogRegularModels.normalizedBlowup A.space I₁) ∧
      (∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space a, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₁, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R') ∧
      ∀ w ∈ A.F.link, A.ModelBoundsTaylorNorm I₁ A.unitIdeal w ∧ IsLogRegularAtCenterOnBlowup A.F I₁ w ∧ IsPrincipalAtCenterOnBlowup A.F I₁ J w ∧ A.BoundsMutually a I₁ w ∧ A.BoundsMutually I₁ I w := by
  have h1 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isStable_unitIdeal H A
  obtain ⟨I₁, hI₁, -, hLS1⟩ := hLS A I J hI hJ
  obtain ⟨a, ha, hov, hsnc, -, hLR1⟩ := hLR A I₁ hI₁
  refine ⟨I₁, a, hI₁, ha, hov, hsnc, fun w hw => ?_⟩
  have S := fun I' I'' J' (x : A.IsStable I') (y : A.IsStable I'') (z : A.IsStable J') => hS A w hw I' I'' J' x y z
  have s1 : A.ModelBoundsTaylorNorm I A.unitIdeal w := (S I I J hI hI hJ).2.1 (hsee w hw)
  have e1 : A.BoundsMutually I₁ I w := (hLS1 w hw).1 s1
  have s2 : A.ModelBoundsTaylorNorm I₁ A.unitIdeal w := (S I₁ I A.unitIdeal hI₁ hI h1).1 e1.1 s1
  have gd : IsLogRegularAtCenterOnBlowup A.F I₁ w := (S I₁ I₁ A.unitIdeal hI₁ hI₁ h1).2.2.1 s2
  exact ⟨s2, gd, (hLS1 w hw).2 (hsee w hw), hLR1 w hw s2, e1⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.eq_spanIn_one_of_one_mem_uniformizerIdeal (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {R} (hR : R ∈ A.space) (h1 : (1 : A.K) ∈ A.uniformizerIdeal R) :
    J R = Desingularization.LogRegularModels.spanIn R {1} := by
  obtain ⟨n, hn⟩ := (hJ.2.2 R hR h1).2
  rw [one_pow, spanIn_eq_self_of_isCoherentIdeal A.F.inv hJ.1 hR] at hn
  rw [spanIn_singleton_one]
  apply Set.Subset.antisymm (subset_of_isCoherentIdeal A.F.inv hJ.1 hR)
  intro x hx
  rw [← spanIn_eq_self_of_isCoherentIdeal A.F.inv hJ.1 hR]
  have : (⟨x, hx⟩ : R) • (1 : A.K) ∈ span R (J R) := smul_mem _ _ (subset_span hn)
  simpa [Subalgebra.smul_def, Desingularization.LogRegularModels.spanIn] using this

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isRegularWithNormalCrossings_and_isPrincipalAt_pullback (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hI : CoherentIdealProperties k) (hPt : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k) (hMonomialIdeal : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J I₁ a : Desingularization.LogRegularModels.IdealSheaf k A.K)
    (hJ : A.IsStable J) (hI₁ : A.IsStable I₁) (ha : A.IsStable a) (hov : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space a) (Desingularization.LogRegularModels.normalizedBlowup A.space I₁))
    (hsnc : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space a, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I₁, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R')
    (hw : ∀ w ∈ A.F.link, IsLogRegularAtCenterOnBlowup A.F I₁ w ∧ IsPrincipalAtCenterOnBlowup A.F I₁ J w) :
    ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) R := by
  intro R hR
  have hmod : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space a) := hM.isModel_blowup (hM.self A.F).1 ha.1
  by_cases h1 : (1 : A.K) ∈ A.uniformizerIdeal R
  · obtain ⟨hRX, hπ⟩ := ((hM.var hmod).2.2.2.2.2 R).1 ⟨hR, h1⟩
    refine ⟨(isRegularWithNormalCrossings_congr (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.pullback_self hI A A.F.idl hRX)).2 ((hMonomialIdeal A).2.2.2.2.2 R hRX hπ), ?_⟩
    rw [IsPrincipalAt, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.pullback_self hI A hJ.1.1 hRX]
    exact ⟨1, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.eq_spanIn_one_of_one_mem_uniformizerIdeal A hJ.1 hRX h1⟩
  · obtain ⟨w, hwL, -, c⟩ := ((hM.surj hmod hR).2 h1)
    obtain ⟨R₁, hR₁, dom⟩ := hov R hR
    have c₁ := hasCenter_of_dominates c dom
    have hv : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space I₁) := (hM.var (hM.isModel_blowup (hM.self A.F).1 hI₁.1)).1
    obtain ⟨⟨R₂, ⟨h₂, c₂⟩, g⟩, ⟨R₃, ⟨h₃, c₃⟩, p⟩⟩ := hw w hwL
    obtain rfl := hPt.cen_uniq hv hR₁ h₂ c₁ c₂
    obtain rfl := hPt.cen_uniq hv hR₁ h₃ c₁ c₃
    refine ⟨hsnc R hR R₁ hR₁ dom g, ?_⟩
    obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter H hwL.1
    obtain ⟨g', e⟩ := p
    have e1 : span R₁ (J R₀) = span R₁ {g'} :=
      SetLike.coe_injective (by rw [← C.pullback_eq_span c₁ (C.le_of_isCenterInBlowup ⟨hR₁, c₁⟩), e]; rfl)
    refine ⟨g', ?_⟩
    rw [C.pullback_eq_span c (C.le_of_isCenterInBlowup ⟨hR, c⟩), Desingularization.LogRegularModels.spanIn, ← span_coe_span_of_le dom.1 (J R₀), e1, span_coe_span_of_le dom.1]

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
