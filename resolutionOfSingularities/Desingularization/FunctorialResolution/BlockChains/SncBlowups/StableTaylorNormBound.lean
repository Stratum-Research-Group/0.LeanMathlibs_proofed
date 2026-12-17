import Desingularization.SemistableReduction.SncBlowups.StableTaylorNormBound
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isStable_unitIdeal (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : A.IsStable A.unitIdeal := by
  have so := H.so A.K A.j A.F A.c
  have := (so.2 _ _ so.1 so.1).2.2 0
  rwa [powIdeal_zero] at this

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.pullback_self (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {R} (hR : R ∈ A.space) :
    Desingularization.LogRegularModels.pullback A.space J R = J R := hI.pull_self A.F.var hJ hR

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) : Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π := by
  intro R hR
  rw [← _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.pullback_self hI A A.F.idl hR]; exact hJ.2.2 R hR

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isCoherentIdeal_unitIdeal (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : Desingularization.LogRegularModels.IsCoherentIdeal A.space A.unitIdeal := isAdmissibleIdeal_top.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.idealNorm_unitIdeal_le_one (hPt : SeminormPointProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {w : A.Point} (hw : ∃ R ∈ A.space, w.HasCenter R) : Desingularization.LogRegularModels.idealNorm A.space A.unitIdeal w ≤ 1 :=
  (hPt.norm_ops A.F.var (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isCoherentIdeal_unitIdeal A) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isCoherentIdeal_unitIdeal A) hw).2.2.2.2.2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.one_not_mem_of_idealNorm_lt_one (hPt : SeminormPointProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) {w : A.Point} {R} (hR : R ∈ A.space)
    (c : w.HasCenter R) (h : Desingularization.LogRegularModels.idealNorm A.space J w < 1) : (1 : A.K) ∉ J R := fun h1 =>
  (ne_of_lt h) ((hPt.norm_ops A.F.var hJ hJ ⟨R, hR, c⟩).2.2.2.2.2.2 R hR c |>.2 h1)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.exists_isStable_modelBoundsTaylorNorm (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k) (hPt : SeminormPointProperties k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J σ : Desingularization.LogRegularModels.IdealSheaf k A.K) (hE : A.ExistsIdealSeeingOnRegion)
    (hJ : A.IsStable J) (hσ : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStablePrincipal A σ) (hg : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → Desingularization.LogRegularModels.IsLogRegular A.F.π R ∧ IsPrincipalAt J R) :
    ∃ I, A.IsStable I ∧ (∀ w ∈ A.F.link, A.ModelBoundsTaylorNorm I J w) ∧
      ∀ w ∈ A.F.link, Desingularization.LogRegularModels.idealNorm A.space σ w ≤ Real.exp (-1) * Desingularization.LogRegularModels.idealNorm A.space A.unitIdeal w → HasNeighborhoodOnLink A.F (A.BoundsMutually I A.unitIdeal) w := by
  have h1 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isStable_unitIdeal H A
  obtain ⟨I, hIst, hsee, heq⟩ := hE J σ A.unitIdeal A.unitIdeal (Real.exp (-1)) (1 / 2) hJ hσ.1 h1 h1 exp_neg_one_pos_and_lt_half.1
    exp_neg_one_pos_and_lt_half.2 (by
      intro w hw hle
      refine ⟨{w' | idealNorm A.space σ w' < 1},
        @Continuous.isOpen_preimage _ _ A.F.normTopology _ _ (continuous_idealNorm A.F hσ.1.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hI A hσ.1.1)) _ isOpen_Iio, ?_, ?_⟩
      · show Desingularization.LogRegularModels.idealNorm A.space σ w < 1
        have := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.idealNorm_unitIdeal_le_one hPt A hw.1.2.2
        linarith
      · rintro w' ⟨hlt, hw'⟩
        obtain ⟨R, hR, c⟩ := hw'.1.2.2
        obtain ⟨gR, pJ⟩ := hg R hR (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.one_not_mem_of_idealNorm_lt_one hPt A hσ.1.1.1 hR c hlt)
        have S := fun I' J' (a : A.IsStable I') (b : A.IsStable J') => hS A w' hw' A.unitIdeal I' J' h1 a b
        have hn : Desingularization.LogRegularModels.normalizedBlowup A.space A.unitIdeal = A.space := (S A.unitIdeal A.unitIdeal h1 h1).2.2.2.2.2.2.2
        have cn : IsCenterOnNormalizedBlowup A.F A.unitIdeal w' R := ⟨hn ▸ hR, c⟩
        have gd : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R := (isLogRegular_congr (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.pullback_self hI A A.F.idl hR)).2 gR
        have see : ∀ J', A.IsStable J' → IsPrincipalAt J' R → A.ModelBoundsTaylorNorm A.unitIdeal J' w' := fun J' hJ' p =>
          (S A.unitIdeal J' h1 hJ').2.2.2.1 R cn gd (by rw [IsPrincipalAt, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.pullback_self hI A hJ'.1.1 hR]; exact p)
        refine ⟨see J hJ pJ, see σ hσ.1 (hσ.2 R hR), see A.unitIdeal h1 ⟨1, (spanIn_singleton_one R).symm⟩⟩)
  exact ⟨I, hIst, hsee, fun w hw h => heq w hw h⟩

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
