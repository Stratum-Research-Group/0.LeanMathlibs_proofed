import Desingularization.SemistableReduction.ResidueCharP.Dilatations.GoodIdeal
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
import Desingularization.SemistableReduction.SncBlowups.StableSncModel
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel Submodule

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

private theorem modelBoundsTaylorNorm_of_isMonomialIdeal (H : Hypotheses k) (hS : PrincipalizationCalculus k) (hI : CoherentIdealProperties k) (A : LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.IsStable J) {w : A.Point}
    (hw : w ∈ A.F.link) {R : Subalgebra k A.K} (hR : R ∈ A.space) (c : w.HasCenter R) (g : Desingularization.LogRegularModels.IsLogRegular A.F.π R)
    (m : Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R) : A.ModelBoundsTaylorNorm A.unitIdeal J w := by
  have h1 := isStable_unitIdeal H A
  have hn : Desingularization.LogRegularModels.normalizedBlowup A.space A.unitIdeal = A.space := (hS A w hw A.unitIdeal A.unitIdeal A.unitIdeal h1 h1 h1).2.2.2.2.2.2.2
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
  obtain rfl := C.uniq R hR c
  have e := pullback_self hI A A.F.idl hR
  refine C.modelBoundsTaylorNorm_of_isMonomialSubmodule H h1.1 hJ.1 ⟨hn ▸ hR, c⟩ ((isLogRegular_congr e).2 g) ⟨J R ∩ Desingularization.LogRegularModels.monomials A.F.π R, ?_, ?_⟩
  · intro x hx
    have := hx.2
    unfold Desingularization.LogRegularModels.monomials at this ⊢
    rw [e]; exact this
  · have m' : J R = Desingularization.LogRegularModels.spanIn R (J R ∩ Desingularization.LogRegularModels.monomials A.F.π R) := m
    conv_lhs => rw [m']
    exact span_eq _

private theorem exists_isStable_modelBoundsTaylorNorm_of_monomial (H : Hypotheses k) (hS : PrincipalizationCalculus k) (hPt : SeminormPointProperties k) (hI : CoherentIdealProperties k) (A : LocalizedFrame k) (J σ : Desingularization.LogRegularModels.IdealSheaf k A.K) (hE : A.ExistsIdealSeeingOnRegion)
    (hJ : A.IsStable J) (hσ : IsStablePrincipal A σ) (hg : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → Desingularization.LogRegularModels.IsLogRegular A.F.π R ∧ Desingularization.LogRegularModels.IsMonomialIdeal A.F.π J R) :
    ∃ I, A.IsStable I ∧ (∀ w ∈ A.F.link, A.ModelBoundsTaylorNorm I J w) ∧
      ∀ w ∈ A.F.link, Desingularization.LogRegularModels.idealNorm A.space σ w ≤ Real.exp (-1) * Desingularization.LogRegularModels.idealNorm A.space A.unitIdeal w → HasNeighborhoodOnLink A.F (A.BoundsMutually I A.unitIdeal) w := by
  have h1 := isStable_unitIdeal H A
  obtain ⟨I, hIst, hsee, heq⟩ := hE J σ A.unitIdeal A.unitIdeal (Real.exp (-1)) (1 / 2) hJ hσ.1 h1 h1 exp_neg_one_pos_and_lt_half.1
    exp_neg_one_pos_and_lt_half.2 (by
      intro w hw hle
      refine ⟨{w' | idealNorm A.space σ w' < 1},
        @Continuous.isOpen_preimage _ _ A.F.normTopology _ _ (continuous_idealNorm A.F hσ.1.1.1 (isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hI A hσ.1.1)) _ isOpen_Iio, ?_, ?_⟩
      · show Desingularization.LogRegularModels.idealNorm A.space σ w < 1
        have := idealNorm_unitIdeal_le_one hPt A hw.1.2.2
        linarith
      · rintro w' ⟨hlt, hw'⟩
        obtain ⟨R, hR, c⟩ := hw'.1.2.2
        obtain ⟨gR, mJ⟩ := hg R hR (one_not_mem_of_idealNorm_lt_one hPt A hσ.1.1.1 hR c hlt)
        have S := fun I' J' (a : A.IsStable I') (b : A.IsStable J') => hS A w' hw' A.unitIdeal I' J' h1 a b
        have hn : Desingularization.LogRegularModels.normalizedBlowup A.space A.unitIdeal = A.space := (S A.unitIdeal A.unitIdeal h1 h1).2.2.2.2.2.2.2
        have cn : IsCenterOnNormalizedBlowup A.F A.unitIdeal w' R := ⟨hn ▸ hR, c⟩
        have gd : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R := (isLogRegular_congr (pullback_self hI A A.F.idl hR)).2 gR
        have see : ∀ J', A.IsStable J' → IsPrincipalAt J' R → A.ModelBoundsTaylorNorm A.unitIdeal J' w' := fun J' hJ' p =>
          (S A.unitIdeal J' h1 hJ').2.2.2.1 R cn gd (by rw [IsPrincipalAt, pullback_self hI A hJ'.1.1 hR]; exact p)
        refine ⟨modelBoundsTaylorNorm_of_isMonomialIdeal H hS hI A hJ hw' hR c gR mJ, see σ hσ.1 (hσ.2 R hR), see A.unitIdeal h1 ⟨1, (spanIn_singleton_one R).symm⟩⟩)
  exact ⟨I, hIst, hsee, fun w hw h => heq w hw h⟩

theorem existsStableIdealSncMonomial_of_hypotheses (H : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hS : PrincipalizationCalculus k) (hLS : ExistsBlowupPrincipalizesGoodLocus k) (hLR : ExistsLogResolutionGoodLocus k) (hMonomialIdealProperties : MonomialIdealProperties k)
    (hIntegralClosureEqOfNormEq : BallPresentations.IntegralClosureEqOfNormEq k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hPt : BirationalAlgebra.SeminormPointProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) : ExistsStableIdealSncMonomial k := by
  intro B J σ hE hJ hσ hg
  obtain ⟨I, hIst, hsee, heq⟩ := exists_isStable_modelBoundsTaylorNorm_of_monomial H hS hPt hI B J σ hE hJ hσ hg
  obtain ⟨I₁, a, hI₁, ha, hov, hsnc, hw⟩ := exists_isStable_liesOver_normalizedBlowup H hS hLS hLR B J I hJ hIst hsee
  exact ⟨a, ha, isRegularWithNormalCrossings_and_isPrincipalAt_pullback H hI hPt hM hMonomialIdealProperties B J I₁ a hJ hI₁ ha hov hsnc
      (fun w h => ⟨(hw w h).2.1, (hw w h).2.2.1⟩),
    isMonomialIdeal_integralClosure_of_subset H hS hPt hI hMonomialIdealProperties hIntegralClosureEqOfNormEq B σ σ I I₁ a hσ (fun R hR h => ⟨(hg R hR h).1, hσ.2 R hR⟩) hIst hI₁ ha heq
      (fun w h => ⟨(hw w h).2.2.2.1, (hw w h).2.2.2.2⟩)⟩

theorem existsStableIdealSncMonomial (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : ExistsStableIdealSncMonomial kk :=
  existsStableIdealSncMonomial_of_hypotheses (ChartAxioms.resolutionHypotheses_of_logRegularChartProperties kk) (ChartAxioms.principalizationCalculus kk) (ChartAxioms.existsBlowupPrincipalizesGoodLocus kk) (ChartAxioms.existsLogResolutionGoodLocus kk)
    (ChartAxioms.monomialIdealProperties kk) (ChartAxioms.integralClosureEqOfNormEq kk) (ChartAxioms.idealSheafAxioms kk) (ChartAxioms.valuationPointAxioms kk) (ChartAxioms.normalizedBlowupModelProperties kk)

theorem stableBoundaryPowMulIntegralClosure_of_isStable (hO : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hB : StrictlyStableProperties k) : StableBoundaryPowMulIntegralClosure k := by
  intro T a s d ha
  have so := hO T.K T.j T.F T.c
  have hi : T.IsStable (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) := ((hB T).2.1 a ha).1
  exact (so.2 _ _ ((so.2 _ _ so.1 so.1).2.2 s) ((so.2 _ _ hi hi).2.2 d)).2.1

theorem stableBoundaryPowMulIntegralClosure (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : StableBoundaryPowMulIntegralClosure kk :=
  stableBoundaryPowMulIntegralClosure_of_isStable (ChartAxioms.isStableUnderIdealOps kk) (ChartAxioms.strictlyStableProperties kk)

end Desingularization.SemistableReduction.LevelIdeals
