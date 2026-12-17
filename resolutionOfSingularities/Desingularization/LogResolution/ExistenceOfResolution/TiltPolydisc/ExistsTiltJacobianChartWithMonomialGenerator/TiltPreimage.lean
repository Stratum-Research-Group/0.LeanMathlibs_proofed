import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.UntiltNormOfMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormMatchingDownward
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormUntiltBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.TiltPreimage
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (f : K) : D.S :=
  if h : f ∈ D.R then Classical.choose (Ideal.Quotient.mk_surjective (D.ι ⟨f, h⟩)) else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mk_untiltPreimage (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {f : K} (h : f ∈ D.R) :
    Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f) = D.ι ⟨f, h⟩ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage
  rw [dif_pos h]
  exact Classical.choose_spec (Ideal.Quotient.mk_surjective (D.ι ⟨f, h⟩))

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (f : Kb) : D.S :=
  if h : f ∈ D.Rb then Classical.choose (Ideal.Quotient.mk_surjective (D.ιb ⟨f, h⟩)) else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mk_tiltPreimage (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {f : Kb} (h : f ∈ D.Rb) :
    Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D f) = D.ιb ⟨f, h⟩ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage
  rw [dif_pos h]
  exact Classical.choose_spec (Ideal.Quotient.mk_surjective (D.ιb ⟨f, h⟩))

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_image {α β : Type*} [DecidableEq β] (T : Finset α) (h : α → β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (⨆ b ∈ T.image h, g b) = ⨆ a ∈ T, g (h a) := by
  apply le_antisymm
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg T _ fun a => hg _) fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T (fun a => g (h a)) ha
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg _ _ hg) fun a ha => ?_
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem _ g (Finset.mem_image_of_mem h ha)

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  [Algebra Λ (WittVector p O)] [Algebra kb O]

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_untiltNorm_eq_iSup_v (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (M0 : Submonoid ℤ) [IsLocalization M0 Λ] (red : Λ →+* kb)
    (hred : Function.Surjective red) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D) (T : Finset K)
    (Tb : Finset Kb) (hMP : D.IsMatchedWithPolyCondition V T Tb) :
    ∀ (j : D.S →+* WittVector p O) (τ₀ : Fin D.n → O) (τ : D.S →+* O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V D.C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (D.C.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C j τ →
      (⨆ f ∈ T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D), (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j f) : ℝ)) = ⨆ f ∈ Tb.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D), (V.v (τ f) : ℝ) := by
  classical
  intro j τ₀ τ hL hD hC
  obtain ⟨hT, hTb, -, -, -, -, hcorr, -⟩ := hMP
  have hΛu : ∀ (X : Type u) [CommRing X] (f g : Λ →+* X), f = g := fun X _ f g =>
    IsLocalization.ringHom_ext M0 (RingHom.ext_int _ _)
  have hΛ : ∀ a : Λ, j (D.algΛ a) = algebraMap Λ (WittVector p O) a := fun a =>
    RingHom.congr_fun (hΛu (WittVector p O) (j.comp D.algΛ) (algebraMap Λ (WittVector p O))) a
  obtain ⟨P, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsUntiltPointOfChartLift_of_untiltFieldIsValued V Λ K kb Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) hAC D j τ₀ hΛ hL hD
  have hkb : ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → τ s = algebraMap kb O a := by
    intro a s hs
    obtain ⟨b, rfl⟩ := hred a
    rw [hRC.2.1 b] at hs
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.apply_eq_apply_of_mk_eq_mk D τ hs, hRC.1 b]
    exact RingHom.congr_fun (hΛu O (τ.comp D.algΛ) ((WittVector.constantCoeff (p := p) (R := O)).comp
      (algebraMap Λ (WittVector p O)))) b
  obtain ⟨τP, hτP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt V Λ K kb Kb D τ hkb hC.1
  have he := hcorr P τP ⟨j, τ, hP, hτP, hC⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm at he
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_image _ _ _ (fun _ => NNReal.coe_nonneg _), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_image _ _ _ (fun _ => NNReal.coe_nonneg _),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr T (fun f => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f)) : ℝ)) (fun f => P.seminorm f)
      (fun f hf => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D P j hP ⟨f, hT f hf⟩ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mk_untiltPreimage D (hT f hf))).symm),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr Tb (fun f => (V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D f)) : ℝ)) (fun f => τP.seminorm f)
      (fun f hf => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τP τ hτP ⟨f, hTb f hf⟩ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mk_tiltPreimage D (hTb f hf))).symm)]
  exact he

open Classical in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_v_tiltPreimage (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (Tb : Finset Kb) (hTbne : Tb.Nonempty)
    (hTb : ∀ f ∈ Tb, f ∈ D.Rb) {S₁ : Type u} [CommRing S₁] (Φ : D.S →+* S₁) (X₀ : S₁) (A₁ : Subalgebra kb Kb)
    (σ₁ : S₁ →+* A₁) (hsurj : Function.Surjective σ₁) (hker : RingHom.ker σ₁ = Ideal.span {(p : S₁)})
    (hι : ∀ (s : D.S) (x : D.Rb), D.ιb x = Ideal.Quotient.mk _ s → ((σ₁ (Φ s) : A₁) : Kb) = (x : Kb))
    (hspan : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A₁ (Tb : Set Kb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A₁ {((σ₁ X₀ : A₁) : Kb)}) (τ' : S₁ →+* O) :
    (⨆ f ∈ Tb.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D), (V.v (τ' (Φ f)) : ℝ)) = V.v (τ' X₀) := by
  classical
  have hτk : ∀ s, σ₁ s = 0 → τ' s = 0 := fun s hs => by
    have : s ∈ Ideal.span {(p : S₁)} := hker ▸ hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 this
    rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero]
  have hτe : ∀ s s', σ₁ s = σ₁ s' → τ' s = τ' s' := fun s s' h => by
    have := hτk (s - s') (by rw [map_sub, h, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  have hval : ∀ f ∈ Tb, ((σ₁ (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D f)) : A₁) : Kb) = f := fun f hf =>
    hι _ ⟨f, hTb f hf⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mk_tiltPreimage D (hTb f hf)).symm
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_image _ _ _ (fun _ => NNReal.coe_nonneg _)]
  apply le_antisymm
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ _ (NNReal.coe_nonneg _) fun f hf => ?_
    have hm : f ∈ Submodule.span A₁ {((σ₁ X₀ : A₁) : Kb)} := by
      have h0 : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A₁ (Tb : Set Kb) := Submodule.subset_span hf
      rw [hspan] at h0
      exact h0
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    obtain ⟨s, rfl⟩ := hsurj a
    have : σ₁ (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D f)) = σ₁ (s * X₀) := Subtype.ext (by
      rw [hval f hf, map_mul, ← ha, Subalgebra.smul_def]; rfl)
    rw [hτe _ _ this, map_mul, map_mul]
    exact_mod_cast mul_le_of_le_one_left (by positivity) (V.le_one _)
  · have hX : ((σ₁ X₀ : A₁) : Kb) ∈ Submodule.span A₁ (Tb : Set Kb) := by
      have h0 : ((σ₁ X₀ : A₁) : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A₁ {((σ₁ X₀ : A₁) : Kb)} :=
        Submodule.mem_span_singleton_self _
      rw [← hspan] at h0
      exact h0
    obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.1 hX
    choose sg hsg using fun f => hsurj (g f)
    have h2 : σ₁ X₀ = σ₁ (∑ f ∈ Tb, sg f * Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D f)) := Subtype.ext (by
      rw [← hg, map_sum]
      push_cast
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [map_mul, Subalgebra.smul_def]; push_cast; rw [hsg, hval f hf]; exact smul_eq_mul _ _)
    obtain ⟨fm, hfm, hmax⟩ := Tb.exists_max_image (fun f => V.v (τ' (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D f)))) hTbne
    rw [hτe _ _ h2, map_sum]
    have : V.v (∑ f ∈ Tb, τ' (sg f * Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D f))) ≤ V.v (τ' (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D fm))) := by
      refine V.v.map_sum_le fun f hf => ?_
      rw [map_mul, map_mul]
      exact (mul_le_of_le_one_left (by positivity) (V.le_one _)).trans (hmax f hf)
    exact (NNReal.coe_le_coe.2 this).trans
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem Tb (fun f => (V.v (τ' (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D f))) : ℝ)) hfm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_untiltNorm_eq_tilt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (M0 : Submonoid ℤ) [IsLocalization M0 Λ] (red : Λ →+* kb)
    (hred : Function.Surjective red) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D) (T : Finset K)
    (Tb : Finset Kb) (hMP : D.IsMatchedWithPolyCondition V T Tb) {S₁ : Type u} [CommRing S₁] (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S₁)
    (L₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C₁) (δ : Fin D.n → ℕ) (A₁ : Subalgebra kb Kb) (σ₁ : S₁ →+* A₁)
    (hsurj : Function.Surjective σ₁) (hker : RingHom.ker σ₁ = Ideal.span {(p : S₁)})
    (hι : ∀ (s : D.S) (x : D.Rb), D.ιb x = Ideal.Quotient.mk _ s → ((σ₁ (L₁.Φ s) : A₁) : Kb) = (x : Kb))
    (hspan : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A₁ (Tb : Set Kb) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A₁ {((σ₁ (∏ l, C₁.coord l ^ δ l) : A₁) : Kb)}) :
    ∀ (j' : S₁ →+* WittVector p O) (τ₀' : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C₁ j' τ₀' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C₁.equation p)) →
      (⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' (L₁.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D f))) : ℝ)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C₁.equation p)) (j' (∏ l, C₁.coord l ^ δ l)) := by
  classical
  intro j' τ₀' hl hd
  have hTbne : Tb.Nonempty := by
    obtain ⟨f, hf, -⟩ := hMP.2.2.2.1
    exact ⟨f, hf⟩
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltNormMatchingDownward V D.n D.S S₁ hAC D.C C₁ L₁ (T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.untiltPreimage D)) (Tb.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.tiltPreimage D)) δ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_untiltNorm_eq_iSup_v V hAC M0 red hred D hRC T Tb hMP)
    (fun τ' _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_v_tiltPreimage V D Tb hTbne hMP.2.1 L₁.Φ _ A₁ σ₁ hsurj hker hι hspan τ') j' τ₀' hl hd
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.iSup_image _ _ _ (fun _ => NNReal.coe_nonneg _)] at h
  exact h

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.TiltPreimage
