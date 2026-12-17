import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MonomialUnitMultiple
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RigidityOverIntLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.SupremumEqMonomial
section
section
open IsLocalRing NNReal Classical
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_image_eq {α β : Type*} [DecidableEq β] (T : Finset α) (e : α → β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (⨆ f ∈ T.image e, g f) = ⨆ f ∈ T, g (e f) := by
  apply le_antisymm
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg T _ (fun a => hg _)) (fun f hf => ?_)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hf
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T (fun x => g (e x)) hx
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg _ g hg)
      (fun f hf => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem _ g (Finset.mem_image_of_mem e hf))

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (f : K) : D.S :=
  if h : f ∈ D.R then (Ideal.Quotient.mk_surjective (D.ι ⟨f, h⟩)).choose else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing_spec (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {f : K} (hf : f ∈ D.R) :
    Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D f) = D.ι ⟨f, hf⟩ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing
  rw [dif_pos hf]
  exact (Ideal.Quotient.mk_surjective (D.ι ⟨f, hf⟩)).choose_spec

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (f : Kb) : D.S :=
  if h : f ∈ D.Rb then (Ideal.Quotient.mk_surjective (D.ιb ⟨f, h⟩)).choose else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing_spec (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {f : Kb} (hf : f ∈ D.Rb) :
    Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f) = D.ιb ⟨f, hf⟩ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing
  rw [dif_pos hf]
  exact (Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)).choose_spec

variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.untilt_sup_eq_tilt_sup (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (M : Submonoid ℤ) [IsLocalization M Λ] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (red : Λ →+* kb)
    (hred : Function.Surjective red) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D)
    (T : Finset K) (Tb : Finset Kb) (hMP : D.IsMatchedWithPolyCondition V T Tb) :
    ∀ (j : D.S →+* WittVector p O) (τ₀ : Fin D.n → O) (τ : D.S →+* O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V D.C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (D.C.equation p)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C j τ →
      (⨆ f ∈ T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D), (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j f) : ℝ)) = ⨆ f ∈ Tb.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D), (V.v (τ f) : ℝ) := by
  intro j τ₀ τ hL hD hC
  classical
  obtain ⟨hT, hTb, -, -, -, -, hH1, -⟩ := hMP
  have hΛ : ∀ a, j (D.algΛ a) = algebraMap Λ (WittVector p O) a := fun a =>
    RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique.ringHom_eq_of_isLocalization_int M (j.comp D.algΛ)
      (algebraMap Λ (WittVector p O))) a
  obtain ⟨P, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsUntiltPointOfChartLift_of_untiltFieldIsValued V Λ K kb Kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) hAC D j τ₀ hΛ hL hD
  have hkb : ∀ (a : kb) (s : D.S), Ideal.Quotient.mk _ s = D.algkb a → τ s = algebraMap kb O a := by
    intro a s hs
    obtain ⟨b, rfl⟩ := hred a
    rw [hRC.2.1 b, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hs
    obtain ⟨c, hc⟩ := hs
    have hτp : τ (p : D.S) = 0 := by
      rw [map_natCast]
      exact CharP.cast_eq_zero O p
    have e1 : τ s = τ (D.algΛ b) := by
      have := congrArg τ hc
      rw [map_mul, hτp, mul_zero, map_sub] at this
      exact sub_eq_zero.mp this.symm
    rw [e1, hRC.1 b]
    exact RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LiftsModDistinguishedUnique.ringHom_eq_of_isLocalization_int M (τ.comp D.algΛ)
      (WittVector.constantCoeff.comp (algebraMap Λ (WittVector p O)))) b
  obtain ⟨τP, hτP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt V Λ K kb Kb D τ hkb hC.1
  have hH := hH1 P τP ⟨j, τ, hP, hτP, hC⟩
  calc (⨆ f ∈ T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D), (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j f) : ℝ))
      = ⨆ f ∈ T, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D f)) : ℝ) :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_image_eq T (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D) (fun f => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (D.C.equation p)) (j f) : ℝ)) (fun _ => NNReal.coe_nonneg _)
    _ = ⨆ f ∈ T, P.seminorm f := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr T _ _ (fun f hf =>
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D P j hP ⟨f, hT f hf⟩ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing_spec D (hT f hf))).symm)
    _ = ⨆ f ∈ Tb, τP.seminorm f := hH
    _ = ⨆ f ∈ Tb, (V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f)) : ℝ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr Tb _ _ (fun f hf =>
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τP τ hτP ⟨f, hTb f hf⟩ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing_spec D (hTb f hf)))
    _ = ⨆ f ∈ Tb.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D), (V.v (τ f) : ℝ) :=
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_image_eq Tb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D) (fun f => (V.v (τ f) : ℝ)) (fun _ => NNReal.coe_nonneg _)).symm

end

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.untilt_norm_sum_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ι : Type*} (s : Finset ι)
    (F : ι → WittVector p O) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a ∈ s, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (F a) : ℝ) ≤ c) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (∑ a ∈ s, F a) : ℝ) ≤ c := by
  obtain ⟨-, -, hadd, -, hzero, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, (hzero 0).mpr (Ideal.zero_mem _)]
    exact hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (NNReal.coe_le_coe.mpr (hadd _ _)) ?_
    rw [NNReal.coe_max]
    exact max_le (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.untilt_sup_eq_monomial (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (R : Subalgebra Λ K) {S' : Type u}
    [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'))
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S') (δ : Fin D.n → ℕ) (f₀ : K)
    (hpk : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentation D T R C' L Lb A' σ' z δ f₀) (hT : ∀ f ∈ T, f ∈ D.R) :
    ∀ (j' : S' →+* WittVector p O) (τ₀' : Fin D.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ₀' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) →
      (⨆ f ∈ T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D), (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ f)) : ℝ)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l)) := by
  intro j' τ₀' _ hD
  obtain ⟨-, -, -, -, hsurj, hker, hι, -, -, -, -, -, -, -, -, hspan1, hspan2, -⟩ := hpk
  obtain ⟨-, hmul, -, -, -, hle1, hcongr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have hk : ∀ a b : S', σ' a = σ' b → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' b) := by
    intro a b hab
    have : a - b ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, hab, sub_self]
    rw [hker, Ideal.mem_span_singleton'] at this
    obtain ⟨c, hc⟩ := this
    apply hcongr
    rw [← map_sub, ← hc, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hσ : ∀ f ∈ T, ((σ' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D f)) : A') : K) = f := fun f hf =>
    hι _ ⟨f, hT f hf⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing_spec D (hT f hf)).symm
  have hle : ∀ f ∈ T, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D f))) ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l)) := by
    intro f hf
    have h1 : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' (T : Set K) := Submodule.subset_span hf
    rw [hspan1, hspan2] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    obtain ⟨c', rfl⟩ := hsurj c
    have : σ' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D f)) = σ' (c' * ∏ l, C'.coord l ^ δ l) := by
      apply Subtype.ext
      rw [hσ f hf, map_mul, Subalgebra.coe_mul, ← hc, Subalgebra.smul_def, smul_eq_mul]
    rw [hk _ _ this, map_mul, hmul]
    exact le_trans (mul_le_mul_of_nonneg_right (hle1 _) bot_le) (le_of_eq (one_mul _))
  have hge : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ δ l)) : ℝ) ≤
      ⨆ f ∈ T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D), (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ f)) : ℝ) := by
    have h1 : ((σ' (∏ l, C'.coord l ^ δ l) : A') : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A' (T : Set K) := by
      rw [hspan1, hspan2]
      exact Submodule.subset_span rfl
    obtain ⟨c, -, hcs⟩ := Submodule.mem_span_finset.mp h1
    have hs : σ' (∑ a ∈ T, (hsurj (c a)).choose * L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D a)) = σ' (∏ l, C'.coord l ^ δ l) := by
      apply Subtype.ext
      rw [← hcs, map_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_mul, Subalgebra.coe_mul, (hsurj (c a)).choose_spec, hσ a ha, Subalgebra.smul_def, smul_eq_mul]
    rw [← hk _ _ hs, map_sum]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.untilt_norm_sum_le V hD T _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg _ _ (fun _ => NNReal.coe_nonneg _)) fun a ha => ?_
    rw [map_mul, hmul, NNReal.coe_mul]
    refine le_trans (mul_le_of_le_one_left (NNReal.coe_nonneg _) (by exact_mod_cast hle1 _)) ?_
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem (T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D)) (fun f => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ f)) : ℝ))
      (Finset.mem_image_of_mem _ ha)
  refine le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg _ _ (NNReal.coe_nonneg _) (fun x hx => ?_)) hge
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
  exact_mod_cast hle f hf

variable [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tilt_sup_eq_monomial (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (M : Submonoid ℤ) [IsLocalization M Λ] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (red : Λ →+* kb)
    (hred : Function.Surjective red) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D)
    (T : Finset K) (Tb : Finset Kb) (hMP : D.IsMatchedWithPolyCondition V T Tb) (R : Subalgebra Λ K) {S' : Type u}
    [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'))
    (A' : Subalgebra Λ K) (σ' : S' →+* A') (z : Ideal S') (δ : Fin D.n → ℕ) (f₀ : K)
    (hpk : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsUntiltChartPresentation D T R C' L Lb A' σ' z δ f₀) :
    ∀ τ' : S' →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' →
      (⨆ f ∈ Tb, (V.v (τ' (L.Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D f))) : ℝ)) = V.v (τ' (∏ l, C'.coord l ^ δ l)) := by
  intro τ' ht
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltNormMatchingUpward V D.n D.S S' hAC D.C C' L (T.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.liftToChartRing D)) (Tb.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D)) δ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.untilt_sup_eq_tilt_sup V M hAC red hred D hRC T Tb hMP) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.untilt_sup_eq_monomial V D T R C' L Lb A' σ' z δ f₀ hpk hMP.1) τ' ht
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.iSup_image_eq Tb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.tiltLiftToChartRing D) (fun f => (V.v (τ' (L.Φ f)) : ℝ)) (fun _ => NNReal.coe_nonneg _)).symm.trans h

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.SupremumEqMonomial
