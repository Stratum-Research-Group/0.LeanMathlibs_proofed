import Foliation.CodimOne.CurvesInputs.EtaDecreaseExport
import Foliation.CodimOne.Local.DerivationLinearPartNilpotent
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts
import Foliation.Curves.Local.ThickTowers.AdaptedChart
import Foliation.Curves.Local.Derivations.ChartEvaluationLemma
import Foliation.Curves.Local.BoundedCase.NormalisationAndCases

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase CodimOne.Local

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem derivationToFun_apply_coe_intermediateField {L : IntermediateField k Ω} (θ : Derivation k L L) (h : L) : derivationToFun θ (h : Ω) = (θ h : Ω) := by
  classical
  simp only [derivationToFun, dif_pos h.2]

theorem norm_le_exp_neg_mul_of_le_derivationOrderOn {L : IntermediateField k Ω} {f : L → Ω} (h0 : f 0 = 0) {c : ℝ} (h : (c : EReal) ≤ derivationOrderOn L f) :
    ∀ a : L, ‖f a‖ ≤ Real.exp (-c) * ‖(a : Ω)‖ := by
  classical
  let θ : Ω → Ω := fun z => if hz : z ∈ L then f ⟨z, hz⟩ else 0
  have e : f = fun a : L => θ a := funext fun a => by simp only [θ, dif_pos a.2]
  rw [e] at h
  intro a
  have := (coe_le_derivationOrderOn_iff_derivationOrderGeOn (L := L) (θ := θ) (by simp only [θ, dif_pos L.zero_mem]; exact h0)).1 h a a.2
  simpa only [θ, dif_pos a.2] using this

theorem le_derivationOrderOn_of_norm_le_exp_neg_mul {L : IntermediateField k Ω} {f : L → Ω} (h0 : f 0 = 0) {c : ℝ}
    (h : ∀ a : L, ‖f a‖ ≤ Real.exp (-c) * ‖(a : Ω)‖) : (c : EReal) ≤ derivationOrderOn L f := by
  classical
  let θ : Ω → Ω := fun z => if hz : z ∈ L then f ⟨z, hz⟩ else 0
  have e : f = fun a : L => θ a := funext fun a => by simp only [θ, dif_pos a.2]
  rw [e]
  refine (coe_le_derivationOrderOn_iff_derivationOrderGeOn (L := L) (θ := θ) (by simp only [θ, dif_pos L.zero_mem]; exact h0)).2 fun a ha => ?_
  simpa only [θ, dif_pos (show a ∈ L from ha)] using h ⟨a, ha⟩

theorem sum_smul_basisDerivation_apply_coord (h10 : ChartDerivationLatticeBasis K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart)
    (g : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (s : T.stageField F T.numBlocks)
    (hs : (s : Ω) = c.coord e) :
    (((∑ e', g e' • c.basisDerivation e') s : T.stageField F T.numBlocks) : Ω) = g e * if e.isLeft then c.coord e else 1 := by
  classical
  rw [TowerChart.finsetSum_derivation_apply]
  push_cast
  rw [Finset.sum_eq_single e]
  · change ((g e * c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) = _
    rw [IntermediateField.coe_mul, CodimOne.Local.basisDerivation_isBasisDerivation h10 hT hc e e s hs, if_pos rfl]
  · intro e' _ hne
    change ((g e' * c.basisDerivation e' s : T.stageField F T.numBlocks) : Ω) = _
    rw [IntermediateField.coe_mul, CodimOne.Local.basisDerivation_isBasisDerivation h10 hT hc e' e s hs, if_neg hne,
      mul_zero]
  · exact fun h => absurd (Finset.mem_univ e) h

set_option maxHeartbeats 1000000 in

theorem not_mapsTo_maximalIdeal_of_small_base_coeffs (hStd : IsStandardFramedSetup K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) (hTh : T.IsThick F) {c : TowerChart F T} (hc : c.IsTowerChart)
    {η : ℝ} (hη : c.totalGap < (η : EReal)) (g : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks)
    (hlow : ∀ e, (∀ p, e ≠ .inr (.inr p)) → ‖(g e : Ω)‖ ≤ Real.exp (-η)) (hg : ∀ e, (g e : Ω) ∈ c.stageRing T.numBlocks)
    (hgm : ∀ e, ‖(g e : Ω)‖ < 1) (hV : ∀ h : T.stageField F T.numBlocks, ‖(((∑ e, g e • c.basisDerivation e) h : T.stageField F T.numBlocks) : Ω)‖ ≤ ‖(h : Ω)‖) :
    ¬ c.IsGoodDerivation (∑ e, g e • c.basisDerivation e) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hL1, -, -, -, -, -, -, hL7, -, -, -, -, -, h10, -, -, -, hL14,
    -, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std K F hStd
  obtain ⟨hOL, -, -, -, -, -, -, hspan, -⟩ := (hL7 T hT c hc).2 T.numBlocks le_rfl
  have hRL : ∀ s ∈ c.stageRing T.numBlocks, s ∈ T.stageField F T.numBlocks := fun s hs => (hOL hs).1
  have hb := (h10 T hT c hc).2.1
  let up : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Prop := fun e => ∃ p, e = .inr (.inr p)
  let g1 : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks := fun e => if up e then g e else 0
  let g0 : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks := fun e => if up e then 0 else g e
  have hg1 : ∀ e, (g1 e : Ω) ∈ c.stageRing T.numBlocks ∧ ‖(g1 e : Ω)‖ < 1 := fun e => by
    simp only [g1]; split_ifs
    · exact ⟨hg e, hgm e⟩
    · exact ⟨zero_mem _, by simp⟩
  have hg0 : ∀ e, (g0 e : Ω) ∈ c.stageRing T.numBlocks ∧ ‖(g0 e : Ω)‖ < 1 := fun e => by
    simp only [g0]; split_ifs
    · exact ⟨zero_mem _, by simp⟩
    · exact ⟨hg e, hgm e⟩
  have hsplit : ∑ e, g e • c.basisDerivation e = ∑ e, g1 e • c.basisDerivation e + ∑ e, g0 e • c.basisDerivation e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [g1, g0]; split_ifs <;> simp
  have hsmall : ∀ gg : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks, (∀ e, ‖(gg e : Ω)‖ < 1) →
      ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ‖(((∑ e, gg e • c.basisDerivation e) s : T.stageField F T.numBlocks) : Ω)‖ < 1 := by
    intro gg hgg s hs
    rw [TowerChart.finsetSum_derivation_apply]
    push_cast
    refine Finset.sum_induction _ (fun z : Ω => ‖z‖ < 1) (fun a b ha hb' => lt_of_le_of_lt
      (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb')) (by simp) fun e _ => ?_
    change ‖((gg e * c.basisDerivation e s : T.stageField F T.numBlocks) : Ω)‖ < 1
    rw [IntermediateField.coe_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hgg e) (hOL ((hb e).1 s hs)).2
  have hV1 := (h10 T hT c hc).2.2.2.1 g1 fun e => (hg1 e).1
  have hV0 := (h10 T hT c hc).2.2.2.1 g0 fun e => (hg0 e).1
  have hVV := (h10 T hT c hc).2.2.2.1 g hg
  have H : c.PowerSeriesEmbeddingDerivationHypotheses := ⟨⟨hStd, hL1, hL7, hT, hc⟩, h10⟩
  have hbd : ∀ e (h : T.stageField F T.numBlocks), ‖((c.basisDerivation e h : T.stageField F T.numBlocks) : Ω)‖ ≤ Real.exp η * ‖(h : Ω)‖ := fun e h => by
    have := norm_le_exp_neg_mul_of_le_derivationOrderOn (f := fun h => ((c.basisDerivation e h : T.stageField F T.numBlocks) : Ω)) (by simp) (c := -η)
      (le_trans (by rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 hη.le) (hL14.2.1 T hT hTh c hc e)) h
    rwa [neg_neg] at this
  have hW : ∀ h : T.stageField F T.numBlocks, ‖(((∑ e, g0 e • c.basisDerivation e) h : T.stageField F T.numBlocks) : Ω)‖ ≤ ‖(h : Ω)‖ := by
    intro h
    rw [TowerChart.finsetSum_derivation_apply]
    push_cast
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun e _ => ?_
    change ‖((g0 e * c.basisDerivation e h : T.stageField F T.numBlocks) : Ω)‖ ≤ _
    rw [IntermediateField.coe_mul, norm_mul]
    simp only [g0]
    split_ifs with hu
    · simp
    · calc _ ≤ Real.exp (-η) * (Real.exp η * ‖(h : Ω)‖) :=
            mul_le_mul (hlow e fun p hp => hu ⟨p, hp⟩) (hbd e h) (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  obtain ⟨N, hN⟩ := derivationLinearPart_nilpotent k Ω K F hStd T hT hTh c hc _ hV1
    (fun a ha => by
      rw [TowerChart.finsetSum_derivation_apply]
      refine Finset.sum_eq_zero fun e _ => ?_
      simp only [g1]
      split_ifs with hu
      · obtain ⟨p, rfl⟩ := hu
        obtain ⟨_, h0⟩ := TowerChart.L_le_derivationKernelField_basisDerivation_of_le H p (Nat.zero_le _) (Nat.zero_le _) ha
        rw [Derivation.smul_apply, show c.basisDerivation (.inr (.inr p)) a = 0 from h0, smul_zero]
      · simp)
    (by
      refine le_derivationOrderOn_of_norm_le_exp_neg_mul (c := 0) (by simp) fun h => ?_
      have e : (∑ e, g1 e • c.basisDerivation e) h = (∑ e, g e • c.basisDerivation e) h + -((∑ e, g0 e • c.basisDerivation e) h) := by
        rw [hsplit, Derivation.add_apply]; abel
      rw [e, neg_zero, Real.exp_zero, one_mul]
      rw [IntermediateField.coe_add, IntermediateField.coe_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hV h) (by rw [norm_neg]; exact hW h)))
    (hsmall g1 fun e => (hg1 e).2)
  rintro (⟨s, hs, hns⟩ | hgood)
  · exact hns (hsmall g hgm s hs)
  obtain ⟨s, hs, hns⟩ := hgood N
  apply hns
  have hm : ∀ s : c.stageRing T.numBlocks, s ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) ↔ ‖(s : Ω)‖ < 1 := fun s =>
    ⟨fun hs => (hspan s).2 ((Ideal.span_le.2 fun a ha => (hspan a).1 ha) hs), fun hs => Ideal.subset_span hs⟩
  set DV := derivationRestrict (c.stageRing T.numBlocks) (T.stageField F T.numBlocks) hRL _ hVV.1
  set D1 := derivationRestrict (c.stageRing T.numBlocks) (T.stageField F T.numBlocks) hRL _ hV1.1
  let De := fun e => derivationRestrict (c.stageRing T.numBlocks) (T.stageField F T.numBlocks) hRL _ (hb e).1
  have hDVm : ∀ x, DV x ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) := fun x => (hm _).2 (hsmall g hgm _ x.2)
  have hD1m : ∀ x, D1 x ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) := fun x => (hm _).2 (hsmall g1 (fun e => (hg1 e).2) _ x.2)
  have hD1sq : ∀ x ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) ^ 2, D1 x ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) ^ 2 := by
    intro x hx
    rw [pow_two] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb' => ?_) fun a b ha hb' => by rw [map_add]; exact add_mem ha hb'
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul ha (hD1m b)) (Ideal.mul_mem_mul hb' (hD1m a))
  have hDe : ∀ e, ¬ up e → ∀ x ∈ idealSpanNormLtOne (c.stageRing T.numBlocks), De e x ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) := by
    intro e he x hx
    have hx' := (hspan x).1 ((hm x).1 hx)
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, hi⟩ | ⟨p, -, hp⟩
      · obtain ⟨w, hw, e1⟩ := (hb e).2 i ⟨y, hRL _ y.2⟩ hi
        have hy : ‖(y : Ω)‖ < 1 := (hspan y).2 (Ideal.subset_span (Or.inl ⟨i, hi⟩))
        refine (hm _).2 ?_
        rw [derivationRestrict_coe, e1, norm_mul, ← hi]
        exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hy (hOL hw).2
      · refine (hm _).2 ?_
        rw [derivationRestrict_coe, CodimOne.Local.basisDerivation_isBasisDerivation h10 hT hc e (.inr (.inr p)) _ hp, if_neg fun h => he ⟨p, h⟩]
        simp
    | zero => simp
    | add a b _ _ ha hb' => rw [map_add]; exact add_mem ha hb'
    | smul r a ha' ha =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_right _ _ ((hm _).2 ((hspan a).2 ha')))
  have hdiff : ∀ x ∈ idealSpanNormLtOne (c.stageRing T.numBlocks), DV x - D1 x ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) ^ 2 := by
    intro x hx
    have e : DV x - D1 x = ∑ e, (⟨g0 e, (hg0 e).1⟩ : c.stageRing T.numBlocks) * De e x := Subtype.ext (by
      push_cast
      rw [derivationRestrict_coe, derivationRestrict_coe, hsplit, Derivation.add_apply, TowerChart.finsetSum_derivation_apply _ (fun e => g0 e • c.basisDerivation e)]
      push_cast
      rw [add_sub_cancel_left]
      rfl)
    rw [e, pow_two]
    refine Ideal.sum_mem _ fun e _ => ?_
    by_cases hu : up e
    · have : (⟨g0 e, (hg0 e).1⟩ : c.stageRing T.numBlocks) = 0 := Subtype.ext (by simp [g0, hu])
      rw [this, zero_mul]; exact zero_mem _
    · exact Ideal.mul_mem_mul ((hm _).2 (hg0 e).2) (hDe e hu x hx)
  have hit : ∀ n : ℕ, (⇑DV)^[n] ⟨s, hs.1⟩ ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) ∧
      (⇑DV)^[n] ⟨s, hs.1⟩ - (⇑D1)^[n] ⟨s, hs.1⟩ ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) ^ 2 := by
    intro n
    induction n with
    | zero => exact ⟨(hm _).2 hs.2, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨hDVm _, ?_⟩
      have := add_mem (hdiff _ ih.1) (hD1sq _ ih.2)
      rwa [map_sub, sub_add_sub_cancel] at this
  obtain ⟨a, ha, ha2⟩ := hN s hs
  have ea : a = (⇑D1)^[N] ⟨s, hs.1⟩ := Subtype.ext (by rw [ha, derivationRestrict_iterate])
  refine ⟨(⇑DV)^[N] ⟨s, hs.1⟩, derivationRestrict_iterate _ _ _ _ _ N s hs.1, ?_⟩
  have := add_mem (hit N).2 (ea ▸ ha2)
  rwa [sub_add_cancel] at this

set_option maxHeartbeats 1000000 in

theorem thickTower_exists_unitChart (hStd : IsStandardFramedSetup K F) {Dh : Derivation k Ω Ω} (A : AdaptedTowerData F Dh) (hA : IsAdaptedTower A)
    (hlt : (A.φ : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun h => Dh h)) (Dsh : Derivation k A.topField A.topField)
    (hphi : ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => Dh h - (Dsh h : Ω))) (e₀ : ℝ) (he₀ : 0 < e₀)
    (Q : ℝ → RequirementRules A.tower) (hQ : ∀ γ, (Q γ).IsAdmissible F) (hind : GammaOnlyAtLevelZero Q) :
    ∃ R : TowerChart F A.tower, R.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ R.lattice ∧ A.φ < γ ∧ γ < A.φ + e₀ ∧ (Q γ).Meets R ∧
      ∃ V : Derivation k A.topField A.topField, (∀ h : A.topField, (V h : Ω) = F.valuePow (-γ) * (Dsh h : Ω)) ∧ IsGoodLogDerivation R V ∧
        ∃ (p : A.tower.Index) (s : A.topField), (s : Ω) = R.normalizedCoord p ∧ ‖(V s : Ω)‖ = 1 := by
  classical
  have hC := chartFacts_of_std K F hStd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, -, -, -, -, -, h10, -, -, -, -,
    -, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hStd
  have hF : F.IsMonomialFrame := hStd.2
  have hT : A.tower.IsBlockTower F := A.isMaxThick.1
  have hTh : A.tower.IsThick F := A.isMaxThick.2.1
  obtain ⟨c0, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hc1' : A.φ < c0 := EReal.coe_lt_coe_iff.1 hc1
  set δ := min (c0 - A.φ) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ c0 - A.φ := min_le_left _ _
  have hδ2 : δ ≤ 1 := min_le_right _ _
  obtain ⟨R1, hR1, η₀, hη, -, hltη, -⟩ := exists_chart_eta_lt hStd hC.exists_chart_meeting_requirements A.tower hT hTh (half_pos hδ0)
  obtain ⟨Sk, hSk⟩ := hR1.isBaseChart.residueField_fg
  set S : Finset Ω := Finset.univ.image R1.normalizedCoord with hSdef
  set es : Finset ℝ := Finset.univ.image R1.exponent with hesdef
  set cs : Finset Ω := Sk ∪ Finset.univ.image F.residueCoord with hcsdef
  have hSO : (↑S : Set Ω) ⊆ normLeOneIn (A.tower.stageField F A.tower.numBlocks) := by
    intro x hx
    simp only [hSdef, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
    obtain ⟨p, rfl⟩ := hx
    exact ((hC.truncations_regularLocal A.tower hT R1 hR1).2 A.tower.numBlocks le_rfl).1 (R1.u_mem_R p p.1.2)
  have hes : ∀ e ∈ es, e ∈ divisibleValueGroup K := by
    intro e he
    simp only [hesdef, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨i, rfl⟩ := he
    exact hR1.isBaseChart.exponent_mem i
  have hcs : (↑cs : Set Ω) ⊆ residueCoordAlgClosure F := by
    intro x hx
    apply hR1.isBaseChart.residueField_le
    show x ∈ R1.residueField
    rw [hSk]
    simp only [hcsdef, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range, Finset.mem_coe] at hx
    rcases hx with hx | ⟨j, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  let Q' : ℝ → RequirementRules A.tower := fun γ => (Q γ).union (CodimOne.CurvesInputs.staticChartRules A.tower S es cs)
  have hQ' : ∀ γ, (Q' γ).IsAdmissible F := fun γ =>
    RequirementRules.union_isAdmissible (hQ γ) (CodimOne.CurvesInputs.staticChartRules_isAdmissible S es cs hSO hes hcs)
  have hind' : ∀ γ γ' j, 1 ≤ j → (Q' γ).required j = (Q' γ').required j ∧ (Q' γ).latticeExponents j = (Q' γ').latticeExponents j ∧
      (Q' γ).maxIdealExponents j = (Q' γ').maxIdealExponents j ∧ (Q' γ).residueConstants j = (Q' γ').residueConstants j := by
    intro γ γ' j hj
    obtain ⟨h1, h2, h3, h4⟩ := hind γ γ' j hj
    simp only [Q', RequirementRules.union, h1, h2, h3, h4, and_self]
  obtain ⟨R, hR, γ, hγΓ, hγL, hγ1, hγ2, hmeet, ⟨V, hV, hVg⟩, h0, h1⟩ :=
    adaptedChart_exists K F hStd Dh A hA Dsh hphi (min e₀ (δ / 2)) (lt_min he₀ (half_pos hδ0)) Q' hQ' hind'
  have hγe : γ < A.φ + e₀ := lt_of_lt_of_le hγ2 (by linarith [min_le_left e₀ (δ / 2)])
  have hγδ : γ < A.φ + δ / 2 := lt_of_lt_of_le hγ2 (by linarith [min_le_right e₀ (δ / 2)])
  obtain ⟨hSR, hesR, hcsR⟩ := CodimOne.CurvesInputs.subset_of_staticChartRules_meets (RequirementRules.meets_union_right hmeet)
  have hu : ∀ p, R1.normalizedCoord p ∈ R.stageRing A.tower.numBlocks := fun p => hSR (by simp [hSdef])
  have hLat : R1.lattice ≤ R.lattice := by
    show AddSubgroup.closure (Set.range R1.exponent) ≤ R.lattice
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hesR _ (by simp [hesdef])
  have hkap : R1.residueField ≤ R.residueField := by
    rw [hSk, IntermediateField.adjoin_le_iff]
    rintro x (⟨j, rfl⟩ | hx)
    · exact hcsR (by simp [hcsdef])
    · exact hcsR (by simp [hcsdef, hx])
  have hρ := (hC.lattice_change_of_chart A.tower hT hTh R1 R hR1 hR hu hLat hkap).1
  have heta : R.totalGap < ((δ / 2 : ℝ) : EReal) := by
    refine lt_of_le_of_lt (CodimOne.CurvesInputs.chart_eta_le_of_rho_le R1 R hρ) ?_
    rw [hη]
    exact EReal.coe_lt_coe_iff.2 hltη
  obtain ⟨hOL, -, -, -, -, -, -, hspan, -, hkapR, -⟩ := (hL7 A.tower hT R hR).2 A.tower.numBlocks le_rfl

  have hcl := norm_le_exp_neg_mul_of_le_derivationOrderOn (f := fun h : A.topField => Dh h - (Dsh h : Ω)) (by simp) hphi
  have hgen : ∀ (c : ℝ) (h : A.topField), c ≤ A.φ + 1 → ‖Dh h‖ ≤ Real.exp (-c) * ‖(h : Ω)‖ →
      ‖(V h : Ω)‖ ≤ Real.exp (γ - c) * ‖(h : Ω)‖ := by
    intro c h hc hb
    have h2 : ‖(Dsh h : Ω)‖ ≤ Real.exp (-c) * ‖(h : Ω)‖ := by
      have e : (Dsh h : Ω) = Dh h + -(Dh h - (Dsh h : Ω)) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb ?_)
      rw [norm_neg]
      exact (hcl h).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [A.hτ])) (norm_nonneg _))
    rw [hV, norm_mul, Curves.Local.ThickTowers.norm_xpow hF (neg_mem hγΓ), neg_neg, sub_eq_add_neg, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hall : ∀ h : A.topField, ‖(V h : Ω)‖ ≤ Real.exp (γ - A.φ) * ‖(h : Ω)‖ := fun h =>
    hgen A.φ h (by linarith) (coe_le_phi_iff_derivationOrderGeOn.1 (le_of_eq A.hφ.symm) h trivial)
  have hL0 : ∀ h : A.topField, (h : Ω) ∈ frameFieldAlgClosure F → ‖(V h : Ω)‖ ≤ Real.exp (-(δ / 2)) * ‖(h : Ω)‖ := fun h hh =>
    (hgen (A.φ + δ) h (by linarith) (norm_le_exp_neg_mul_of_le_derivationOrderOn (f := fun h : frameFieldAlgClosure F => Dh h) (by simp) (c := A.φ + δ)
      (le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hc2.le) ⟨h, hh⟩)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _))
  obtain ⟨g, hgR, hVe⟩ := (h10 A.tower hT R hR).2.2.1 V hVg.1
  have hlow : ∀ e, (∀ p, e ≠ .inr (.inr p)) → ‖(g e : Ω)‖ ≤ Real.exp (-(δ / 2)) := by
    rintro (i | j | p) hne
    · let s : A.topField := ⟨R.monomial i, (hOL (R.xp_mem_R i A.tower.numBlocks)).1⟩
      have e1 := sum_smul_basisDerivation_apply_coord h10 hT hR g (.inl i) s rfl
      have h2 := hL0 s (hB.1 _ (hR.isBaseChart.exponent_mem i))
      have h0' : (0 : ℝ) < ‖R.monomial i‖ := norm_pos_iff.2 (hF.valuePow_ne_zero _ (hR.isBaseChart.exponent_mem i))
      rw [hVe, e1, norm_mul] at h2
      exact le_of_mul_le_mul_right h2 h0'
    · have ht : F.residueCoord j ∈ R.stageRing A.tower.numBlocks := hkapR (hcsR (by simp [hcsdef]))
      let s : A.topField := ⟨F.residueCoord j, (hOL ht).1⟩
      have e1 := sum_smul_basisDerivation_apply_coord h10 hT hR g (.inr (.inl j)) s rfl
      have h2 := hL0 s (Curves.Local.Derivations.le_relAlgClosure _ (t_mem_frameField j))
      rw [hVe, e1] at h2
      simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, mul_one] at h2
      exact h2.trans (mul_le_of_le_one_right (Real.exp_pos _).le (hOL ht).2)
    · exact absurd rfl (hne p)
  have hup : ∀ p, ∃ s : A.topField, (s : Ω) = R.normalizedCoord p ∧ (V s : Ω) = g (.inr (.inr p)) ∧ ‖(s : Ω)‖ < 1 := fun p => by
    have hm := R.u_mem_R p p.1.2
    refine ⟨⟨R.normalizedCoord p, (hOL hm).1⟩, rfl, ?_, (hspan ⟨_, hm⟩).2 (Ideal.subset_span (Or.inr ⟨p, p.1.2, rfl⟩))⟩
    rw [hVe, sum_smul_basisDerivation_apply_coord h10 hT hR g (.inr (.inr p)) _ rfl]; simp
  by_cases hcase : ∃ p, ‖(g (.inr (.inr p)) : Ω)‖ = 1
  · obtain ⟨p, hp⟩ := hcase
    obtain ⟨s, hs, hVs, hs1⟩ := hup p
    refine ⟨R, hR, γ, hγΓ, hγL, lt_of_le_of_ne hγ1 fun h => ?_, hγe, RequirementRules.meets_union_left hmeet, V, hV, hVg, p, s, hs,
      by rw [hVs, hp]⟩
    have := hall s
    rw [hVs, hp, ← h, sub_self, Real.exp_zero, one_mul] at this
    exact absurd hs1 (not_lt.2 this)
  · exfalso
    have hgm : ∀ e, ‖(g e : Ω)‖ < 1 := by
      intro e
      by_cases he : ∃ p, e = .inr (.inr p)
      · obtain ⟨p, rfl⟩ := he
        exact lt_of_le_of_ne (hOL (hgR _)).2 fun h => hcase ⟨p, h⟩
      · exact (hlow e fun p hp => he ⟨p, hp⟩).trans_lt (Real.exp_lt_one_iff.2 (by linarith))
    have hγφ : γ = A.φ := by
      rcases Nat.eq_zero_or_pos A.tieLength with hi | hi
      · rw [(h0 hi).1, (A.noTie_spec hi).1]
      · rcases h1 hi with h | ⟨-, -, s, hs, hns⟩
        · exact h
        · exfalso
          apply hns
          rw [← hV, hVe, TowerChart.finsetSum_derivation_apply]
          push_cast
          refine Finset.sum_induction _ (fun z : Ω => ‖z‖ < 1) (fun a b ha hb' => lt_of_le_of_lt
            (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb')) (by simp) fun e _ => ?_
          change ‖((g e * R.basisDerivation e s : A.tower.stageField F A.tower.numBlocks) : Ω)‖ < 1
          rw [IntermediateField.coe_mul, norm_mul]
          exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hgm e) (hOL (((h10 A.tower hT R hR).2.1 e).1 s hs)).2
    refine not_mapsTo_maximalIdeal_of_small_base_coeffs hStd hT hTh hR heta g hlow hgR hgm (fun h => ?_) (hVe ▸ hVg.2)
    have := hall h
    rwa [hγφ, sub_self, Real.exp_zero, one_mul, hVe] at this

end Foliation.AllRanks.Local.LieAlgebroid
