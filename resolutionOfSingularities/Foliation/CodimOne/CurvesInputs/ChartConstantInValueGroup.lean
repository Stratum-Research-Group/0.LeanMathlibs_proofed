import Foliation.Curves.LocalToGlobal.CoordinateDerivationsPreserveTower
import Foliation.Curves.Local.Derivations.BoundedDerivationsThickTower
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.isTower_of_isStdRg (hS : S.IsStandardRings) : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1

theorem _root_.Foliation.CodimOne.CurvesInputs.tower_L_top_eq_Ka (hS : S.IsStandardRings) : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2

theorem _root_.Foliation.CodimOne.CurvesInputs.isMonomialFrame_of_isStdRg' (hS : S.IsStandardRings) : S.frame.IsMonomialFrame := hS.frame_standard.2

theorem _root_.Foliation.CodimOne.CurvesInputs.charZero_of_isStdRg (hS : S.IsStandardRings) : CharZero k := hS.charZero

theorem _root_.Foliation.CodimOne.CurvesInputs.tower_yy_mem_Ka (hS : S.IsStandardRings) (p : S.extendedTower.Index) : S.extendedTower.elemAt p ∈ algClosureInCompletion S.residueField := by
  rw [← CodimOne.CurvesInputs.tower_L_top_eq_Ka hS]
  exact L_le_L_top S.extendedTower S.frame (p.1.val + 1) (S.extendedTower.y_mem_L_succ S.frame p.1 p.2)

theorem _root_.Foliation.CodimOne.CurvesInputs.residueCoord_mem_Ka (hS : S.IsStandardRings) (p : S.CoordIndex) : S.residueCoord p ∈ algClosureInCompletion S.residueField := by
  rcases p with i | j | p
  · exact le_relAlgClosure _ ((CodimOne.CurvesInputs.isMonomialFrame_of_isStdRg' hS).valueCoord_mem i)
  · exact le_relAlgClosure _ ((CodimOne.CurvesInputs.isMonomialFrame_of_isStdRg' hS).residueCoord_mem j)
  · exact CodimOne.CurvesInputs.tower_yy_mem_Ka hS p

theorem _root_.Foliation.CodimOne.CurvesInputs.derivationToFun_zero_derivation (a : Ω) : derivationToFun (0 : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) a = 0 := by
  unfold derivationToFun; split_ifs <;> simp

theorem _root_.Foliation.CodimOne.CurvesInputs.coordDerivation_isDualCoordinateDerivation (hS : S.IsStandardRings) (p : S.CoordIndex) : IsDualCoordinateDerivation S.frame S.extendedTower (S.coordDerivation p) := by
  have hcase : S.IsCoordDerivation p (S.coordDerivation p) ∨ S.coordDerivation p = 0 := by
    unfold StrictHenselianSetting.coordDerivation
    split_ifs with h
    · exact Or.inl h.choose_spec
    · exact Or.inr rfl
  rcases hcase with hI | h0
  · have key : ∀ p' : S.CoordIndex, derivationToFun (S.coordDerivation p) (S.residueCoord p') =
        if p = p' then (if p.isLeft then S.residueCoord p else 1) else 0 := by
      intro p'
      rw [derivationToFun_eq_apply _ (CodimOne.CurvesInputs.residueCoord_mem_Ka hS p'), hI p' ⟨_, CodimOne.CurvesInputs.residueCoord_mem_Ka hS p'⟩ rfl]
    refine ⟨fun i => ?_, fun j => ?_, fun q => ?_⟩
    · have := key (.inl i)
      simp only [StrictHenselianSetting.residueCoord] at this
      by_cases h : p = .inl i
      · subst h; exact ⟨1, by rw [this]; simp⟩
      · exact ⟨0, by rw [this, if_neg h]; simp⟩
    · have := key (.inr (.inl j))
      simp only [StrictHenselianSetting.residueCoord] at this
      by_cases h : p = .inr (.inl j)
      · subst h; right; rw [this]; simp
      · left; rw [this, if_neg h]
    · have := key (.inr (.inr q))
      simp only [StrictHenselianSetting.residueCoord] at this
      by_cases h : p = .inr (.inr q)
      · subst h; right; rw [this]; simp
      · left; rw [this, if_neg h]
  · rw [h0]
    exact ⟨fun i => ⟨0, by rw [CodimOne.CurvesInputs.derivationToFun_zero_derivation]; simp⟩, fun j => Or.inl (CodimOne.CurvesInputs.derivationToFun_zero_derivation _),
      fun q => Or.inl (CodimOne.CurvesInputs.derivationToFun_zero_derivation _)⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.norm_eq_exp_neg_addValReal {a : Ω} (ha : a ≠ 0) : ‖a‖ = Real.exp (-addValReal a) := by
  unfold addValReal; rw [neg_neg, Real.exp_log (norm_pos_iff.2 ha)]

theorem _root_.Foliation.CodimOne.CurvesInputs.CT_mem_divisibleValueGroup {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := by
  unfold StrictHenselianSetting.centreBound
  have hf : ∀ p : S.extendedTower.Index, (c.dataPairs p).2 + Cq (c.dataPairs p).1 ∈ divisibleValueGroup S.residueField := fun p =>
    add_mem (hc.isBlockData p.1 p.2).2.1 (hCq _).1
  rcases isEmpty_or_nonempty S.extendedTower.Index with hE | hE
  · rw [Real.iSup_of_isEmpty, max_self]; exact zero_mem _
  · obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p : S.extendedTower.Index => (c.dataPairs p).2 + Cq (c.dataPairs p).1)
    rw [← hp]
    rcases le_total 0 ((c.dataPairs p).2 + Cq (c.dataPairs p).1) with h | h
    · rw [max_eq_right h]; exact hf p
    · rw [max_eq_left h]; exact zero_mem _

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_derivation_transport_of_eq {L L' : IntermediateField k Ω} (h : L = L') (τ : Derivation k L' L') :
    ∃ D : Derivation k L L, ∀ s : L, ((D s : L) : Ω) = derivationToFun τ (s : Ω) := by
  subst h
  exact ⟨τ, fun s => by rw [derivationToFun, dif_pos s.2]⟩

end

open CodimOne.CurvesInputs in

theorem _root_.Foliation.CodimOne.CurvesInputs.towerDerivationsBoundedOnCharts_of_chartDerivationLatticeBasis (S : StrictHenselianSetting k Ω E) (hS : S.IsStandardRings) (h10 : ChartDerivationLatticeBasis S.residueField S.frame) : TowerDerivationsBoundedOnCharts S := by
  have hF := CodimOne.CurvesInputs.isMonomialFrame_of_isStdRg' hS
  have hT := CodimOne.CurvesInputs.isTower_of_isStdRg hS
  have hLJ := CodimOne.CurvesInputs.tower_L_top_eq_Ka hS
  have : CharZero k := CodimOne.CurvesInputs.charZero_of_isStdRg hS
  have hstd : IsStandardFramedSetup S.residueField S.frame := hS.frame_standard
  intro Cq hCq
  refine ⟨?_, ?_⟩
  ·
    intro p a ha p'
    obtain ⟨haK, -, hd⟩ := mem_stableSubfield.1
      (mem_stableSubfield_towerField hF hT (S.coordDerivation p') (CodimOne.CurvesInputs.coordDerivation_isDualCoordinateDerivation hS p') p.1.val a ha)
    refine ⟨(S.extendedTower.stageField S.frame p.1.val).mul_mem
      (S.extendedTower.L_mono S.frame (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (hCq a).1)) hd, ?_⟩
    rw [norm_mul, norm_xpow_eq_exp_neg hF (hCq a).1]
    by_cases h0 : derivationToFun (S.coordDerivation p') a = 0
    · rw [h0, norm_zero, mul_zero]; exact zero_le_one
    · rw [CodimOne.CurvesInputs.norm_eq_exp_neg_addValReal h0, ← Real.exp_add]
      have := (hCq a).2.2 p' h0
      exact Real.exp_le_one_iff.2 (by linarith)
  · intro c hc
    have hCT := CodimOne.CurvesInputs.CT_mem_divisibleValueGroup hCq hc
    refine ⟨hCT, le_max_left _ _, ?_⟩
    intro hReq hCT0 hdiff p
    set τ := S.coordDerivation p with hτ
    have hcl := CodimOne.CurvesInputs.coordDerivation_isDualCoordinateDerivation hS p
    obtain ⟨D, hD⟩ := CodimOne.CurvesInputs.exists_derivation_transport_of_eq hLJ τ
    have hgm : S.frame.valuePow (S.centreBound Cq c.dataPairs) ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks :=
      L_le_L_top S.extendedTower S.frame 0 (xpow_mem_frameFieldAlgClosure hF hCT)
    set g : S.extendedTower.stageField S.frame S.extendedTower.numBlocks := ⟨_, hgm⟩ with hg
    have hRJ : ∀ {j : ℕ}, j ≤ S.extendedTower.numBlocks → ∀ {v : Ω}, v ∈ c.stageRing j → v ∈ c.stageRing S.extendedTower.numBlocks :=
      fun hj _ hv => TowerChart.R_monotone c hj hv
    have hR0 : ∀ {v : Ω}, v ∈ c.stageRing 0 → v ∈ c.stageRing S.extendedTower.numBlocks := fun hv => hRJ (Nat.zero_le _) hv
    have hrat : ∀ q : ℚ, ((q : ℚ) : Ω) ∈ c.stageRing S.extendedTower.numBlocks := fun q => by
      rw [← map_ratCast (algebraMap k Ω) q]; exact Subalgebra.algebraMap_mem _ _
    have hKa : ∀ {v : Ω}, v ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks → v ∈ algClosureInCompletion S.residueField := fun hv => hLJ ▸ hv

    have hcoef : ∀ e, ((g * basisFieldCoeff c D e : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) ∈ c.stageRing S.extendedTower.numBlocks := by
      intro e
      have hcm := coord_mem_L_top hstd hT hc e
      have hDe : ((D (coordInTopField c e) : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) = derivationToFun τ (c.coord e) := by
        rw [hD, coe_coordInTopField hcm]
      unfold basisFieldCoeff
      rcases e with i | j | q
      · simp only [Sum.isLeft_inl, if_true]
        push_cast
        rw [hDe, coe_coordInTopField hcm]
        have hγ := hc.isBaseChart.exponent_mem i
        obtain ⟨r, hr⟩ := exists_rat_derivationToFun_xpow τ hF hcl.onMonomialCoords hγ
        have hxne : c.coord (.inl i) ≠ 0 := hF.valuePow_ne_zero _ hγ
        have hco : c.coord (.inl i) = S.frame.valuePow (c.exponent i) := rfl
        rw [hco] at hxne ⊢
        rw [hr, mul_div_assoc, div_self hxne, mul_one]
        exact (c.stageRing S.extendedTower.numBlocks).mul_mem (hR0 hCT0) (hrat r)
      · simp only [Sum.isLeft_inr]
        push_cast
        rw [hDe]
        rcases hcl.onTranscendentalCoords j with h | h
        · simp only [TowerChart.coord]; rw [h, mul_zero]; exact zero_mem _
        · simp only [TowerChart.coord]; rw [h, mul_one]; exact hR0 hCT0
      · simp only [Sum.isLeft_inr]
        push_cast
        rw [hDe]
        have hcoq : c.coord (.inr (.inr q)) = c.normalizedCoord q := rfl
        rw [hcoq]

        have hρ : c.radius q ∈ divisibleValueGroup S.residueField := (hc.isBlockData q.1 q.2).2.1
        have hCqa : Cq (c.center q) ∈ divisibleValueGroup S.residueField := (hCq (c.center q)).1
        have hy : S.extendedTower.elemAt q ∈ algClosureInCompletion S.residueField := CodimOne.CurvesInputs.tower_yy_mem_Ka hS q
        have ha : c.center q ∈ algClosureInCompletion S.residueField := hKa (L_le_L_top S.extendedTower S.frame q.1.val (a_mem_L_own_block hstd hT hc q))
        have hX : S.frame.valuePow (c.radius q) ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ hρ
        have hXne : S.frame.valuePow (c.radius q) ≠ 0 := hF.valuePow_ne_zero _ hρ
        obtain ⟨r, hr⟩ := exists_rat_derivationToFun_xpow τ hF hcl.onMonomialCoords hρ
        have hu : c.normalizedCoord q = (S.extendedTower.elemAt q - c.center q) / S.frame.valuePow (c.radius q) := rfl
        rw [hu, derivationToFun_div_of_mem τ ((algClosureInCompletion S.residueField).sub_mem hy ha) hX hXne, derivationToFun_sub_of_mem τ hy ha, hr, ← hu]
        have hsplit : S.frame.valuePow (S.centreBound Cq c.dataPairs) / S.frame.valuePow (c.radius q) =
            S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius q - Cq (c.center q)) * S.frame.valuePow (Cq (c.center q)) := by
          rw [← hF.valuePow_add _ (sub_mem (sub_mem hCT hρ) hCqa) _ hCqa, sub_add_cancel, Local.Derivations.xpow_sub hF hCT hρ]
        have he : S.frame.valuePow (S.centreBound Cq c.dataPairs) *
            ((derivationToFun τ (S.extendedTower.elemAt q) - derivationToFun τ (c.center q)) / S.frame.valuePow (c.radius q) -
              c.normalizedCoord q * (↑r * S.frame.valuePow (c.radius q) / S.frame.valuePow (c.radius q))) =
            S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius q - Cq (c.center q)) * (S.frame.valuePow (Cq (c.center q)) * derivationToFun τ (S.extendedTower.elemAt q)) -
            S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius q - Cq (c.center q)) * (S.frame.valuePow (Cq (c.center q)) * derivationToFun τ (c.center q)) -
            S.frame.valuePow (S.centreBound Cq c.dataPairs) * c.normalizedCoord q * r := by
          have hCTe : S.frame.valuePow (S.centreBound Cq c.dataPairs) = S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius q - Cq (c.center q)) *
              S.frame.valuePow (Cq (c.center q)) * S.frame.valuePow (c.radius q) := by
            rw [← hsplit]; field_simp
          rw [hCTe]
          field_simp
        rw [he]
        have h1 := hR0 (hdiff q)
        have h2 : S.frame.valuePow (Cq (c.center q)) ∈ c.stageRing S.extendedTower.numBlocks := hR0 (hReq q).2
        refine sub_mem (sub_mem ((c.stageRing S.extendedTower.numBlocks).mul_mem h1 ?_) ((c.stageRing S.extendedTower.numBlocks).mul_mem h1
          (hRJ q.1.2.le ((hReq q).1 p)))) ((c.stageRing S.extendedTower.numBlocks).mul_mem ((c.stageRing S.extendedTower.numBlocks).mul_mem (hR0 hCT0)
          (TowerChart.u_mem_R_length c q)) (hrat r))
        rcases hcl.onTowerCoords q with h | h
        · rw [h, mul_zero]; exact zero_mem _
        · rw [h, mul_one]; exact h2
    refine ⟨g • D, ?_, fun h => ?_⟩
    · have hexp := eq_sum_basisFieldCoeff_smul_basisDerivation hstd h10 hT hc D
      have : g • D = ∑ e, (g * basisFieldCoeff c D e) • c.basisDerivation e := by
        conv_lhs => rw [hexp]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun e _ => smul_smul _ _ _
      rw [this]
      exact (h10 S.extendedTower hT c hc).2.2.2.1 _ hcoef
    · rw [Derivation.smul_apply, smul_eq_mul]
      push_cast
      rw [hD]

end Foliation.Curves.LocalToGlobal
