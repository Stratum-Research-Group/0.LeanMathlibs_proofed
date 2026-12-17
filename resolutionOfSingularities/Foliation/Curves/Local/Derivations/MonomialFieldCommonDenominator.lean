import Foliation.Curves.Local.Derivations.MonomialFieldSums
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

namespace Foliation.Curves.Local.Derivations
open Polynomial

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section
variable [IsUltrametricDist Ω]

theorem exists_finite_data_of_mem_integers_monomialField (hF : F.IsMonomialFrame) (hL1 : MonomialExpansionFacts K F) {f : Ω} (hf : f ∈ monomialField F) (hf1 : ‖f‖ ≤ 1) :
    ∃ (Pf : Finset ℝ) (Cf : Finset Ω), (∀ p ∈ Pf, p ∈ divisibleValueGroup K ∧ 0 < p) ∧
      (↑Cf : Set Ω) ⊆ residueCoordAlgClosure F ∧
      ∀ b : BaseChart F, (∀ i, b.exponent i ∈ divisibleValueGroup K) → IsDominatedHenselianSubring b.baseRing → (b.residueField : Set Ω) ⊆ b.baseRing →
        (∀ p ∈ Pf, p ∈ AddSubmonoid.closure (Set.range b.exponent)) → (↑Cf : Set Ω) ⊆ b.residueField →
        f ∈ b.baseRing := by
  classical
  rw [monomialField, IntermediateField.mem_restrictScalars, IntermediateField.mem_adjoin_iff_div] at hf
  obtain ⟨r, hr, q, hq, rfl⟩ := hf
  obtain ⟨A, c, hA, rfl⟩ := isMonomialSum_exists_coeffs_ne_zero (isMonomialSum_of_mem_adjoin hF hr)
  obtain ⟨B, d, hB, rfl⟩ := isMonomialSum_exists_coeffs_ne_zero (isMonomialSum_of_mem_adjoin hF hq)
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · refine ⟨∅, ∅, by simp, by simp, fun b _ _ _ _ _ => ?_⟩
    simp only [Finset.sum_empty, div_zero]; exact (b.baseRing).zero_mem
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · refine ⟨∅, ∅, by simp, by simp, fun b _ _ _ _ _ => ?_⟩
    simp only [Finset.sum_empty, zero_div]; exact (b.baseRing).zero_mem
  obtain ⟨hq0, hvq⟩ := monomialSum_ne_zero_and_addValReal_eq_min hL1 hBne hB
  obtain ⟨hr0, hvr⟩ := monomialSum_ne_zero_and_addValReal_eq_min hL1 hAne hA
  set δ0 := B.min' hBne with hδ0
  have hδ0B : δ0 ∈ B := Finset.min'_mem B hBne
  have hδ0G : δ0 ∈ divisibleValueGroup K := (hB δ0 hδ0B).1
  have hge : δ0 ≤ A.min' hAne := by
    rw [norm_div, div_le_one (norm_pos_iff.2 hq0), norm_eq_exp_neg_addValReal_of_ne_zero hr0, norm_eq_exp_neg_addValReal_of_ne_zero hq0,
      hvr, hvq] at hf1
    have := Real.exp_le_exp.1 hf1
    linarith
  have hgeA : ∀ γ ∈ A, δ0 ≤ γ := fun γ hγ => hge.trans (Finset.min'_le A γ hγ)
  have hgeB : ∀ δ ∈ B, δ0 ≤ δ := fun δ hδ => Finset.min'_le B δ hδ
  refine ⟨((A ∪ B).image (· - δ0)).filter (0 < ·), A.image c ∪ B.image d, ?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_image] at hp
    obtain ⟨⟨γ, hγ, rfl⟩, hpos⟩ := hp
    refine ⟨(divisibleValueGroup K).sub_mem ?_ hδ0G, hpos⟩
    rcases Finset.mem_union.1 hγ with h | h
    · exact (hA γ h).1
    · exact (hB γ h).1
  · intro x hx
    rw [Finset.coe_union, Set.mem_union, Finset.coe_image, Finset.coe_image] at hx
    rcases hx with ⟨γ, hγ, rfl⟩ | ⟨δ, hδ, rfl⟩
    · exact (hA γ hγ).2.1
    · exact (hB δ hδ).2.1
  · intro b hgam hR hkap hPf hCf
    have hmon : ∀ γ ∈ A ∪ B, δ0 ≤ γ → γ - δ0 ∈ AddSubmonoid.closure (Set.range b.exponent) := by
      intro γ hγ hle
      rcases eq_or_lt_of_le hle with h | h
      · rw [← h, sub_self]; exact AddSubmonoid.zero_mem _
      · apply hPf
        rw [Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨γ, hγ, rfl⟩, by linarith⟩
    refine monomialSum_div_mem_baseRing hF hL1 b hgam hR hkap
      (fun γ hγ => ⟨(hA γ hγ).1,
        hCf (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem c hγ)))⟩)
      (fun δ hδ => ⟨(hB δ hδ).1, (hB δ hδ).2.1, (hB δ hδ).2.2,
        hCf (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem d hδ)))⟩) hBne
      (fun γ hγ => hmon γ (Finset.mem_union_left _ hγ) (hgeA γ hγ))
      (fun δ hδ => hmon δ (Finset.mem_union_right _ hδ) (hgeB δ hδ))

end

theorem exists_common_denominator_of_mem_divisibleValueGroup (hF : F.IsMonomialFrame) (W : Finset ℝ) (hW : ∀ w ∈ W, w ∈ divisibleValueGroup K) :
    ∃ N : ℕ, 0 < N ∧ ∀ w ∈ W,
      w ∈ AddSubgroup.closure (Set.range fun i => addValReal (F.valueCoord i) / (N : ℝ)) := by
  classical
  have hex : ∀ w ∈ W, ∃ c : Fin F.valueRank → ℚ, ∑ i, c i • addValReal (F.valueCoord i) = w := fun w hw =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hF.valueCoord_span w (hW w hw))
  choose! cw hcw using hex
  set N : ℕ := ∏ w ∈ W, ∏ i, (cw w i).den with hN
  have hNpos : 0 < N := Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => (cw w i).pos
  refine ⟨N, hNpos, fun w hw => ?_⟩
  have hdvd : ∀ i, (cw w i).den ∣ N := fun i =>
    (Finset.dvd_prod_of_mem (fun i => (cw w i).den) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun w => ∏ i, (cw w i).den) hw)
  set m : Fin F.valueRank → ℤ := fun i => (cw w i).num * ((N / (cw w i).den : ℕ) : ℤ) with hm
  have hmq : ∀ i, ((m i : ℤ) : ℝ) = ((cw w i : ℚ) : ℝ) * (N : ℝ) := by
    intro i
    have hq : ((m i : ℤ) : ℚ) = cw w i * (N : ℚ) := by
      have hD : (((N / (cw w i).den : ℕ) : ℚ)) * ((cw w i).den : ℚ) = (N : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd i)
      rw [← hD]
      simp only [hm, Int.cast_mul, Int.cast_natCast]
      rw [← Rat.mul_den_eq_num]
      ring
    have := congrArg (fun z : ℚ => (z : ℝ)) hq
    push_cast at this ⊢
    exact this
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hw' : w = ∑ i, m i • (addValReal (F.valueCoord i) / (N : ℝ)) := by
    rw [← hcw w hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, hmq i, Rat.smul_def]
    field_simp
  rw [hw']
  exact AddSubgroup.sum_mem _ fun i _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

theorem linearIndependent_addValReal_x_div_natCast (hF : F.IsMonomialFrame) {N : ℕ} (hN : 0 < N) :
    LinearIndependent ℤ (fun i => addValReal (F.valueCoord i) / (N : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hq : ∑ i, ((g i : ℚ)) • addValReal (F.valueCoord i) = 0 := by
    have : ∑ i, (g i : ℝ) * (addValReal (F.valueCoord i) / N) = 0 := by simpa [zsmul_eq_mul] using hg
    have h2 : ∑ i, (g i : ℝ) * addValReal (F.valueCoord i) = 0 := by
      have := congrArg (· * (N : ℝ)) this
      simp only [zero_mul, Finset.sum_mul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    simpa [Rat.smul_def] using h2
  have := Fintype.linearIndependent_iff.1 hF.valueCoord_linearIndependent (fun i => (g i : ℚ)) hq
  intro i
  exact_mod_cast this i

theorem addValReal_x_div_natCast_mem_divisibleValueGroup (hF : F.IsMonomialFrame) (N : ℕ) (i : Fin F.valueRank) : addValReal (F.valueCoord i) / (N : ℝ) ∈ divisibleValueGroup K := by
  have h := (divisibleValueGroup K).smul_mem ((N : ℚ)⁻¹) (addValReal_x_mem_divisibleValueGroup hF i)
  rw [Rat.smul_def] at h
  convert h using 1
  push_cast
  ring

theorem mem_divisibleValueGroup_of_mem_closure_addValReal_x_div_natCast (hF : F.IsMonomialFrame) (N : ℕ) {w : ℝ}
    (hw : w ∈ AddSubgroup.closure (Set.range fun i => addValReal (F.valueCoord i) / (N : ℝ))) : w ∈ divisibleValueGroup K := by
  have : AddSubgroup.closure (Set.range fun i => addValReal (F.valueCoord i) / (N : ℝ)) ≤
      (divisibleValueGroup K).toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact addValReal_x_div_natCast_mem_divisibleValueGroup hF N i
  exact this hw

theorem addValReal_x_mem_closure_addValReal_x_div_natCast (i : Fin F.valueRank) {N : ℕ} (hN : 0 < N) :
    addValReal (F.valueCoord i) ∈ AddSubgroup.closure (Set.range fun i => addValReal (F.valueCoord i) / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : addValReal (F.valueCoord i) = N • (addValReal (F.valueCoord i) / (N : ℝ)) := by
    rw [nsmul_eq_mul]; field_simp
  rw [this]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

theorem exists_finset_coeff_mem_of_isDominatedLocalSubring (O : Set Ω) (P : Polynomial Ω)
    (hP : ∀ i, ∃ a ∈ O, ∃ s ∈ O, ‖s‖ = 1 ∧ P.coeff i = a / s) :
    ∃ T : Finset Ω, (↑T : Set Ω) ⊆ O ∧ ∀ H : Subalgebra k Ω, IsDominatedLocalSubring H → (↑T : Set Ω) ⊆ H →
      ∀ i, P.coeff i ∈ H := by
  classical
  choose a ha s hs hs1 hcoef using hP
  refine ⟨(Finset.range (P.natDegree + 1)).image a ∪ (Finset.range (P.natDegree + 1)).image s,
    ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_union, Set.mem_union, Finset.coe_image, Finset.coe_image] at hx
    rcases hx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact ha i
    · exact hs i
  · intro H hH hT i
    by_cases hi : i ≤ P.natDegree
    · have hir : i ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.2 (by omega)
      have haH : a i ∈ H := hT (by
        rw [Finset.coe_union, Set.mem_union, Finset.coe_image]; exact Or.inl ⟨i, hir, rfl⟩)
      have hsH : s i ∈ H := hT (by
        rw [Finset.coe_union, Set.mem_union, Finset.coe_image, Finset.coe_image];
        exact Or.inr ⟨i, hir, rfl⟩)
      rw [hcoef i, div_eq_mul_inv]
      exact H.mul_mem haH (hH.2 _ hsH (hs1 i))
    · rw [P.coeff_eq_zero_of_natDegree_lt (by omega)]; exact H.zero_mem

theorem eval_mem_subalgebra_of_coeff_mem' {H : Subalgebra k Ω} (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ H) {x : Ω}
    (hx : x ∈ H) : P.eval x ∈ H := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => H.mul_mem (hP i) (H.pow_mem hx i)

theorem mem_of_hensel_root_of_unit_fraction_coeffs [IsUltrametricDist Ω] (O : Set Ω) {h : Ω} {P Q G : Polynomial Ω} {η : Ω}
    (hc : ∀ i, (∃ a ∈ O, ∃ s ∈ O, ‖s‖ = 1 ∧ P.coeff i = a / s) ∧
      (∃ a ∈ O, ∃ s ∈ O, ‖s‖ = 1 ∧ Q.coeff i = a / s) ∧
      (∃ a ∈ O, ∃ s ∈ O, ‖s‖ = 1 ∧ G.coeff i = a / s))
    (hGm : G.Monic) (hG0 : ‖G.coeff 0‖ < 1) (hG1 : ‖G.coeff 1‖ = 1) (hη : G.IsRoot η)
    (hη1 : ‖η‖ < 1) (hQ : ‖Q.eval η‖ = 1) (hh : h = P.eval η / Q.eval η) :
    ∃ T : Finset Ω, (↑T : Set Ω) ⊆ O ∧ ∀ H : Subalgebra k Ω, IsDominatedHenselianSubring H → (↑T : Set Ω) ⊆ H →
      h ∈ H := by
  classical
  obtain ⟨TP, hTP, hP⟩ := exists_finset_coeff_mem_of_isDominatedLocalSubring (k := k) O P fun i => (hc i).1
  obtain ⟨TQ, hTQ, hQc⟩ := exists_finset_coeff_mem_of_isDominatedLocalSubring (k := k) O Q fun i => (hc i).2.1
  obtain ⟨TG, hTG, hGc⟩ := exists_finset_coeff_mem_of_isDominatedLocalSubring (k := k) O G fun i => (hc i).2.2
  refine ⟨TP ∪ TQ ∪ TG, ?_, fun H hH hT => ?_⟩
  · simp only [Finset.coe_union, Set.union_subset_iff]; exact ⟨⟨hTP, hTQ⟩, hTG⟩
  · simp only [Finset.coe_union, Set.union_subset_iff] at hT
    have hPH := hP H hH.1 hT.1.1
    have hQH := hQc H hH.1 hT.1.2
    have hGH := hGc H hH.1 hT.2
    obtain ⟨η', hη'H, hη'r, hη'1⟩ := hH.2 G hGm hGH hG0 hG1
    have heq : η' = η := hensel_root_unique_of_norm_lt_one G (fun i => hH.1.1 _ (hGH i)) hG1 hη'1 hη1 hη'r hη
    rw [← heq] at hQ
    rw [hh, ← heq, div_eq_mul_inv]
    exact H.mul_mem (eval_mem_subalgebra_of_coeff_mem' P hPH hη'H) (hH.1.2 _ (eval_mem_subalgebra_of_coeff_mem' Q hQH hη'H) hQ)

end Foliation.Curves.Local.Derivations
