import Foliation.Curves.Local.Derivations.NegLogNormBasic

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

lemma divisibleValueGroup_dense (hK : IsCompletedAlgClosureSetup K) {α β : ℝ} (hαβ : α < β) : ∃ ρ ∈ divisibleValueGroup K, α < ρ ∧ ρ < β := by
  obtain ⟨a, haK, ha0, ha1⟩ := hK.exists_norm_ne_one
  have hmem : addValReal a ∈ divisibleValueGroup K := Submodule.subset_span ⟨a, ⟨haK, ha0⟩, rfl⟩
  have hne : addValReal a ≠ 0 := by
    unfold addValReal
    intro h0
    have : Real.log ‖a‖ = 0 := by linarith
    rcases Real.log_eq_zero.mp this with h | h | h
    · exact ha0 (norm_eq_zero.mp h)
    · exact ha1 h
    · linarith [norm_nonneg a]
  obtain ⟨γ, hγ, hγpos⟩ : ∃ γ ∈ divisibleValueGroup K, 0 < γ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-addValReal a, neg_mem hmem, by linarith⟩
    · exact ⟨addValReal a, hmem, h⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hγpos).mpr hαβ)
  refine ⟨(q : ℝ) * γ, ?_, ?_, ?_⟩
  · have := Submodule.smul_mem (divisibleValueGroup K) q hγ
    rwa [Rat.smul_def] at this
  · rwa [div_lt_iff₀ hγpos] at hq1
  · rwa [lt_div_iff₀ hγpos] at hq2

lemma exists_approx_with_small_breadth_gap (hK : IsCompletedAlgClosureSetup K) [IsUltrametricDist Ω] (L : IntermediateField k Ω) (y : Ω)
    (hb : breadth L y ≠ ⊤) {g : ℝ} (hg : 0 < g) :
    ∃ a ∈ L, ∃ ρ ∈ divisibleValueGroup K, ((ρ : ℝ) : EReal) < addVal (y - a) ∧ breadth L y - ((ρ : ℝ) : EReal) < (g : EReal) := by
  have hb0 : addVal (y - 0) ≤ breadth L y := le_iSup (fun a : L => addVal (y - (a : Ω))) 0
  have hbot : breadth L y ≠ ⊥ := ne_bot_of_le_ne_bot (nu_ne_bot' _) hb0
  set B := (breadth L y).toReal
  have hB : ((B : ℝ) : EReal) = breadth L y := EReal.coe_toReal hb hbot
  have hlt : ((B - g / 2 : ℝ) : EReal) < breadth L y := by
    rw [← hB, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨a, ha⟩ := lt_iSup_iff.mp hlt
  have hle : addVal (y - (a : Ω)) ≤ breadth L y := le_iSup (fun a : L => addVal (y - (a : Ω))) a
  have hne : y - (a : Ω) ≠ 0 := by
    intro h0; rw [h0, nu_zero', top_le_iff] at hle; exact hb hle
  rw [nu_of_ne hne] at ha hle
  rw [← hB, EReal.coe_le_coe_iff] at hle
  rw [EReal.coe_lt_coe_iff] at ha
  obtain ⟨ρ, hρ, h1, h2⟩ := divisibleValueGroup_dense hK (show B - g < addValReal (y - (a : Ω)) by linarith)
  refine ⟨a, a.2, ρ, hρ, ?_, ?_⟩
  · rw [nu_of_ne hne, EReal.coe_lt_coe_iff]; exact h2
  · rw [← hB, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith

lemma ereal_sum_le_card_mul {ι : Type*} (S : Finset ι) (f : ι → EReal) (δ : ℝ)
    (hf : ∀ i ∈ S, f i ≤ (δ : EReal)) : ∑ i ∈ S, f i ≤ (((S.card : ℝ) * δ : ℝ) : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    calc f a + ∑ i ∈ S, f i ≤ (δ : EReal) + (((S.card : ℝ) * δ : ℝ) : EReal) :=
          add_le_add (hf a (Finset.mem_insert_self a S))
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      _ = ((((S.card + 1 : ℕ) : ℝ) * δ : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; push_cast; ring

variable (K F) in

theorem existsChartSmallEtaWithRequirements (h : IsStandardFramedSetup K F) (hL8 : ExistsChartWithRequirements K F) : ExistsChartSmallEtaWithRequirements K F := by
  classical
  have := h.1.2.1
  intro T hT hTh ε hε Req E Ep cs hdep hReq hE hEp hcs
  set N := Fintype.card T.Index
  set δ : ℝ := ε / (N + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b)) := fun b _ =>
    {db | IsBlockData K (T.stageField F b) (T.generator b) db ∧ ∀ t, db.gap (T.stageField F b) (T.generator b) t < (δ : EReal)}
  have hfine : ∀ (b : Fin T.numBlocks) (d : T.Index → Ω × ℝ) (g0 rho0 : ℝ), 0 < g0 →
      ∃ db ∈ Adm b d, IsFineForThresholds (T.stageField F b) (T.generator b) db g0 rho0 := by
    intro b d g0 rho0 hg0
    have hg : 0 < min g0 δ := lt_min hg0 hδ
    have hex : ∀ t : Fin (T.blockLen b), ∃ a ∈ T.stageField F b, ∃ ρ ∈ divisibleValueGroup K, ((ρ : ℝ) : EReal) < addVal (T.generator b t - a) ∧
        breadth (T.stageField F b) (T.generator b t) - ((ρ : ℝ) : EReal) < ((min g0 δ : ℝ) : EReal) := fun t =>
      exists_approx_with_small_breadth_gap h.1.2.2 _ _ (hTh ⟨b, t⟩) hg
    choose a ha ρ hρ h1 h2 using hex
    refine ⟨⟨a, ρ⟩, ⟨fun t => ⟨ha t, hρ t, h1 t⟩, fun t => ?_⟩, fun t => ⟨fun _ => ?_, fun hb => ?_⟩⟩
    · exact lt_of_lt_of_le (h2 t) (EReal.coe_le_coe_iff.mpr (min_le_right _ _))
    · exact lt_of_lt_of_le (h2 t) (EReal.coe_le_coe_iff.mpr (min_le_left _ _))
    · exact absurd hb (hTh ⟨b, t⟩)
  obtain ⟨c, hc, hadm, hreq⟩ := hL8 T hT Req E Ep cs Adm hdep hReq hE hEp hcs
    (fun b d d' _ => rfl) (fun b d db hdb => hdb.1) hfine
  refine ⟨c, hc, ?_, hreq⟩
  have hgap : ∀ p : T.Index, T.breadthAt F p - ((c.radius p : ℝ) : EReal) ≤ (δ : EReal) := fun p =>
    ((hadm p.1).2 p.2).le
  have hsum := ereal_sum_le_card_mul Finset.univ _ δ (fun p _ => hgap p)
  refine lt_of_le_of_lt hsum (EReal.coe_lt_coe_iff.mpr ?_)
  rw [Finset.card_univ]
  have hN : (0 : ℝ) < N + 1 := by positivity
  calc (N : ℝ) * δ = ε * (N / (N + 1)) := by simp only [δ]; field_simp
    _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one hN]; linarith
    _ = ε := mul_one ε

end Foliation.Curves.Local.Derivations
