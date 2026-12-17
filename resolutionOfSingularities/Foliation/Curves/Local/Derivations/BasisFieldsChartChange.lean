import Foliation.Curves.Local.Derivations.ChartChangeMatrixEntries

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}
  {F : MonomialFrame K} {T : BlockTower Ω}

theorem eReal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

def indicesFromBlock (T : BlockTower Ω) (j : ℕ) : Finset T.Index := Finset.univ.filter (fun q => j ≤ q.1.val)

noncomputable abbrev chartChangeExponentFactor (c0 c : TowerChart F T) (p : T.Index) : T.stageField F T.numBlocks := chartChangeMatrixEntry c0 c (.inr (.inr p)) p

section Main
variable (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c0 c : TowerChart F T}
  (hc0 : c0.IsTowerChart) (hc : c.IsTowerChart) (hu0 : ∀ p, c0.normalizedCoord p ∈ c.stageRing T.numBlocks) (hlat : c0.lattice ≤ c.lattice)
include h h10 hT hc0 hc hu0

theorem memChartRing_chartChangeMatrixEntry (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (p' : T.Index) : MemChartRing c (chartChangeMatrixEntry c0 c e p') :=
  memChartRing_apply_of_mem_Lam ((h10 T hT c hc).2.1 e) (by
    unfold MemChartRing
    rw [coe_coordInTopField (c := c0) (e := .inr (.inr p')) (u_mem_L_top h hT hc0 p')]
    exact hu0 p')

include hlat in

theorem prod_chartChangeExponentFactor_smul_basisDerivation_mem_laterBlockFieldSpan : ∀ m j, j + m = T.numBlocks → ∀ p : T.Index, j ≤ p.1.val →
    (∏ q ∈ indicesFromBlock T j, chartChangeExponentFactor c0 c q) • c0.basisDerivation (.inr (.inr p)) ∈ laterBlockFieldSpan c j := by
  intro m
  induction m with
  | zero => intro j hj p hp; have := p.1.2; omega
  | succ m ih =>
    intro j hj p hp
    have IH := ih (j + 1) (by omega)
    have hsub : indicesFromBlock T (j + 1) ⊆ indicesFromBlock T j := by
      intro q hq; simp only [indicesFromBlock, Finset.mem_filter, Finset.mem_univ, true_and] at *; omega
    have hE : ∀ q, MemChartRing c (chartChangeExponentFactor c0 c q) := fun q => memChartRing_chartChangeMatrixEntry h h10 hT hc0 hc hu0 _ q
    rcases Nat.lt_or_ge j p.1.val with hlt | hge
    · rw [← Finset.prod_sdiff hsub, mul_smul]
      exact smul_mem_laterBlockFieldSpan (mem_laterBlockFieldSpan_of_le (Nat.le_succ j) (IH p hlt)) (memChartRing_prod _ _ fun q _ => hE q)
    · have hpS : p ∈ indicesFromBlock T j := by simp only [indicesFromBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hpS1 : p ∉ indicesFromBlock T (j + 1) := by
        simp only [indicesFromBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hsub' : indicesFromBlock T (j + 1) ⊆ (indicesFromBlock T j).erase p := fun q hq =>
        Finset.mem_erase.2 ⟨fun h' => hpS1 (h' ▸ hq), hsub hq⟩
      set P := ∏ q ∈ indicesFromBlock T (j + 1), chartChangeExponentFactor c0 c q with hPdef
      set Q1 := ∏ q ∈ (indicesFromBlock T j).erase p \ indicesFromBlock T (j + 1), chartChangeExponentFactor c0 c q with hQ1def
      have hP : MemChartRing c P := memChartRing_prod _ _ fun q _ => hE q
      have hQ1 : MemChartRing c Q1 := memChartRing_prod _ _ fun q _ => hE q
      have hprod : ∏ q ∈ indicesFromBlock T j, chartChangeExponentFactor c0 c q = chartChangeExponentFactor c0 c p * (Q1 * P) := by
        rw [hPdef, hQ1def, Finset.prod_sdiff hsub', Finset.mul_prod_erase _ _ hpS]
      have hU := basisDerivation_u_eq_sum_chartChangeMatrixEntry h h10 hT hc0 hc hlat p
      have hsplit : ∑ p', chartChangeMatrixEntry c0 c (.inr (.inr p)) p' • c0.basisDerivation (.inr (.inr p')) =
          chartChangeMatrixEntry c0 c (.inr (.inr p)) p • c0.basisDerivation (.inr (.inr p)) +
            ∑ p' ∈ indicesFromBlock T (j + 1), chartChangeMatrixEntry c0 c (.inr (.inr p)) p' • c0.basisDerivation (.inr (.inr p')) := by
        rw [← Finset.sum_insert (f := fun p' => chartChangeMatrixEntry c0 c (.inr (.inr p)) p' • c0.basisDerivation (.inr (.inr p'))) hpS1]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro q _ hq
        rw [Finset.mem_insert, not_or] at hq
        have hq2 : ¬ (j + 1 ≤ q.1.val) := fun h' =>
          hq.2 (by simp only [indicesFromBlock, Finset.mem_filter, Finset.mem_univ, true_and]; exact h')
        rcases Nat.lt_or_ge q.1.val p.1.val with hq1 | hq1
        · rw [chartChangeMatrixEntry_u_of_lt h h10 hT hc0 hc hq1, zero_smul]
        · rw [chartChangeMatrixEntry_u_of_same_block_of_ne h h10 hT hc0 hc hlat (Fin.ext (by omega)) hq.1, zero_smul]
      have hEB : chartChangeExponentFactor c0 c p • c0.basisDerivation (.inr (.inr p)) = c.basisDerivation (.inr (.inr p)) -
          ∑ p' ∈ indicesFromBlock T (j + 1), chartChangeMatrixEntry c0 c (.inr (.inr p)) p' • c0.basisDerivation (.inr (.inr p')) := by
        rw [hU, hsplit, add_sub_cancel_right]
      rw [hprod, mul_comm, mul_smul, hEB, smul_sub, Finset.smul_sum]
      refine sub_mem_laterBlockFieldSpan (smul_mem_laterBlockFieldSpan (basisDerivation_u_mem_laterBlockFieldSpan p (by omega)) (memChartRing_mul hQ1 hP)) (sum_mem_laterBlockFieldSpan _ _ fun q hq => ?_)
      rw [smul_smul, show Q1 * P * chartChangeMatrixEntry c0 c (.inr (.inr p)) q = Q1 * chartChangeMatrixEntry c0 c (.inr (.inr p)) q * P
        by ring, mul_smul]
      have hq' : j + 1 ≤ q.1.val := by
        simpa only [indicesFromBlock, Finset.mem_filter, Finset.mem_univ, true_and] using hq
      exact smul_mem_laterBlockFieldSpan (mem_laterBlockFieldSpan_of_le (Nat.le_succ j) (IH q hq')) (memChartRing_mul hQ1 (memChartRing_chartChangeMatrixEntry h h10 hT hc0 hc hu0 _ q))

end Main

theorem chartLatticeComparison_of_chartChangeMatrix (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F)
    (h10 : ChartDerivationLatticeBasis K F) : ChartLatticeComparison K F := by
  classical
  intro T hT hthick c0 c hc0 hc hu0 hlat _hkap
  have hEval : ∀ p, ((chartChangeExponentFactor c0 c p : T.stageField F T.numBlocks) : Ω) = F.valuePow (c.radius p - c0.radius p) :=
    fun p => chartChangeMatrixEntry_u_self h h10 hT hc0 hc hlat p
  have hE : ∀ p, MemChartRing c (chartChangeExponentFactor c0 c p) := fun p => memChartRing_chartChangeMatrixEntry h h10 hT hc0 hc hu0 _ p
  have hγ : ∀ p, c.radius p - c0.radius p ∈ divisibleValueGroup K := fun p =>
    sub_mem (hc.isBlockData p.1 p.2).2.1 (hc0.isBlockData p.1 p.2).2.1
  have hδ : ∀ p, c0.radius p ≤ c.radius p := by
    intro p
    have hn : ‖((chartChangeExponentFactor c0 c p : T.stageField F T.numBlocks) : Ω)‖ ≤ 1 := (((h7 T hT c hc).2 T.numBlocks le_rfl).1 (hE p)).2
    rw [hEval] at hn
    have hv := h.2.addValReal_valuePow _ (hγ p)
    unfold addValReal at hv
    have hpos : 0 < ‖F.valuePow (c.radius p - c0.radius p)‖ := norm_pos_iff.2 (h.2.valuePow_ne_zero _ (hγ p))
    have := Real.log_nonpos hpos.le hn
    linarith
  have hprodval : ∀ s : Finset T.Index, ((∏ q ∈ s, chartChangeExponentFactor c0 c q : T.stageField F T.numBlocks) : Ω) =
      F.valuePow (∑ q ∈ s, (c.radius q - c0.radius q)) := by
    intro s
    rw [intermediateField_coe_finset_prod, xpow_finset_sum h.2 _ _ fun q _ => hγ q]
    exact Finset.prod_congr rfl fun q _ => hEval q
  have hS0 : indicesFromBlock T 0 = Finset.univ := by
    ext q; simp [indicesFromBlock]
  have hclU : ∀ p : T.Index, (∏ q, chartChangeExponentFactor c0 c q) • c0.basisDerivation (.inr (.inr p)) ∈ c.logDerivations := by
    intro p
    have := prod_chartChangeExponentFactor_smul_basisDerivation_mem_laterBlockFieldSpan h h10 hT hc0 hc hu0 hlat T.numBlocks 0 (by omega) p (Nat.zero_le _)
    rw [hS0] at this
    exact mem_Lam_of_mem_laterBlockFieldSpan h10 hT hc this
  have hSR : MemChartRing c (∏ q, chartChangeExponentFactor c0 c q) := memChartRing_prod _ _ fun q _ => hE q
  have hB : ∀ e, c.basisDerivation e ∈ c.logDerivations := fun e => (h10 T hT c hc).2.1 e
  refine ⟨hδ, Finset.sum_nonneg fun p _ => sub_nonneg.2 (hδ p), ?_, ?_, ?_, ?_⟩
  ·
    have hb : ∀ p : T.Index, ∃ β : ℝ, T.breadthAt F p = (β : EReal) ∧ c.radius p < β := by
      intro p
      have h1 : ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - c.center p) := (hc.isBlockData p.1 p.2).2.2
      have h2 : addVal (T.elemAt p - c.center p) ≤ T.breadthAt F p :=
        le_iSup (fun a : T.stageField F p.1 => addVal (T.elemAt p - (a : Ω))) ⟨c.center p, a_mem_L_own_block h hT hc p⟩
      have h3 := lt_of_lt_of_le h1 h2
      have h4 := hthick p
      induction hbp : T.breadthAt F p using EReal.rec with
      | bot => rw [hbp] at h3; exact absurd h3 (not_lt_bot)
      | coe β => rw [hbp] at h3; exact ⟨β, rfl, EReal.coe_lt_coe_iff.1 h3⟩
      | top => exact absurd hbp h4
    choose β hβ hρβ using hb
    have heta : c0.totalGap = ((∑ p, (β p - c0.radius p) : ℝ) : EReal) := by
      unfold TowerChart.totalGap
      rw [eReal_coe_finset_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hβ p, EReal.coe_sub]
    rw [heta]
    exact EReal.coe_le_coe_iff.2 (Finset.sum_le_sum fun p _ => by linarith [hρβ p])
  ·
    rw [← hprodval]
    exact hSR
  ·
    refine ⟨∏ q, chartChangeExponentFactor c0 c q, hprodval _, fun e => ?_⟩
    rcases e with l | j | p
    · rw [basisDerivation_xp_eq_sum_monomialExponentChangeCoeff h h10 hT hc0 hc hlat l, smul_sub, Finset.smul_sum, Finset.smul_sum]
      refine sub_mem_Lam (sum_mem_Lam _ _ fun m _ => ?_) (sum_mem_Lam _ _ fun p _ => ?_)
      · rw [smul_smul]
        exact smul_mem_Lam_of_memChartRing (hB _) (memChartRing_mul hSR (memChartRing_monomialExponentChangeCoeff h h10 hT hc0 hc l m))
      · rw [smul_comm]
        exact smul_mem_Lam_of_memChartRing (hclU p) (memChartRing_sum _ _ fun m _ =>
          memChartRing_mul (memChartRing_monomialExponentChangeCoeff h h10 hT hc0 hc l m) (memChartRing_chartChangeMatrixEntry h h10 hT hc0 hc hu0 _ p))
    · have ht := basisDerivation_t_eq_add_sum_chartChangeMatrixEntry h h10 hT hc0 hc hlat j
      have ht' : c0.basisDerivation (.inr (.inl j)) = c.basisDerivation (.inr (.inl j)) -
          ∑ p', chartChangeMatrixEntry c0 c (.inr (.inl j)) p' • c0.basisDerivation (.inr (.inr p')) := by
        rw [ht, add_sub_cancel_right]
      rw [ht', smul_sub, Finset.smul_sum]
      refine sub_mem_Lam (smul_mem_Lam_of_memChartRing (hB _) hSR) (sum_mem_Lam _ _ fun p _ => ?_)
      rw [smul_comm]
      exact smul_mem_Lam_of_memChartRing (hclU p) (memChartRing_chartChangeMatrixEntry h h10 hT hc0 hc hu0 _ p)
    · exact hclU p
  ·
    intro j hj
    refine ⟨∏ q ∈ indicesFromBlock T j, chartChangeExponentFactor c0 c q, hprodval _, fun p hp => ?_⟩
    obtain ⟨g, hg, hg0, hV⟩ := prod_chartChangeExponentFactor_smul_basisDerivation_mem_laterBlockFieldSpan h h10 hT hc0 hc hu0 hlat (T.numBlocks - j) j (by omega) p hp
    exact ⟨g, hg, hg0, hV⟩

end Foliation.Curves.Local.Derivations

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem chartLatticeComparison (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F)
    (h10 : ChartDerivationLatticeBasis K F) : ChartLatticeComparison K F :=
  chartLatticeComparison_of_chartChangeMatrix K F h h7 h10

end Foliation.Curves.Local.Derivations
