import Foliation.Curves.Local.NormalModule.UnboundedCaseDefect
import Foliation.Curves.Local.Derivations.ChartCoordinates

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section Lam

variable {T : BlockTower Ω} (c : TowerChart F T)

theorem zero_mem_Lam : (0 : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) ∈ c.logDerivations := by
  refine ⟨fun s _ => ?_, fun i s _ => ⟨0, zero_mem _, ?_⟩⟩
  · show ((0 : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks; exact zero_mem _
  · show ((0 : T.stageField F T.numBlocks) : Ω) = c.monomial i * 0; simp

theorem add_mem_Lam {θ θ' : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (h : θ ∈ c.logDerivations) (h' : θ' ∈ c.logDerivations) :
    θ + θ' ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · show ((θ s + θ' s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks
    exact add_mem (h.1 s hs) (h'.1 s hs)
  · obtain ⟨g, hg, e⟩ := h.2 i s hs
    obtain ⟨g', hg', e'⟩ := h'.2 i s hs
    refine ⟨g + g', add_mem hg hg', ?_⟩
    show ((θ s + θ' s : T.stageField F T.numBlocks) : Ω) = _
    rw [IntermediateField.coe_add, e, e', mul_add]

theorem smul_mem_Lam {s0 : T.stageField F T.numBlocks} (hs0 : (s0 : Ω) ∈ c.stageRing T.numBlocks) {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)}
    (h : θ ∈ c.logDerivations) : s0 • θ ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · show ((s0 * θ s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks
    rw [IntermediateField.coe_mul]; exact mul_mem hs0 (h.1 s hs)
  · obtain ⟨g, hg, e⟩ := h.2 i s hs
    refine ⟨s0 * g, mul_mem hs0 hg, ?_⟩
    show ((s0 * θ s : T.stageField F T.numBlocks) : Ω) = _
    rw [IntermediateField.coe_mul, e]; ring

theorem sum_mem_Lam {ι : Type*} (s : Finset ι) (f : ι → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (h : ∀ i ∈ s, f i ∈ c.logDerivations) : ∑ i ∈ s, f i ∈ c.logDerivations := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_mem_Lam c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_Lam c (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Lam

theorem sum_derivation_apply {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} (s : Finset ι)
    (f : ι → Derivation k A A) (a : A) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem nu_xpow_eq_real_coe (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : addVal (F.valuePow γ) = ((γ : ℝ) : EReal) := by
  rw [nu_eq_neg_log_norm (hF.valuePow_ne_zero γ hγ)]
  exact congrArg _ (hF.addValReal_valuePow γ hγ)

theorem nu_nonneg_of_norm_le_one {a : Ω} (h : ‖a‖ ≤ 1) : (0 : EReal) ≤ addVal a := by
  by_cases ha : a = 0
  · rw [ha, nu_zero]; exact le_top
  rw [nu_eq_neg_log_norm ha]
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  exact EReal.coe_nonneg.2 (by have := Real.log_nonpos hp.le h; linarith)

theorem le_nu_of_norm_xpow_neg_mul_le_one (hF : F.IsMonomialFrame) {N : ℝ} (hN : N ∈ divisibleValueGroup K) {h : Ω} (H : ‖F.valuePow (-N) * h‖ ≤ 1) :
    ((N : ℝ) : EReal) ≤ addVal h := by
  have h0 := nu_nonneg_of_norm_le_one H
  rw [nu_mul, nu_xpow_eq_real_coe hF (neg_mem hN)] at h0
  by_cases hh : h = 0
  · rw [hh, nu_zero]; exact le_top
  rw [nu_eq_neg_log_norm hh] at h0 ⊢
  rw [← EReal.coe_add] at h0
  exact EReal.coe_le_coe_iff.2 (by have := EReal.coe_nonneg.1 h0; linarith)

theorem norm_xpow_le_one (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (h0 : 0 ≤ γ) : ‖F.valuePow γ‖ ≤ 1 := by
  have hv := hF.addValReal_valuePow γ hγ
  have hne := hF.valuePow_ne_zero γ hγ
  unfold addValReal at hv
  have hp : 0 < ‖F.valuePow γ‖ := norm_pos_iff.mpr hne
  have : Real.log ‖F.valuePow γ‖ ≤ 0 := by linarith
  exact (Real.log_nonpos_iff hp.le).1 this |>.trans le_rfl

namespace DenseBlockData

variable {S : DenseBlockData F} {c : TowerChart F S.towerSnocDense}

theorem Ad_last_eq_Az (c : TowerChart F S.towerSnocDense) :
    blockHenselization F (S.towerSnocDense.stageField F (S.denseLevel : ℕ)) (S.towerSnocDense.generator S.denseLevel) (c.blockData S.denseLevel) = S.denseHenselAlgebra c.lastBlockData := by
  have hL : S.towerSnocDense.stageField F (S.denseLevel : ℕ) = S.towerTopField := S.tower.L_snoc_of_le S.denseBlock F S.tower.numBlocks le_rfl
  have hu : Set.range ((c.blockData S.denseLevel).normalizedCoord F (S.towerSnocDense.generator S.denseLevel)) = Set.range (c.lastBlockData.normalizedCoord F S.denseBlock) := by
    rw [← TowerChart.range_u_last c (by simp)]; rfl
  unfold denseHenselAlgebra blockHenselization; rw [hL, hu]

theorem StandingChartFacts.R_le_Az (X : S.StandingChartFacts c) : c.stageRing S.towerSnocDense.numBlocks ≤ S.denseHenselAlgebra c.lastBlockData := by
  have := (X.c1L7_holds S.towerSnocDense X.towerSnocDense_isTower c X.isChart).1 S.denseLevel
  rw [Ad_last_eq_Az c] at this
  exact this

theorem denseEval_indep_of_exponent (S : DenseBlockData F) (hF : F.IsMonomialFrame) (hL4p : BlockRingHenselisationAndEvaluation K F) (hbase : IsBaseField F S.towerTopField)
    (hblock : IsBreadthBlock K S.towerTopField S.denseBlock) {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd)
    (hxLJ : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ S.towerTopField) {h : Ω} {C1 C2 : ℝ}
    (h1g : C1 ∈ divisibleValueGroup K) (h2g : C2 ∈ divisibleValueGroup K) (h10 : 0 ≤ C1) (h20 : 0 ≤ C2)
    (H1 : F.valuePow C1 * h ∈ S.denseHenselAlgebra zd) (H2 : F.valuePow C2 * h ∈ S.denseHenselAlgebra zd) :
    S.denseEval zd C1 h = S.denseEval zd C2 h := by
  have hev := (hL4p S.towerTopField hbase S.denseBlock hblock zd hzd).2.2.2.2.1
  have hOL : ∀ γ ∈ divisibleValueGroup K, 0 ≤ γ → F.valuePow γ ∈ S.denseHenselAlgebra zd ∧ F.valuePow γ ∈ normLeOneIn S.towerTopField := fun γ hγ h0 => by
    have hO : F.valuePow γ ∈ normLeOneIn S.towerTopField := ⟨hxLJ γ hγ, norm_xpow_le_one hF hγ h0⟩
    exact ⟨subset_henselizationIn _ (Or.inl hO), hO⟩
  have key : ∀ {A B : ℝ}, A ∈ divisibleValueGroup K → B ∈ divisibleValueGroup K → 0 ≤ B → F.valuePow A * h ∈ S.denseHenselAlgebra zd →
      S.denseEval zd (A + B) h = S.denseEval zd A h := by
    intro A B hA hB hB0 HA
    obtain ⟨hBAz, hBOL⟩ := hOL B hB hB0
    unfold denseEval
    have e1 : F.valuePow (A + B) * h = F.valuePow B * (F.valuePow A * h) := by
      rw [xpow_add_of_mem_divisibleValueGroup hF hA hB]; ring
    rw [e1, (hev.2.2.2.1 _ hBAz _ HA).2, hev.2.1 _ hBOL hBAz, neg_add,
      xpow_add_of_mem_divisibleValueGroup hF (neg_mem hA) (neg_mem hB)]
    have : F.valuePow (-B) * F.valuePow B = 1 := xpow_neg_mul_xpow hF hB
    linear_combination (F.valuePow (-A) * blockEvaluation F S.towerTopField S.denseBlock zd (F.valuePow A * h)) * this
  have := key h1g h2g h20 H1
  rw [add_comm] at this
  rw [← this, key h2g h1g h10 H2]

theorem xpow_mul_sub_sum_mem_R (X : S.StandingChartFacts c) {C σ : ℝ} {zd : BlockData Ω S.trdeg} (hCg : C ∈ divisibleValueGroup K)
    (hσg : σ ∈ divisibleValueGroup K) (hxσ : F.valuePow σ ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hθa : ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg), F.valuePow σ * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.stageRing S.towerSnocDense.numBlocks)
    (i : Fin S.trdeg) {A : Ω} (B : S.FlatCoordIndex → Ω) (hA : F.valuePow C * A ∈ c.stageRing S.towerSnocDense.numBlocks)
    (hB : ∀ e, F.valuePow C * B e ∈ c.stageRing S.towerSnocDense.numBlocks) :
    F.valuePow (C + σ) * (A - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * B e) ∈ c.stageRing S.towerSnocDense.numBlocks := by
  have hF := X.isMonomialFrame
  have t1 : F.valuePow (C + σ) * A ∈ c.stageRing S.towerSnocDense.numBlocks := xpow_add_mul_mem_of_xpow_mem hF hCg hσg hA hxσ
  have t2 : ∀ e, F.valuePow (C + σ) * (derivationToFun (S.basisDerivation e) (zd.center i) * B e) ∈ c.stageRing S.towerSnocDense.numBlocks := fun e =>
    xpow_mul_mem_of_eq hF (by ring) (xpow_add_mul_mul_mem hF hσg hCg (hθa e i) (hB e))
  rw [mul_sub, Finset.mul_sum]
  exact sub_mem t1 (sum_mem fun e _ => t2 e)

end DenseBlockData

end Foliation.Curves.Local.NormalModule
