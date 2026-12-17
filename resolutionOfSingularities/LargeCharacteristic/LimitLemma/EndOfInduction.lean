import LargeCharacteristic.LimitLemma.SecondPoint
import LargeCharacteristic.LimitLemma.TraceStep
import LargeCharacteristic.LimitLemma.PropositionZ

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

def EndOutput {p m : ℕ} (g : Gauge (m + 1)) (S : Setting.{u} p (m + 1)) : Prop :=
  ∃ (V : Centre (Fin (m + 1)) S.k) (lb : Fin (m + 1) → ℝ), S.Dominates V ∧
    (∀ i, ENNReal.ofReal (lb i) ≤ S.ubar (V.Y i)) ∧ OutputBound g S.centre.w V lb

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)}

private theorem endOutput_dominates_of_equiv {V V' : Centre (Fin (n + 2)) S.k}
    (h : V.Equiv V') (hV' : S.Dominates V') : S.Dominates V := fun a ha => by
  rw [h a]
  exact hV' a ha

private theorem endOutput_weight_le_zero (P : ProjectedData g S) (i : Fin (n + 2)) :
    S.centre.w i ≤ S.centre.w 0 := by
  rw [P.w_zero]
  exact le_ciSup (Set.finite_range _).bddAbove i

private theorem endOutput_psi_w (P : ProjectedData g S) :
    g.psi S.centre.w = g.c 0 * S.maxWeight +
      (tailGauge g).psi (fun i : Fin (n + 1) => S.centre.w i.succ) := by
  rw [psi_eq_of_forall_le_zero g S.centre.nonneg (endOutput_weight_le_zero P), P.w_zero]
  rfl

private theorem endOutput_sum_sub (P : ProjectedData g S) (l0 : ℝ) :
    ∑ i, S.centre.w i - ∑ i, (Fin.cons l0 P.be : Fin (n + 2) → ℝ) i =
      (S.maxWeight - l0) + P.deltaLow := by
  have hΔ : P.deltaLow = ∑ i : Fin (n + 1), S.centre.w i.succ - ∑ i, P.be i := rfl
  rw [Fin.sum_univ_succ (f := S.centre.w), Fin.sum_cons, P.w_zero, hΔ]
  ring

private theorem endOutput_psi_le_add {N : ℕ} (G : Gauge N) {σ : Type*} [Fintype σ]
    [Nonempty (σ ↪ Fin N)] {u v : σ → ℝ} {t cm : ℝ} (ht : 0 ≤ t) (hc : ∀ j, G.c j ≤ cm)
    (huv : ∀ s, u s ≤ v s + t) :
    G.psi u ≤ G.psi v + Fintype.card σ * cm * t := by
  calc G.psi u = ⨆ ι : σ ↪ Fin N, ∑ s, G.c (ι s) * u s := rfl
    _ ≤ G.psi v + Fintype.card σ * cm * t := by
      refine ciSup_le fun ι => ?_
      have h1 : ∑ s, G.c (ι s) * u s ≤ ∑ s, (G.c (ι s) * v s + cm * t) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h2 := mul_le_mul_of_nonneg_left (huv s) (G.pos (ι s)).le
        have h3 := mul_le_mul_of_nonneg_right (hc (ι s)) ht
        linarith
      rw [Finset.sum_add_distrib] at h1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      have h4 := G.sum_le_psi v ι
      linarith

private theorem endOutput_tail_c_le (j : Fin (n + 1)) : (tailGauge g).c j ≤ g.c 1 := by
  show g.c j.succ ≤ g.c 1
  exact g.strictAnti.antitone (by rw [Fin.le_def]; simp)

private theorem endOutput_lb (P : ProjectedData g S) {c : MvPowerSeries (Fin (n + 1)) S.k}
    (hc : constantCoeff c = 0) (ω : Fin (n + 2) → ℝ) (hω : ∀ i, 0 ≤ ω i) {l0 : ℝ}
    (h0 : ENNReal.ofReal l0 ≤ S.ubar (X 0 - S.embA c)) :
    ∀ i, ENNReal.ofReal ((Fin.cons l0 P.be : Fin (n + 2) → ℝ) i) ≤
      S.ubar ((P.splitCentre c hc ω hω).Y i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [splitCentre] using h0
  · simp only [splitCentre, Fin.cons_succ]
    exact ENNReal.ofReal_toReal_le.trans (P.ubar_tail_le _)

private theorem endOutput_ubar_le_be1 (P : ProjectedData g S)
    {c : MvPowerSeries (Fin (n + 1)) S.k} (hc : constantCoeff c = 0) :
    S.ubar (X 0 - S.embA c) ≤ ENNReal.ofReal P.be1 := by
  have hpar := (P.centreV 0 c hc).isParameters
  have hY : (P.centreV 0 c hc).Y 0 = X 0 - S.embA c := by
    simp [centreV, splitCentre]
  refine P.ubar_le_be1 _ (hY ▸ hpar.mem_maximalIdeal 0) fun hsq => ?_
  refine hpar.linearIndependent.ne_zero 0 ?_
  show linearPart ((P.centreV 0 c hc).Y 0) = 0
  rw [hY]
  funext t
  have hord := (le_seriesOrder_iff_mem_pow _ 2).2 hsq
  refine coeff_of_lt_order (lt_of_lt_of_le ?_ hord)
  simp [Finsupp.degree_single]

private theorem endOutput_vZ_shift (P : ProjectedData g S) (Z Z' : ℝ≥0)
    {h : MvPowerSeries (Fin (n + 1)) S.k} (h0 : constantCoeff h = 0) {r : ℝ}
    (hr : ENNReal.ofReal (r - Z') ≤ (P.vZ Z).value h) :
    ENNReal.ofReal r ≤ (P.vZ (Z + Z')).value h := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable P.Xp).1 P.Xp_isParameters
  have hφ' : ∀ s, φ ((P.vZ Z).Y s) = X s := hφ
  have hφ'' : ∀ s, φ ((P.vZ (Z + Z')).Y s) = X s := hφ
  rw [Centre.value_eq_iInf _ hφ'] at hr
  rw [Centre.value_eq_iInf _ hφ'']
  refine le_iInf₂ fun b hb => ?_
  have hnu : ¬ IsUnit (φ h) := by
    rw [isUnit_map_iff, MvPowerSeries.isUnit_iff_constantCoeff, h0]
    exact not_isUnit_zero
  have hc0 : constantCoeff (φ h) = 0 := by
    by_contra hne
    exact hnu (MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hne))
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hb
    rw [coeff_zero_eq_constantCoeff_apply, hc0]
  obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb0 (Finsupp.ext hall)
  have hdeg : (1 : ℝ) ≤ ∑ t, (b t : ℝ) := by
    have h1 : (1 : ℝ) ≤ b s := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hs
    exact h1.trans (Finset.single_le_sum (f := fun t => (b t : ℝ))
      (fun t _ => Nat.cast_nonneg _) (Finset.mem_univ s))
  have hew : exponentWeight (P.vZ (Z + Z')).w b =
      exponentWeight (P.vZ Z).w b + (Z' : ℝ) * ∑ t, (b t : ℝ) := by
    simp only [exponentWeight, vZ, NNReal.coe_add]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hnn : 0 ≤ exponentWeight (P.vZ Z).w b :=
    Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) ((P.vZ Z).nonneg t)
  have h2 := hr.trans (iInf₂_le b hb)
  rw [hew]
  refine ENNReal.ofReal_le_ofReal ?_
  have hZ' : (0 : ℝ) ≤ Z' := Z'.2
  have h3 : (Z' : ℝ) ≤ (Z' : ℝ) * ∑ t, (b t : ℝ) := le_mul_of_one_le_right hZ' hdeg
  rcases ENNReal.ofReal_le_ofReal_iff'.1 h2 with h4 | h4 <;> linarith

private theorem endOutput_rho_ge (g : Gauge (n + 2)) : 1 ≤ g.c 1 / g.c (Fin.last (n + 1)) := by
  rw [le_div_iff₀ (g.pos _), one_mul]
  exact g.strictAnti.antitone (Fin.le_last _)

private theorem endOutput_one_le_Bstar (g : Gauge (n + 2)) :
    1 ≤ gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) := by
  have hρ := endOutput_rho_ge g
  have hκ : gaugeKappa (n + 1) ≤ 1 := by
    unfold gaugeKappa
    have := pow_le_one₀ (n := n + 1 - 1) (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num)
    linarith
  rw [gaugeBstar, show n + 2 - 1 = n + 1 by omega, le_div_iff₀ (gaugeKappa_pos _), one_mul]
  unfold gaugeC0
  push_cast
  have hA : (1 : ℝ) ≤ 2 * ((n : ℝ) + 2) * (2 * 1000 + 3) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have := mul_le_mul hA hρ zero_le_one (by linarith)
  linarith

private theorem endOutput_Bstar_kappa (g : Gauge (n + 2)) :
    gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) * gaugeKappa (n + 1) *
      g.c (Fin.last (n + 1)) = 2 * ((n : ℝ) + 2) * 2003 * g.c 1 := by
  have hκ := (gaugeKappa_pos (n + 1)).ne'
  have hc := (g.pos (Fin.last (n + 1))).ne'
  rw [gaugeBstar, show n + 2 - 1 = n + 1 by omega]
  unfold gaugeC0
  push_cast
  field_simp
  ring

private theorem endOutput_constM (P : ProjectedData g S) :
    P.constM = 10 ^ 5 * ((n : ℝ) + 2) * gaugeLn (n + 2) *
      gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) := by
  simp only [constM, gaugeM]
  push_cast
  ring

private theorem endOutput_Ln_pos (m : ℕ) : 0 < gaugeLn m := by
  unfold gaugeLn gaugeL
  positivity

private theorem endOutput_Xs_bound (P : ProjectedData g S) (heta : 0 < P.eta)
    (sc : P.ScaleData) :
    sc.Xs * (10 ^ 5 * ((n : ℝ) + 2) * gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1)))) ≤
      max P.eta P.deltaLow ∧ 0 < sc.Xs ∧ 100 * max P.eta P.deltaLow ≤ sc.Z1 := by
  have hB := endOutput_one_le_Bstar g
  have hLn := endOutput_Ln_pos (n + 2)
  have hM : 0 < P.constM := by
    rw [endOutput_constM]
    positivity
  have hmx : 0 < max P.eta P.deltaLow := lt_max_of_lt_left heta
  have hZ1 : 100 * max P.eta P.deltaLow ≤ sc.Z1 := by
    have := sc.Z1_ge
    unfold gaugeL at this
    exact this
  have hZ1' := sc.Z1_le
  have hX := sc.Xs_le
  rw [le_div_iff₀ hM] at hX
  refine ⟨?_, ?_, hZ1⟩
  · refine le_of_mul_le_mul_left ?_ hLn
    calc gaugeLn (n + 2) *
          (sc.Xs * (10 ^ 5 * ((n : ℝ) + 2) * gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1)))))
          = sc.Xs * P.constM := by rw [endOutput_constM]; ring
      _ ≤ sc.Z1 := hX
      _ ≤ gaugeLn (n + 2) * max P.eta P.deltaLow := hZ1'
  · have hpos : 0 < sc.Z1 / (2 * P.constM) := div_pos (by linarith) (by linarith)
    exact hpos.trans_le sc.Xs_ge

private theorem endOutput_bound (P : ProjectedData g S) (V : Centre (Fin (n + 2)) S.k)
    {u : Fin (n + 1) → ℝ} (hV : V.w = Fin.cons S.maxWeight u) (hu0 : ∀ i, 0 ≤ u i)
    (huR : ∀ i, u i ≤ S.maxWeight) {t : ℝ} (ht : 0 ≤ t) (hub : ∀ i, u i ≤ P.b i + t) {l0 : ℝ}
    (hfin : ((n : ℝ) + 1) * g.c 1 * t + gaugeKappa (n + 2) * g.c (Fin.last (n + 1)) *
      ((S.maxWeight - l0) + P.deltaLow) ≤
        gaugeKappa (n + 1) * g.c (Fin.last (n + 1)) * P.deltaLow) :
    OutputBound g S.centre.w V (Fin.cons l0 P.be) := by
  have hR := P.maxWeight_nonneg
  refine ⟨fun i => ?_, ?_⟩
  · rw [hV]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_rfl
    · simp only [Fin.cons_succ]
      exact huR j
  · rw [endOutput_sum_sub P l0, endOutput_psi_w P, hV]
    have hnn : ∀ i, 0 ≤ (Fin.cons S.maxWeight u : Fin (n + 2) → ℝ) i := cons_nonneg hR hu0
    have hle0 : ∀ i, (Fin.cons S.maxWeight u : Fin (n + 2) → ℝ) i ≤
        (Fin.cons S.maxWeight u : Fin (n + 2) → ℝ) 0 := by
      intro i
      refine Fin.cases le_rfl (fun j => ?_) i
      simpa using huR j
    rw [psi_eq_of_forall_le_zero g hnn hle0]
    simp only [Fin.cons_zero, Fin.tail_cons]
    have : Nonempty (Fin (n + 1) ↪ Fin (n + 1)) := ⟨Function.Embedding.refl _⟩
    have h1 := endOutput_psi_le_add (tailGauge g) (σ := Fin (n + 1)) ht
      (endOutput_tail_c_le (g := g)) hub
    have h2 : (tailGauge g).psi P.b ≤ (tailGauge g).psi (fun i : Fin (n + 1) => S.centre.w i.succ) -
        gaugeKappa (n + 1) * g.c (Fin.last (n + 1)) * P.deltaLow := P.psi_le
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h1
    linarith

private theorem endOutput_of_dominates_V1 (hG : ConditionG (n + 2) g.c p)
    (hw : ∀ i, 0 < S.centre.w i) (P : ProjectedData g S) (heta : 0 < P.eta) {sc : P.ScaleData}
    (pr : P.ScalePair sc) (h : S.Dominates pr.V1) : EndOutput g S :=
  ⟨P.splitCentre P.cu P.constantCoeff_cu (P.om1 sc.Z1 sc.Xs) sc.om1_nonneg, Fin.cons P.be1 P.be,
    endOutput_dominates_of_equiv (P.V1_equiv hw heta pr).symm h,
    endOutput_lb P _ _ _ P.ubar_x_sub_cu.ge, P.outputBound_om1 hG heta sc⟩

private theorem endOutput_numbers {n' c1 cl κ B X Δ Za Zs mx q : ℝ} (hc1 : 0 < c1) (hcl : 0 < cl)
    (hκ : 0 < κ) (hB1 : 1 ≤ B) (hBk : B * κ * cl = 2 * n' * 2003 * c1) (hn' : 2 ≤ n')
    (hX : 0 ≤ X) (hXB : X * (10 ^ 5 * n' * B) ≤ mx) (hmx : mx ≤ 10 * Δ) (hΔ : 0 ≤ Δ)
    (hBq : B ≤ q) (hZs : Zs = 1000 * max X (Δ / q)) (hZa : Za ≤ Zs + Zs / 10) (hZa0 : 0 ≤ Za) :
    (n' - 1) * c1 * (Za + 3 * X) + κ / 6 * cl * (3 * X + 2 * Δ) ≤ κ * cl * Δ := by
  have hq : 0 < q := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h1 : B * X ≤ Δ / 10000 := by
    have := mul_nonneg (mul_nonneg hX hB0) (by linarith : (0 : ℝ) ≤ n' - 2)
    nlinarith
  have h2 : B * (Δ / q) ≤ Δ := by
    rw [mul_div_assoc', div_le_iff₀ hq]
    nlinarith
  have h3 : B * Zs ≤ 1000 * Δ := by
    rw [hZs]
    rcases le_total X (Δ / q) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  have h4 : B * (Za + 3 * X) ≤ 2003 * Δ := by
    have := mul_le_mul_of_nonneg_left hZa hB0
    nlinarith
  have hκc : 0 < κ * cl := mul_pos hκ hcl
  have h5 : 2 * n' * c1 * (Za + 3 * X) ≤ κ * cl * Δ := by
    have h6 := mul_le_mul_of_nonneg_left h4 hκc.le
    have e : κ * cl * (B * (Za + 3 * X)) = 2003 * (2 * n' * c1 * (Za + 3 * X)) := by
      rw [show κ * cl * (B * (Za + 3 * X)) = B * κ * cl * (Za + 3 * X) by ring, hBk]
      ring
    nlinarith
  have h7 : 3 * X ≤ Δ := by nlinarith
  have h8 : 0 ≤ c1 * (Za + 3 * X) := mul_nonneg hc1.le (by linarith)
  have h9 := mul_le_mul_of_nonneg_left h7 hκc.le
  nlinarith

theorem endOutput_of_eta_eq_zero [Fact p.Prime] (hG : ConditionG (n + 2) g.c p)
    {S₀ : Setting.{u} p (n + 2)} (D₀ : S₀.GenericChangeData S) (hw₀ : ∀ i, 0 < S₀.centre.w i)
    (P : ProjectedData g S) (heta : P.eta = 0) : EndOutput g S := by
  have hw : ∀ i, 0 < S.centre.w i :=
    Setting.BaseChange.weights_pos (⟨D₀.toBaseChangeData⟩ : S₀.BaseChange S) hw₀
  refine ⟨P.centreV P.eta.toNNReal P.cu P.constantCoeff_cu, Fin.cons P.be1 P.be,
    P.dominates_centreV_eta hw, endOutput_lb P _ _ _ P.ubar_x_sub_cu.ge, ?_⟩
  have ht : ((P.eta.toNNReal : ℝ≥0) : ℝ) = 0 := by simp [heta]
  refine endOutput_bound P _ rfl (fun i => add_nonneg (P.b_pos i).le (NNReal.coe_nonneg _))
    (fun i => by rw [ht, add_zero]; exact P.b_le i) (NNReal.coe_nonneg _) (fun i => le_rfl) ?_
  have hη : S.maxWeight - P.be1 = 0 := heta
  rw [ht, hη, gaugeKappa_succ (by omega : 1 ≤ n + 1)]
  have hΔ : 0 ≤ P.deltaLow := P.defect_nonneg
  have hc := g.pos (Fin.last (n + 1))
  have hκ := gaugeKappa_pos (n + 1)
  have := mul_nonneg (mul_nonneg hκ.le hc.le) hΔ
  nlinarith

theorem endOutput_of_lt_eta [Fact p.Prime] (hG : ConditionG (n + 2) g.c p)
    {S₀ : Setting.{u} p (n + 2)} (D₀ : S₀.GenericChangeData S) (hw₀ : ∀ i, 0 < S₀.centre.w i)
    (P : ProjectedData g S) (heta : 10 * P.deltaLow < P.eta) : EndOutput g S := by
  have hw : ∀ i, 0 < S.centre.w i :=
    Setting.BaseChange.weights_pos (⟨D₀.toBaseChangeData⟩ : S₀.BaseChange S) hw₀
  have hΔ : 0 ≤ P.deltaLow := P.defect_nonneg
  have hη : 0 < P.eta := by linarith
  obtain ⟨sc⟩ := P.exists_scaleData hη
  obtain ⟨hXB, hX, hZ1⟩ := endOutput_Xs_bound P hη sc
  have hmx : max P.eta P.deltaLow = P.eta := max_eq_left (by linarith)
  rw [hmx] at hXB hZ1
  have hηr : ((P.eta.toNNReal : ℝ≥0) : ℝ) = P.eta := Real.coe_toNNReal _ hη.le
  let pr : P.ScalePair sc :=
    ⟨P.eta.toNNReal, P.cu, P.constantCoeff_cu, P.dominates_centreV_eta hw,
      by rw [hηr]; linarith⟩
  by_cases hV1 : S.Dominates pr.V1
  · exact endOutput_of_dominates_V1 hG hw P hη pr hV1
  exfalso
  obtain ⟨c₁, hc₁, hu₁, -⟩ :=
    P.exists_trace_series hG hw hη pr (P.conditionBPrime_of_not_dominates hG D₀ hw₀ hη pr hV1)
  have h1 := hu₁.trans (endOutput_ubar_le_be1 P hc₁)
  have hbe1 := P.be1_nonneg
  have hη' : P.eta = S.maxWeight - P.be1 := rfl
  have h2 : P.eta ≤ 3 * sc.Xs + P.deltaLow := by
    rcases ENNReal.ofReal_le_ofReal_iff'.1 h1 with h | h <;> linarith
  have hB := endOutput_one_le_Bstar g
  have h3 : sc.Xs * (2 * 10 ^ 5) ≤ P.eta := by
    have := mul_nonneg (mul_nonneg hX.le (by linarith : (0 : ℝ) ≤
      gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) - 1)) (by positivity : (0 : ℝ) ≤ n)
    nlinarith
  linarith

theorem endOutput_of_eta_le [Fact p.Prime] (hG : ConditionG (n + 2) g.c p)
    {S₀ : Setting.{u} p (n + 2)} (D₀ : S₀.GenericChangeData S) (hw₀ : ∀ i, 0 < S₀.centre.w i)
    (P : ProjectedData g S) (heta : 0 < P.eta) (heta' : P.eta ≤ 10 * P.deltaLow) :
    EndOutput g S := by
  have hw : ∀ i, 0 < S.centre.w i :=
    Setting.BaseChange.weights_pos (⟨D₀.toBaseChangeData⟩ : S₀.BaseChange S) hw₀
  have hΔ : 0 ≤ P.deltaLow := P.defect_nonneg
  obtain ⟨sc⟩ := P.exists_scaleData heta
  obtain ⟨hXB, hX, hZ1⟩ := endOutput_Xs_bound P heta sc
  have hmx : max P.eta P.deltaLow ≤ 10 * P.deltaLow := max_le heta' (by linarith)
  have hB := endOutput_one_le_Bstar g
  have hBp : gaugeBstar (n + 2) (g.c 1 / g.c (Fin.last (n + 1))) ≤ (p : ℝ) :=
    ((conditionG_add_two n g.c p).1 hG).2.2
  obtain ⟨i₀, hi₀⟩ : ∃ i, P.b i = ⨅ j, P.b j := exists_eq_ciInf_of_finite
  have hbmin : 0 < ⨅ j, P.b j := hi₀ ▸ P.b_pos i₀
  have hR : 0 < S.maxWeight := (P.b_pos i₀).trans_le (P.b_le i₀)
  have hZs : 0 < gaugeC0 * max sc.Xs (P.deltaLow / p) := by
    unfold gaugeC0
    exact mul_pos (by norm_num) (lt_max_of_lt_left hX)
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min (min (gaugeC0 * max sc.Xs (P.deltaLow / p) / 10)
      (sc.Xs * (⨅ i, P.b i) / (4 * S.maxWeight))) (sc.Z1 / 100) := ⟨_, rfl⟩
  have hε₁ : ε₀ ≤ gaugeC0 * max sc.Xs (P.deltaLow / p) / 10 :=
    by rw [hε₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε₀ ≤ sc.Xs * (⨅ i, P.b i) / (4 * S.maxWeight) :=
    by rw [hε₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₃ : ε₀ ≤ sc.Z1 / 100 := by rw [hε₀]; exact min_le_right _ _
  have hεpos : 0 < ε₀ := by
    rw [hε₀]
    refine lt_min (lt_min (by positivity) (by positivity)) ?_
    have : 0 < max P.eta P.deltaLow := lt_max_of_lt_left heta
    linarith
  have hmem : ∀ (Z : ℝ≥0) (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0),
      S.Dominates (P.centreV Z c hc) → P.Z0 ≤ Z := fun Z c hc h =>
    csInf_le (OrderBot.bddBelow _) ⟨c, hc, h⟩
  have hηmem : P.eta.toNNReal ∈ {Z : ℝ≥0 | ∃ (c : MvPowerSeries (Fin (n + 1)) S.k)
      (hc : constantCoeff c = 0), S.Dominates (P.centreV Z c hc)} :=
    ⟨P.cu, P.constantCoeff_cu, P.dominates_centreV_eta hw⟩
  have hZ0η : (P.Z0 : ℝ) ≤ P.eta := by
    have := NNReal.coe_le_coe.2 (hmem _ _ _ (P.dominates_centreV_eta hw))
    rwa [Real.coe_toNNReal _ heta.le] at this
  have hlt : sInf {Z : ℝ≥0 | ∃ (c : MvPowerSeries (Fin (n + 1)) S.k)
      (hc : constantCoeff c = 0), S.Dominates (P.centreV Z c hc)} < P.Z0 + ε₀.toNNReal :=
    lt_add_of_pos_right _ (Real.toNNReal_pos.2 hεpos)
  obtain ⟨Za, ⟨c₀, hc₀, hdom⟩, hZalt⟩ := exists_lt_of_csInf_lt ⟨_, hηmem⟩ hlt
  have hZaZ0 : (P.Z0 : ℝ) ≤ Za := NNReal.coe_le_coe.2 (hmem _ _ _ hdom)
  have hZa' : (Za : ℝ) < P.Z0 + ε₀ := by
    have := NNReal.coe_lt_coe.2 hZalt
    rwa [NNReal.coe_add, Real.coe_toNNReal _ hεpos.le] at this
  have hZa50 : (Za : ℝ) ≤ sc.Z1 / 50 := by
    have : P.eta ≤ max P.eta P.deltaLow := le_max_left _ _
    linarith
  let pr : P.ScalePair sc := ⟨Za, c₀, hc₀, hdom, hZa50⟩
  by_cases hV1 : S.Dominates pr.V1
  · exact endOutput_of_dominates_V1 hG hw P heta pr hV1
  have hBP := P.conditionBPrime_of_not_dominates hG D₀ hw₀ heta pr hV1
  obtain ⟨c₁, hc₁, hu₁, hv₁⟩ := P.exists_trace_series hG hw heta pr hBP
  have hZ0s : (P.Z0 : ℝ) ≤ gaugeC0 * max sc.Xs (P.deltaLow / p) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc, hd⟩ := propositionZ hG hw P heta sc pr ε₀ hcon hεpos hε₁ hε₂ hZaZ0 hZa' hBP
    have h2 := NNReal.coe_le_coe.2 (hmem _ _ _ hd)
    rw [Real.coe_toNNReal'] at h2
    rcases le_max_iff.1 h2 with h | h <;> linarith
  have h3X : (0 : ℝ) ≤ 3 * sc.Xs := by linarith
  have hZ0s' : (P.Z0 : ℝ) ≤ 1000 * max sc.Xs (P.deltaLow / p) := hZ0s
  have hε₁' : ε₀ ≤ 1000 * max sc.Xs (P.deltaLow / p) / 10 := hε₁
  obtain ⟨Z', hZ'⟩ : ∃ Z' : ℝ≥0, Z' = Za + (3 * sc.Xs).toNNReal := ⟨_, rfl⟩
  have hZ'r : (Z' : ℝ) = Za + 3 * sc.Xs := by
    rw [hZ', NNReal.coe_add, Real.coe_toNNReal _ h3X]
  have hv₁' : ENNReal.ofReal S.maxWeight ≤ (P.vZ Z').value (c₁ - c₀) := by
    rw [hZ']
    refine endOutput_vZ_shift P Za _ (by rw [map_sub, hc₁, hc₀, sub_zero]) ?_
    rw [Real.coe_toNNReal _ h3X]
    exact hv₁
  have hZaZ' : Za ≤ Z' := by rw [hZ']; exact le_self_add
  have hdom' : S.Dominates (P.centreV Z' c₁ hc₁) :=
    endOutput_dominates_of_equiv (P.centreV_equiv_of_le hc₀ hc₁ hv₁')
      (P.dominates_centreV_mono hZaZ' c₀ hc₀ hdom)
  refine ⟨P.centreVCap Z' c₁ hc₁, Fin.cons (S.maxWeight - 3 * sc.Xs - P.deltaLow) P.be,
    P.dominates_centreVCap c₁ hc₁ hdom', endOutput_lb P hc₁ _ _ hu₁, ?_⟩
  refine endOutput_bound P _ rfl
    (fun i => le_min (add_nonneg (P.b_pos i).le (NNReal.coe_nonneg _)) P.maxWeight_nonneg)
    (fun i => min_le_right _ _) (NNReal.coe_nonneg _) (fun i => min_le_left _ _) ?_
  rw [hZ'r, gaugeKappa_succ (by omega : 1 ≤ n + 1)]
  have hnum := endOutput_numbers (n' := (n : ℝ) + 2) (c1 := g.c 1) (cl := g.c (Fin.last (n + 1)))
    (κ := gaugeKappa (n + 1)) (Za := (Za : ℝ)) (q := (p : ℝ)) (g.pos _) (g.pos _)
    (gaugeKappa_pos _) hB (endOutput_Bstar_kappa g) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    hX.le hXB hmx hΔ hBp rfl (by linarith) (NNReal.coe_nonneg _)
  have e1 : S.maxWeight - (S.maxWeight - 3 * sc.Xs - P.deltaLow) + P.deltaLow =
      3 * sc.Xs + 2 * P.deltaLow := by ring
  rw [e1]
  have e2 : (n : ℝ) + 2 - 1 = (n : ℝ) + 1 := by ring
  rw [e2] at hnum
  have e3 : gaugeKappa (n + 1) / 6 * g.c (Fin.last (n + 1)) * (3 * sc.Xs + 2 * P.deltaLow) =
      gaugeKappa (n + 1) / 6 * g.c (Fin.last (n + 1)) * (3 * sc.Xs + 2 * P.deltaLow) := rfl
  linarith

end ProjectedData

end LimitLemma

end LargeCharacteristic

end
