import LargeCharacteristic.Mixed.LogGerm.Polyhedron

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Density

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

private lemma logExposing_sum_smul (q ε : Fin s → ℝ) (t : ℝ) :
    ∑ j, q j * (t • ε) j = t * ∑ j, q j * ε j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma logExposing_tau_eq
    (hΩ : logOmega (e := e) x Y w =
      {ε | (∀ j, 0 ≤ ε j) ∧ ∀ q ∈ logGamma (e := e) x Y w, 1 ≤ ∑ j, q j * ε j})
    {ε : Fin s → ℝ} (hε : ∀ j, 0 ≤ ε j) {q₀ : Fin s → ℝ} (hq₀ : q₀ ∈ logGamma (e := e) x Y w)
    (hpos : 0 < ∑ j, q₀ j * ε j)
    (hmin : ∀ q ∈ logGamma (e := e) x Y w, ∑ j, q₀ j * ε j ≤ ∑ j, q j * ε j) :
    logTau D e x Y w ε = ENNReal.ofReal (∑ j, q₀ j * ε j) := by
  unfold logTau
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => ?_
    rw [hΩ, Set.mem_ofPred_eq] at hmem
    have h1 := hmem.2 q₀ hq₀
    rw [logExposing_sum_smul, le_inv_mul_iff₀ ht, mul_one] at h1
    exact ENNReal.ofReal_le_ofReal h1
  · refine le_iSup_of_le (∑ j, q₀ j * ε j) (le_iSup_of_le hpos (le_iSup_of_le ?_ le_rfl))
    rw [hΩ, Set.mem_ofPred_eq]
    refine ⟨fun j => ?_, fun q hq => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hpos.le) (hε j)
    · rw [logExposing_sum_smul, le_inv_mul_iff₀ hpos, mul_one]
      exact hmin q hq

private lemma logExposing_pos
    (hΩ : logOmega (e := e) x Y w =
      {ε | (∀ j, 0 ≤ ε j) ∧ ∀ q ∈ logGamma (e := e) x Y w, 1 ≤ ∑ j, q j * ε j})
    {q : Fin s → ℝ} (hq : q ∈ logGamma (e := e) x Y w) (hq0 : ∀ j, 0 ≤ q j)
    {ε : Fin s → ℝ} (hε : ∀ j, 0 < ε j) : 0 < ∑ j, q j * ε j := by
  have hq' := hq
  obtain ⟨N, nY, nE, hN, -, hnE, hτ, -⟩ := hq'
  have hex : ∃ t : ℝ, 0 < t ∧
      t⁻¹ • (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x Y w := by
    by_contra hno
    push Not at hno
    have h0 : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 0 := by
      unfold logTau
      exact le_antisymm
        (iSup_le fun t => iSup_le fun ht => iSup_le fun hmem => absurd hmem (hno t ht))
        zero_le
    rw [h0] at hτ
    exact zero_ne_one hτ
  obtain ⟨t, ht, hmem⟩ := hex
  rw [hΩ, Set.mem_ofPred_eq] at hmem
  have h1 := hmem.2 q hq
  rw [logExposing_sum_smul] at h1
  have hs : (∑ j, q j * ((nE j : ℝ) / N)) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hqj : 0 < q j := lt_of_le_of_ne (hq0 j) (Ne.symm (left_ne_zero_of_mul hj))
  calc 0 < q j * ε j := mul_pos hqj (hε j)
    _ ≤ ∑ i, q i * ε i :=
      Finset.single_le_sum (f := fun i => q i * ε i) (fun i _ => mul_nonneg (hq0 i) (hε i).le)
        (Finset.mem_univ j)

private lemma logExposing_finite {D₀ : ℕ} (hD₀ : 0 < D₀) (G : Set (Fin s → ℝ))
    (hD0 : ∀ q ∈ G, ∀ j, ∃ k : ℕ, q j = (k : ℝ) / D₀) {ε₀ : Fin s → ℝ} (hε₀ : ∀ j, 0 < ε₀ j)
    (B : ℝ) : {q | q ∈ G ∧ ∀ j, q j * ε₀ j ≤ B}.Finite := by
  refine (Set.Finite.pi (t := fun j => (fun k : ℕ => (k : ℝ) / D₀) '' Set.Iic ⌈B / ε₀ j * D₀⌉₊)
    fun j => (Set.finite_Iic _).image _).subset ?_
  rintro q ⟨hq, hB⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_image, Set.mem_Iic]
  intro j
  obtain ⟨k, hk⟩ := hD0 q hq j
  refine ⟨k, ?_, hk.symm⟩
  have hD : (0 : ℝ) < D₀ := by exact_mod_cast hD₀
  have h1 : (k : ℝ) / D₀ ≤ B / ε₀ j := by
    rw [le_div_iff₀ (hε₀ j), ← hk]
    exact hB j
  have h2 : (k : ℝ) ≤ B / ε₀ j * D₀ := by
    rwa [div_le_iff₀ hD] at h1
  exact_mod_cast h2.trans (Nat.le_ceil _)

open Polynomial in

private lemma logExposing_generic (T : Set (Fin s → ℝ)) (hT : T.Finite) (ε₀ : Fin s → ℝ)
    {η : ℚ} (hη : 0 < η) :
    ∃ t : ℚ, 0 < t ∧ t < η ∧ ∀ q ∈ T, ∀ q' ∈ T, q ≠ q' →
      ∑ j, q j * (ε₀ j + (t : ℝ) ^ ((j : ℕ) + 1)) ≠
        ∑ j, q' j * (ε₀ j + (t : ℝ) ^ ((j : ℕ) + 1)) := by
  let P : (Fin s → ℝ) → (Fin s → ℝ) → ℝ[X] := fun q q' =>
    C (∑ j, (q j - q' j) * ε₀ j) + ∑ j, C (q j - q' j) * X ^ ((j : ℕ) + 1)
  have heval : ∀ q q' (r : ℝ), (P q q').eval r =
      ∑ j, q j * (ε₀ j + r ^ ((j : ℕ) + 1)) - ∑ j, q' j * (ε₀ j + r ^ ((j : ℕ) + 1)) := by
    intro q q' r
    simp only [P, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hne : ∀ q q', q ≠ q' → P q q' ≠ 0 := by
    intro q q' hqq h0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hqq
    have hc := congrArg (fun p => p.coeff ((j : ℕ) + 1)) h0
    simp only [P, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [if_neg (by omega), zero_add, Finset.sum_eq_single j] at hc
    · rw [if_pos rfl] at hc
      exact hj (sub_eq_zero.mp hc)
    · intro i _ hij
      rw [if_neg]
      intro h
      exact hij (Fin.ext (by omega))
    · intro h
      exact absurd (Finset.mem_univ j) h
  let bad : Set ℝ := ⋃ q ∈ T, ⋃ q' ∈ T, {r | q ≠ q' ∧ (P q q').IsRoot r}
  have hbad : bad.Finite := by
    refine hT.biUnion fun q _ => hT.biUnion fun q' _ => ?_
    by_cases hqq : q = q'
    · simp [hqq]
    · exact (finite_setOfPred_isRoot (hne q q' hqq)).subset fun r hr => hr.2
  have hpre : ((fun t : ℚ => (t : ℝ)) ⁻¹' bad).Finite :=
    hbad.preimage Rat.cast_injective.injOn
  obtain ⟨t, ⟨ht0, htη⟩, htb⟩ := (Set.Ioo_infinite hη).exists_notMem_finite hpre
  refine ⟨t, ht0, htη, fun q hq q' hq' hqq heq => htb ?_⟩
  simp only [Set.mem_preimage, bad, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨q, hq, q', hq', hqq, ?_⟩
  show (P q q').eval (t : ℝ) = 0
  rw [heval, heq, sub_self]

private lemma logExposing_exposes {ε q : Fin s → ℝ} (hq : q ∈ logGamma (e := e) x Y w)
    (hpos : 0 < ∑ j, q j * ε j)
    (hlt : ∀ q' ∈ logGamma (e := e) x Y w, q' ≠ q → ∑ j, q j * ε j < ∑ j, q' j * ε j) :
    LogExposes (e := e) x Y w (fun j => ε j / ∑ i, q i * ε i) q := by
  refine ⟨hq, ?_, fun q' hq' hne => ?_⟩
  · simp only [mul_div_assoc']
    rw [← Finset.sum_div, div_self hpos.ne']
  · simp only [mul_div_assoc']
    rw [← Finset.sum_div, one_lt_div hpos]
    exact hlt q' hq' hne

theorem logExposing_dense (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    (hΓ : (logGamma (e := e) x Y w).Nonempty) {U : Set (Fin s → ℝ)} (hU : IsOpen U)
    (hUpos : ∀ ε ∈ U, ∀ j, 0 < ε j) (hne : U.Nonempty) :
    ∃ ε : Fin s → ℚ, (fun j => (ε j : ℝ)) ∈ U ∧ logTau D e x Y w (fun j => (ε j : ℝ)) ≠ ⊤ ∧
      ∃ q, IsLogVertex (e := e) x Y w q ∧ LogExposes (e := e) x Y w
        (fun j => (ε j : ℝ) / (logTau D e x Y w (fun j => (ε j : ℝ))).toReal) q := by
  have hH := logOmega_eq_halfspaces g hD hL
  have hΩ := hH.1
  have hq0 : ∀ q ∈ logGamma (e := e) x Y w, ∀ j, 0 ≤ q j := fun q hq j => by
    have hq' := hq
    obtain ⟨N, nY, nE, hN, hw, -⟩ := hq'
    obtain ⟨k, hk⟩ := hH.2.2.1 N hN (fun i => ⟨nY i, hw i⟩) q hq j
    rw [hk]
    positivity
  obtain ⟨q₁, hq₁⟩ := hΓ
  have hq₁' := hq₁
  obtain ⟨N₁, nY₁, -, hN₁, hw₁, -⟩ := hq₁'
  have hD0 := hH.2.2.1 N₁ hN₁ (fun i => ⟨nY₁ i, hw₁ i⟩)
  have hD₀ : 0 < (N₁ * logMu D e).factorial := Nat.factorial_pos _
  obtain ⟨ε', hε'U⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU ε' hε'U
  have hε'pos := hUpos ε' hε'U
  have hex : ∀ j, ∃ c : ℚ, ε' j < c ∧ (c : ℝ) < ε' j + r / 2 := fun j =>
    exists_rat_btwn (by linarith)
  choose ε₀ hε₀l hε₀u using hex
  have hε₀pos : ∀ j, (0 : ℝ) < ε₀ j := fun j => (hε'pos j).trans (hε₀l j)
  have hε₀Q : ∀ j, (0 : ℚ) < ε₀ j := fun j => by exact_mod_cast hε₀pos j
  obtain ⟨η, hη0, hη1⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (r / 2) by positivity)
  have hη0' : (0 : ℚ) < η := by exact_mod_cast hη0
  let B : ℝ := ∑ j, q₁ j * ((ε₀ j : ℝ) + 1)
  let T : Set (Fin s → ℝ) := {q | q ∈ logGamma (e := e) x Y w ∧ ∀ j, q j * (ε₀ j : ℝ) ≤ B}
  have hmemT : ∀ q, q ∈ T ↔ q ∈ logGamma (e := e) x Y w ∧ ∀ j, q j * (ε₀ j : ℝ) ≤ B :=
    fun q => Iff.rfl
  have hT : T.Finite := logExposing_finite hD₀ _ hD0 (ε₀ := fun j => (ε₀ j : ℝ)) hε₀pos B
  have hq₁T : q₁ ∈ T := by
    refine (hmemT q₁).mpr ⟨hq₁, fun j => ?_⟩
    calc q₁ j * (ε₀ j : ℝ) ≤ q₁ j * ((ε₀ j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (hq0 q₁ hq₁ j)
      _ ≤ B := Finset.single_le_sum (f := fun i => q₁ i * ((ε₀ i : ℝ) + 1))
          (fun i _ => mul_nonneg (hq0 q₁ hq₁ i) (by linarith [hε₀pos i])) (Finset.mem_univ j)
  obtain ⟨t, ht0, htη, hgen⟩ := logExposing_generic T hT (fun j => (ε₀ j : ℝ)) hη0'
  let εq : Fin s → ℚ := fun j => ε₀ j + t ^ ((j : ℕ) + 1)
  let εr : Fin s → ℝ := fun j => (ε₀ j : ℝ) + (t : ℝ) ^ ((j : ℕ) + 1)
  have hεr : ∀ j, εr j = (ε₀ j : ℝ) + (t : ℝ) ^ ((j : ℕ) + 1) := fun j => rfl
  have hcastj : ∀ j, ((εq j : ℚ) : ℝ) = εr j := fun j => by
    simp only [εq, εr, Rat.cast_add, Rat.cast_pow]
  have hcast : (fun j => ((εq j : ℚ) : ℝ)) = εr := funext hcastj
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have htη' : (t : ℝ) < η := by exact_mod_cast htη
  have ht1 : (t : ℝ) ≤ 1 := by linarith [min_le_left (1 : ℝ) (r / 2)]
  have htr : (t : ℝ) < r / 2 := by linarith [min_le_right (1 : ℝ) (r / 2)]
  have hpow_le : ∀ j : Fin s, (t : ℝ) ^ ((j : ℕ) + 1) ≤ t := fun j =>
    pow_le_of_le_one ht0'.le ht1 (by omega)
  have hpow_pos : ∀ j : Fin s, (0 : ℝ) < (t : ℝ) ^ ((j : ℕ) + 1) := fun j => pow_pos ht0' _
  have hεrpos : ∀ j, 0 < εr j := fun j => by
    rw [hεr]
    linarith [hε₀pos j, hpow_pos j]
  have hεrU : εr ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    rw [Real.dist_eq, abs_lt, hεr]
    have h1 := hε₀l j
    have h2 := hε₀u j
    have h3 := hpow_le j
    have h4 := hpow_pos j
    constructor <;> linarith
  have hεr_le : ∀ j, εr j ≤ (ε₀ j : ℝ) + 1 := fun j => by
    rw [hεr]
    linarith [hpow_le j]
  have hεr_ge : ∀ j, (ε₀ j : ℝ) ≤ εr j := fun j => by
    rw [hεr]
    linarith [hpow_pos j]
  obtain ⟨q₀, hq₀T, hmin⟩ := Set.exists_min_image T (fun q => ∑ j, q j * εr j) hT ⟨q₁, hq₁T⟩
  have hq₀Γ : q₀ ∈ logGamma (e := e) x Y w := ((hmemT q₀).mp hq₀T).1
  have hq₁B : ∑ j, q₁ j * εr j ≤ B :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hεr_le j) (hq0 q₁ hq₁ j)
  have hlt : ∀ q' ∈ logGamma (e := e) x Y w, q' ≠ q₀ →
      ∑ j, q₀ j * εr j < ∑ j, q' j * εr j := by
    intro q' hq' hne
    by_cases hq'T : q' ∈ T
    · refine lt_of_le_of_ne (hmin q' hq'T) ?_
      have h := hgen q₀ hq₀T q' hq'T (Ne.symm hne)
      simpa only [hεr] using h
    · have hj : ∃ j, B < q' j * (ε₀ j : ℝ) := by
        by_contra hc
        push Not at hc
        exact hq'T ((hmemT q').mpr ⟨hq', hc⟩)
      obtain ⟨j, hj⟩ := hj
      calc ∑ i, q₀ i * εr i ≤ ∑ i, q₁ i * εr i := hmin q₁ hq₁T
        _ ≤ B := hq₁B
        _ < q' j * (ε₀ j : ℝ) := hj
        _ ≤ q' j * εr j := mul_le_mul_of_nonneg_left (hεr_ge j) (hq0 q' hq' j)
        _ ≤ ∑ i, q' i * εr i := Finset.single_le_sum (f := fun i => q' i * εr i)
            (fun i _ => mul_nonneg (hq0 q' hq' i) (hεrpos i).le) (Finset.mem_univ j)
  have hm : 0 < ∑ j, q₀ j * εr j := logExposing_pos hΩ hq₀Γ (hq0 q₀ hq₀Γ) hεrpos
  have hτ : logTau D e x Y w εr = ENNReal.ofReal (∑ j, q₀ j * εr j) :=
    logExposing_tau_eq hΩ (fun j => (hεrpos j).le) hq₀Γ hm fun q hq => by
      by_cases h : q = q₀
      · rw [h]
      · exact (hlt q hq h).le
  have hexp := logExposing_exposes hq₀Γ hm hlt
  choose k hk using hD0 q₀ hq₀Γ
  let mq : ℚ := ∑ j, ((k j : ℚ) / ((N₁ * logMu D e).factorial : ℚ)) * εq j
  have hmq : (mq : ℝ) = ∑ j, q₀ j * εr j := by
    simp only [mq, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hk j, hcastj]
  have hmqpos : (0 : ℚ) < mq := by
    have h : (0 : ℝ) < mq := by rw [hmq]; exact hm
    exact_mod_cast h
  refine ⟨εq, ?_⟩
  rw [hcast, hτ, ENNReal.toReal_ofReal hm.le]
  refine ⟨hεrU, ENNReal.ofReal_ne_top, q₀, ⟨fun j => εq j / mq, fun j => ?_, ?_⟩, ?_⟩
  · exact div_pos (add_pos (hε₀Q j) (pow_pos ht0 _)) hmqpos
  · have hfun : (fun j => ((εq j / mq : ℚ) : ℝ)) = fun j => εr j / ∑ i, q₀ i * εr i := by
      funext j
      rw [Rat.cast_div, hcastj, hmq]
    show LogExposes (e := e) x Y w (fun j => ((εq j / mq : ℚ) : ℝ)) q₀
    rw [hfun]
    exact hexp
  · simp only [hcastj]
    exact hexp

theorem logOmega_eq_vertexHalfspaces (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) :
    logOmega (e := e) x Y w =
      {ε | (∀ j, 0 ≤ ε j) ∧ ∀ q, IsLogVertex (e := e) x Y w q → 1 ≤ ∑ j, q j * ε j} := by
  have hH := logOmega_eq_halfspaces g hD hL
  have hq0 : ∀ q ∈ logGamma (e := e) x Y w, ∀ j, 0 ≤ q j := fun q hq j => by
    have hq' := hq
    obtain ⟨N, nY, nE, hN, hw, -⟩ := hq'
    obtain ⟨k, hk⟩ := hH.2.2.1 N hN (fun i => ⟨nY i, hw i⟩) q hq j
    rw [hk]
    positivity
  rw [hH.1]
  ext ε
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hε, hq⟩
    exact ⟨hε, fun q hv => hq q hv.choose_spec.2.1⟩
  · rintro ⟨hε, hv⟩
    refine ⟨hε, fun q hq => ?_⟩
    by_contra hlt
    push Not at hlt
    let U : Set (Fin s → ℝ) := {z | (∀ j, ε j < z j) ∧ ∑ j, q j * z j < 1}
    have hUeq : U = (⋂ j, {z : Fin s → ℝ | ε j < z j}) ∩ {z | ∑ j, q j * z j < 1} := by
      ext z
      simp [U, Set.mem_iInter]
    have hUo : IsOpen U := by
      rw [hUeq]
      refine IsOpen.inter ?_ ?_
      · exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
      · exact isOpen_lt
          (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
          continuous_const
    have hUpos : ∀ z ∈ U, ∀ j, 0 < z j := fun z hz j => lt_of_le_of_lt (hε j) (hz.1 j)
    have hUne : U.Nonempty := by
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, q j := ⟨_, rfl⟩
      have hS0 : 0 ≤ S := by
        rw [hS]
        exact Finset.sum_nonneg fun j _ => hq0 q hq j
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - ∑ j, q j * ε j) / (S + 1) := ⟨_, rfl⟩
      have hδ0 : 0 < δ := by
        rw [hδ]
        exact div_pos (by linarith) (by linarith)
      have h1 : δ * (S + 1) = 1 - ∑ j, q j * ε j := by
        rw [hδ]
        exact div_mul_cancel₀ _ (by intro h; linarith)
      refine ⟨fun j => ε j + δ / 2, fun j => by show ε j < ε j + δ / 2; linarith, ?_⟩
      have h2 : ∑ j, q j * (ε j + δ / 2) = ∑ j, q j * ε j + δ / 2 * S := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      show ∑ j, q j * (ε j + δ / 2) < 1
      rw [h2]
      nlinarith [mul_nonneg hδ0.le hS0]
    obtain ⟨ε'', hU'', -, v, hvv, hexp⟩ := logExposing_dense g hD hL ⟨q, hq⟩ hUo hUpos hUne
    have hU1 : ∀ j, ε j < (ε'' j : ℝ) := hU''.1
    have hU2 : ∑ j, q j * (ε'' j : ℝ) < 1 := hU''.2
    obtain ⟨τr, hτr⟩ : ∃ τr, τr = (logTau D e x Y w fun j => (ε'' j : ℝ)).toReal := ⟨_, rfl⟩
    have hsum : ∀ c : Fin s → ℝ,
        ∑ j, c j * ((ε'' j : ℝ) / τr) = (∑ j, c j * (ε'' j : ℝ)) / τr := fun c => by
      simp only [mul_div_assoc']
      rw [Finset.sum_div]
    have hv1 : ∑ j, v j * ((ε'' j : ℝ) / τr) = 1 := by
      rw [hτr]
      exact hexp.2.1
    rw [hsum] at hv1
    have hτ0 : 0 ≤ τr := by
      rw [hτr]
      exact ENNReal.toReal_nonneg
    have hτpos : 0 < τr := by
      rcases hτ0.lt_or_eq with h | h
      · exact h
      · rw [← h, div_zero] at hv1
        exact absurd hv1 zero_ne_one
    have hq1 : τr ≤ ∑ j, q j * (ε'' j : ℝ) := by
      by_cases hqv : q = v
      · rw [hqv]
        rw [div_eq_one_iff_eq hτpos.ne'] at hv1
        exact hv1.ge
      · have h : 1 < ∑ j, q j * ((ε'' j : ℝ) / τr) := by
          rw [hτr]
          exact hexp.2.2 q hq hqv
        rw [hsum, one_lt_div hτpos] at h
        exact h.le
    rw [div_eq_one_iff_eq hτpos.ne'] at hv1
    have hvε := hv v hvv
    have hle : ∑ j, v j * ε j ≤ ∑ j, v j * (ε'' j : ℝ) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hU1 j).le (hq0 v hexp.1 j)
    linarith

end Density

end LargeCharacteristic.Mixed

end
