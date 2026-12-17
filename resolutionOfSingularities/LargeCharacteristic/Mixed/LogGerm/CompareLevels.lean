import LargeCharacteristic.Mixed.LogGerm.ConeDcLevels
import LargeCharacteristic.Mixed.LogGerm.ConeStratum

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem compareLevels_le_of_mem {D : Type*} [CommRing D] {s a a' : ℕ} {e : Fin s → D}
    {Y : Fin a → D} {Y' : Fin a' → D} {ω : Fin a → ℝ} {ω' : Fin a' → ℝ} {ε : Fin s → ℝ}
    (hY : ∀ j, Y' j ∈ valuativeLevel (Fin.append Y e) (Fin.append ω ε) (ω' j)) (r : ℝ) :
    valuativeLevel (Fin.append Y' e) (Fin.append ω' ε) r ≤
      valuativeLevel (Fin.append Y e) (Fin.append ω ε) r := by
  intro h hh v hv h0 ρ hρ hz
  refine hh v hv h0 ρ hρ fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact hY j v hv h0 ρ hρ hz
  | right j =>
    have := hz (Fin.natAdd a j)
    simpa only [Fin.append_right] using this

section Approx

variable {D : Type*} [CommRing D]

theorem compareLevels_level_mono {n : ℕ} {z : Fin n → D} {ω ω' : Fin n → ℝ}
    (h : ∀ i, ω i ≤ ω' i) (c : ℝ) : valuativeLevel z ω c ≤ valuativeLevel z ω' c := by
  intro y hy v hv h0 ρ hρ hz
  exact hy v hv h0 ρ hρ fun i =>
    le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right (h i) hρ)) (hz i)

theorem compareLevels_mem_of_forall_sup [IsLocalRing D] [IsNoetherianRing D] (J : Ideal D)
    {z : D} (h : ∀ K : ℕ, z ∈ J ⊔ IsLocalRing.maximalIdeal D ^ K) : z ∈ J := by
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := D) (M := D ⧸ J)
    (IsLocalRing.maximalIdeal D) (IsLocalRing.maximalIdeal.isMaximal D).ne_top
  have hmem : (Ideal.Quotient.mk J z : D ⧸ J) ∈
      (⨅ i : ℕ, (IsLocalRing.maximalIdeal D) ^ i • ⊤ : Submodule D (D ⧸ J)) := by
    refine (Submodule.mem_iInf _).2 fun K => ?_
    obtain ⟨j, hj, y, hy, hjy⟩ := Submodule.mem_sup.1 (h K)
    have hq : (Ideal.Quotient.mk J z : D ⧸ J) = y • (Ideal.Quotient.mk J 1 : D ⧸ J) := by
      rw [← hjy, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one]
    rw [hq]
    exact Submodule.smul_mem_smul hy Submodule.mem_top
  rw [hbot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((Submodule.mem_bot D).1 hmem)

end Approx

section ApproxLift

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

theorem compareLevels_omega_mono {ε ε' : Fin s → ℝ} (hε : ε ∈ logOmega (e := e) x Y w)
    (h : ∀ j, ε j ≤ ε' j) : ε' ∈ logOmega (e := e) x Y w :=
  ⟨fun j => (hε.1 j).trans (h j), fun i => compareLevels_level_mono (fun k => by
    induction k using Fin.addCases with
    | left j => simp
    | right j => simpa using h j) 1 (hε.2 i)⟩

theorem compareLevels_mem_of_rat (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {ε : Fin s → ℝ} (hε : ε ∈ logOmega (e := e) x Y w)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {z : D}
    (H : ∀ q : Fin s → ℚ, (∀ j, ε j < q j) →
      z ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ)) c) :
    z ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) c := by
  classical
  have := hD.isNoetherianRing
  rw [logLevel_eq_logFiltration g hD hL hε hc hc1]
  have hmax : ∀ y ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e,
      y ∈ IsLocalRing.maximalIdeal D := fun y hy => hL.1 ▸ Ideal.subset_span hy
  refine compareLevels_mem_of_forall_sup _ fun K => ?_
  have hev : ∀ᶠ ε' in nhds ε, ∀ t : (Fin m → Fin K) × (Fin a → Fin K) × (Fin s → Fin K),
      ∑ i, ((t.1 i : ℕ) : ℝ) + ∑ j, ((t.2.1 j : ℕ) : ℝ) * (w j : ℝ) +
          ∑ j, ((t.2.2 j : ℕ) : ℝ) * ε j < c →
        ∑ i, ((t.1 i : ℕ) : ℝ) + ∑ j, ((t.2.1 j : ℕ) : ℝ) * (w j : ℝ) +
          ∑ j, ((t.2.2 j : ℕ) : ℝ) * ε' j < c := by
    refine Filter.eventually_all.2 fun t => ?_
    by_cases hlt : ∑ i, ((t.1 i : ℕ) : ℝ) + ∑ j, ((t.2.1 j : ℕ) : ℝ) * (w j : ℝ) +
        ∑ j, ((t.2.2 j : ℕ) : ℝ) * ε j < c
    · have hcont : Continuous fun ε' : Fin s → ℝ => ∑ i, ((t.1 i : ℕ) : ℝ) +
          ∑ j, ((t.2.1 j : ℕ) : ℝ) * (w j : ℝ) + ∑ j, ((t.2.2 j : ℕ) : ℝ) * ε' j := by
        fun_prop
      exact (hcont.continuousAt.eventually_lt continuousAt_const hlt).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  choose q hq using fun j => exists_rat_btwn (show ε j < ε j + δ / 2 by linarith)
  have hdist : dist (fun j => (q j : ℝ)) ε < δ := (dist_pi_lt_iff hδ).2 fun j => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hq j).1, (hq j).2]
  have hP := hδP hdist
  have hqΩ : (fun j => (q j : ℝ)) ∈ logOmega (e := e) x Y w :=
    compareLevels_omega_mono hε fun j => (hq j).1.le
  have hz := H q fun j => (hq j).1
  rw [logLevel_eq_logFiltration g hD hL hqΩ hc hc1] at hz
  refine (show logFiltration (e := e) x Y w (fun j => (q j : ℝ)) c ≤
      logFiltration (e := e) x Y w ε c ⊔ IsLocalRing.maximalIdeal D ^ K from ?_) hz
  rw [logFiltration, Ideal.span_le]
  rintro _ ⟨α, β, γ, hW, rfl⟩
  have hpow : ∀ {y : D} {n : ℕ}, y ∈ IsLocalRing.maximalIdeal D → K ≤ n →
      y ^ n ∈ IsLocalRing.maximalIdeal D ^ K :=
    fun hy hn => Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hy _)
  have hdvd : ∀ {y t : D}, y ∣ t → y ∈ IsLocalRing.maximalIdeal D ^ K →
      t ∈ IsLocalRing.maximalIdeal D ^ K := fun ⟨c', hc'⟩ hy => hc' ▸ Ideal.mul_mem_right _ _ hy
  by_cases hsmall : (∀ i, α i < K) ∧ (∀ j, β j < K) ∧ (∀ j, γ j < K)
  · obtain ⟨hα, hβ, hγ⟩ := hsmall
    refine Ideal.mem_sup_left (Ideal.subset_span ⟨α, β, γ, ?_, rfl⟩)
    by_contra hlt
    push Not at hlt
    have := hP (fun i => ⟨α i, hα i⟩, fun j => ⟨β j, hβ j⟩, fun j => ⟨γ j, hγ j⟩) hlt
    simp only at this
    linarith
  · refine Ideal.mem_sup_right ?_
    simp only [not_and_or, not_forall, not_lt] at hsmall
    rcases hsmall with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · exact hdvd ((Finset.dvd_prod_of_mem (fun i => x i ^ α i) (Finset.mem_univ i)).trans
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (hpow (hmax _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))) hi)
    · exact hdvd ((Finset.dvd_prod_of_mem (fun j => Y j ^ β j) (Finset.mem_univ j)).trans
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)) (hpow (hmax _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))) hj)
    · exact hdvd ((Finset.dvd_prod_of_mem (fun j => e j ^ γ j) (Finset.mem_univ j)).trans
        (dvd_mul_left _ _)) (hpow (hmax _ (Or.inr ⟨j, rfl⟩)) hj)

end ApproxLift

section Stratum

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

def compareLevelsIdeal (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (c : ℝ) : Ideal D :=
  Ideal.span (Set.range x) ⊔
    Ideal.span {y | ∃ β : Fin a → ℕ, c ≤ ∑ j, (β j : ℝ) * (w j : ℝ) ∧ y = ∏ j, Y j ^ β j}

theorem compareLevels_dIdeal_stratum (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL : IsLogGermLift (e := e) g x Y u w)
    [Nontrivial (logStratum D e)] {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ClassDD.dIdeal (logStratum D e) g c =
      (compareLevelsIdeal x Y w c).map (logStratumMk D e) := by
  classical
  obtain ⟨_, hDD⟩ := logStratum_isClassDD hD
  obtain ⟨ι, Φ, F, -, -, hΦX, hΦ, hsurj, hF, hadm⟩ :=
    logStratumInv_exists_data hD hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.2
  have hred := logStratumInv_isReductionProjection hD hDD hL.2.2.1 hL.2.2.2.2 hΦ hΦX hsurj
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hD.prime_residueChar⟩
  have := logStratumInv_residue_charP hD
  obtain ⟨n, hn, hdn, -⟩ := hD.equidimensional
  have han : a + f + s = n := by
    have h := hL.2.1
    rw [hdn] at h
    exact_mod_cast h.symm
  have hdim : ringKrullDim (logStratum D e) < (Ng : WithBot ℕ∞) := by
    rw [logStratumInv_ringKrullDim hD hL.2.1, hNg]
    exact_mod_cast (show a + f < N₀ by omega)
  have hle : ENNReal.ofReal (g.psi (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))) ≤
      ClassDD.inv (logStratum D e) g := by
    rw [logStratumInv_psi_append g _ (fun j => by exact_mod_cast (hL.2.2.1 j).1.le) (by omega),
      hL.2.2.2.1]
    exact le_of_eq (dif_pos ‹_›)
  rw [ClassDD.dIdeal_eq_of_admissible hDD g hg hdim hred hsurj hF hadm hle hc hc1]
  simp only [Pi.zero_apply, map_zero, sub_zero]
  rw [compareLevelsIdeal, Ideal.map_sup, Ideal.map_span, Ideal.map_span, ← Set.range_comp]
  congr 1
  set W : Fin (a + f) → ℝ := Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)) with hW
  apply le_antisymm
  · rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have hprod : Φ (familyMonomial (Centre.standard W (logStratumInv_weights_nonneg hL.2.2.1)).Y b) =
        logStratumMk D e (∏ j, Y j ^ b (Fin.castAdd f j)) *
          ∏ i, logStratumMk D e (u i) ^ b (Fin.natAdd a i) := by
      simp only [familyMonomial, Centre.standard, map_prod, map_pow, hΦX]
      rw [Fin.prod_univ_add]
      simp
    rw [SetLike.mem_coe, hprod]
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ⟨fun j => b (Fin.castAdd f j), ?_, rfl⟩, rfl⟩)
    have hb' := hb
    simp only [Centre.standard, exponentWeight, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero] at hb'
    exact hb'
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
    let b : Fin (a + f) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.append β (fun _ => 0))
    have hb : ∀ k, b k = Fin.append β (fun _ : Fin f => 0) k := fun k => rfl
    have hmem := (Centre.standard W (logStratumInv_weights_nonneg hL.2.2.1)
      (k := ResidueField (logStratum D e))).familyMonomial_mem_ideal (b := b) (a := c) (by
        simp only [Centre.standard, exponentWeight, Fin.sum_univ_add, hb, hW, Fin.append_left,
          Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero, Nat.cast_zero]
        exact hβ)
    have hprod : Φ (familyMonomial (Centre.standard W (logStratumInv_weights_nonneg hL.2.2.1)).Y b) =
        logStratumMk D e (∏ j, Y j ^ β j) := by
      simp only [familyMonomial, Centre.standard, map_prod, map_pow, hΦX]
      rw [Fin.prod_univ_add]
      simp [hb]
    rw [SetLike.mem_coe, ← hprod]
    exact Ideal.mem_map_of_mem Φ hmem

theorem compareLevels_stratum_decomp (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL : IsLogGermLift (e := e) g x Y u w)
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') :
    (∀ i, ∃ y ∈ compareLevelsIdeal x Y w 1, x' i - y ∈ (Ideal.span (Set.range e)).radical) ∧
      ∀ j, ∃ y ∈ compareLevelsIdeal x Y w (w' j), Y' j - y ∈ (Ideal.span (Set.range e)).radical := by
  obtain ⟨_, -⟩ := logStratum_isClassDD hD
  have key : ∀ {c : ℝ}, 0 < c → c ≤ 1 → ∀ z ∈ compareLevelsIdeal x' Y' w' c,
      ∃ y ∈ compareLevelsIdeal x Y w c, z - y ∈ (Ideal.span (Set.range e)).radical := by
    intro c hc hc1 z hz
    have h1 : logStratumMk D e z ∈ (compareLevelsIdeal x Y w c).map (logStratumMk D e) := by
      rw [← compareLevels_dIdeal_stratum g hD hNg hg hL hc hc1,
        compareLevels_dIdeal_stratum g hD hNg hg hL' hc hc1]
      exact Ideal.mem_map_of_mem _ hz
    obtain ⟨y, hy, hyz⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
    exact ⟨y, hy, Ideal.Quotient.eq.1 hyz.symm⟩
  refine ⟨fun i => key one_pos le_rfl _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)),
    fun j => key (by exact_mod_cast (hL'.2.2.1 j).1) (by exact_mod_cast (hL'.2.2.1 j).2) _
      (Ideal.mem_sup_right (Ideal.subset_span ⟨Pi.single j 1, ?_, ?_⟩))⟩
  · rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  · rw [Finset.prod_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp

end Stratum

section Thresholds

variable {D : Type*} [CommRing D] {s m a : ℕ} {e : Fin s → D}

theorem compareLevels_thresholds (x : Fin m → D) (Y : Fin a → D) {w : Fin a → ℚ}
    (hw : ∀ j, 0 < w j) {q : Fin s → ℚ} (hq : ∀ j, 0 < q j) {c : ℚ} (hc1 : c ≤ 1) :
    ∃ Θ : Finset ℚ, ∀ t t' : ℝ, 0 < t → t ≤ t' → t' ≤ 1 → (∀ θ ∈ Θ, (θ : ℝ) < t ∨ t' ≤ θ) →
      logFiltration (e := e) x Y w (fun j => (q j : ℝ) / t) c ≤
        logFiltration (e := e) x Y w (fun j => (q j : ℝ) / t') c := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_gt (∑ j, 1 / (w j : ℝ))
  obtain ⟨C, hC⟩ := exists_nat_gt (∑ j, 1 / (q j : ℝ))
  have hBj : ∀ j, 1 / (w j : ℝ) < B := fun j => lt_of_le_of_lt
    (Finset.single_le_sum (f := fun j => 1 / (w j : ℝ)) (fun k _ => by
      have : (0 : ℝ) < w k := by exact_mod_cast hw k
      positivity) (Finset.mem_univ j)) hB
  have hCj : ∀ j, 1 / (q j : ℝ) < C := fun j => lt_of_le_of_lt
    (Finset.single_le_sum (f := fun j => 1 / (q j : ℝ)) (fun k _ => by
      have : (0 : ℝ) < q k := by exact_mod_cast hq k
      positivity) (Finset.mem_univ j)) hC
  refine ⟨Finset.univ.image (fun p : (Fin a → Fin B) × (Fin s → Fin C) =>
    (∑ j, ((p.2 j : ℕ) : ℚ) * q j) / (c - ∑ j, ((p.1 j : ℕ) : ℚ) * w j)), ?_⟩
  intro t t' ht htt' ht'1 hΘ
  have ht' : 0 < t' := lt_of_lt_of_le ht htt'
  rw [logFiltration, Ideal.span_le]
  rintro _ ⟨α, β, γ, hW, rfl⟩
  refine Ideal.subset_span ⟨α, β, γ, ?_, rfl⟩
  have hwR : ∀ j, (0 : ℝ) < w j := fun j => by exact_mod_cast hw j
  have hqR : ∀ j, (0 : ℝ) < q j := fun j => by exact_mod_cast hq j
  have hc1R : (c : ℝ) ≤ 1 := by exact_mod_cast hc1
  have hA : 0 ≤ ∑ i, (α i : ℝ) := Finset.sum_nonneg fun i _ => by positivity
  have hBw : 0 ≤ ∑ j, (β j : ℝ) * (w j : ℝ) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hwR j).le
  have hG : ∀ r : ℝ, 0 < r → 0 ≤ ∑ j, (γ j : ℝ) * ((q j : ℝ) / r) := fun r hr =>
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (div_pos (hqR j) hr).le

  by_cases hα : 1 ≤ ∑ i, (α i : ℝ)
  · linarith [hG t' ht']
  by_cases hβ : (c : ℝ) ≤ ∑ j, (β j : ℝ) * (w j : ℝ)
  · linarith [hG t' ht']
  push Not at hα hβ
  have hα0 : ∑ i, (α i : ℝ) = 0 := by
    have hαn : ∑ i, α i = 0 := by
      have : (∑ i, α i : ℕ) < 1 := by exact_mod_cast (show (∑ i, (α i : ℝ)) < 1 by
        rw [← Nat.cast_sum] at hα ⊢; exact hα)
      omega
    rw [← Nat.cast_sum, hαn, Nat.cast_zero]
  set dβ : ℝ := (c : ℝ) - ∑ j, (β j : ℝ) * (w j : ℝ) with hdβ
  have hdpos : 0 < dβ := by rw [hdβ]; linarith
  have hsum : ∀ r : ℝ, 0 < r → ∑ j, (γ j : ℝ) * ((q j : ℝ) / r) = (∑ j, (γ j : ℝ) * (q j : ℝ)) / r :=
    fun r _ => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring

  set T : ℝ := (∑ j, (γ j : ℝ) * (q j : ℝ)) / dβ with hT
  have hTt : t ≤ T := by
    rw [hT, le_div_iff₀ hdpos]
    have h1 := hW
    rw [hα0, zero_add, hsum t ht] at h1
    have h2 : dβ ≤ (∑ j, (γ j : ℝ) * (q j : ℝ)) / t := by rw [hdβ]; linarith
    rw [le_div_iff₀ ht] at h2
    linarith
  suffices hT' : t' ≤ T by
    rw [hα0, zero_add, hsum t' ht']
    rw [hT, le_div_iff₀ hdpos] at hT'
    have : dβ ≤ (∑ j, (γ j : ℝ) * (q j : ℝ)) / t' := by rw [le_div_iff₀ ht']; linarith
    rw [hdβ] at this
    linarith
  by_cases hT1 : 1 ≤ T
  · linarith
  push Not at hT1

  have hβB : ∀ j, β j < B := by
    intro j
    have h1 : (β j : ℝ) * (w j : ℝ) ≤ ∑ k, (β k : ℝ) * (w k : ℝ) :=
      Finset.single_le_sum (f := fun k => (β k : ℝ) * (w k : ℝ))
        (fun k _ => mul_nonneg (by positivity) (hwR k).le) (Finset.mem_univ j)
    have h2 : (β j : ℝ) < 1 / (w j : ℝ) := by
      rw [lt_div_iff₀ (hwR j)]; linarith
    exact_mod_cast h2.trans (hBj j)
  have hγC : ∀ j, γ j < C := by
    intro j
    have h0 : ∑ k, (γ k : ℝ) * (q k : ℝ) < dβ := by
      rw [hT, div_lt_one hdpos] at hT1; exact hT1
    have h1 : (γ j : ℝ) * (q j : ℝ) ≤ ∑ k, (γ k : ℝ) * (q k : ℝ) :=
      Finset.single_le_sum (f := fun k => (γ k : ℝ) * (q k : ℝ))
        (fun k _ => mul_nonneg (by positivity) (hqR k).le) (Finset.mem_univ j)
    have h2 : (γ j : ℝ) < 1 / (q j : ℝ) := by
      rw [lt_div_iff₀ (hqR j)]; linarith
    exact_mod_cast h2.trans (hCj j)
  have hmem := hΘ _ (Finset.mem_image_of_mem _ (Finset.mem_univ
    ((fun j => (⟨β j, hβB j⟩ : Fin B)), (fun j => (⟨γ j, hγC j⟩ : Fin C)))))
  have hval : (((∑ j, ((γ j : ℕ) : ℚ) * q j) / (c - ∑ j, ((β j : ℕ) : ℚ) * w j) : ℚ) : ℝ) = T := by
    rw [hT, hdβ]
    push_cast
    rfl
  simp only at hmem
  rw [hval] at hmem
  rcases hmem with h | h
  · linarith
  · exact h

theorem compareLevels_reach_one (P : ℝ → Prop)
    (hdown : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ 1 → P t₂ → P t₁)
    (hsome : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ P t₀) (Θ : Finset ℚ)
    (hconst : ∀ t t' : ℝ, 0 < t → t ≤ t' → t' ≤ 1 → (∀ θ ∈ Θ, (θ : ℝ) < t ∨ t' ≤ θ) → P t → P t')
    (hstep : ∀ ρ : ℚ, 0 < ρ → ρ < 1 → P ρ → ∃ t : ℝ, (ρ : ℝ) < t ∧ t ≤ 1 ∧ P t) : P 1 := by
  classical
  set Θ₁ : Finset ℚ := (insert 1 Θ).filter fun θ => 0 < θ ∧ θ ≤ 1 with hΘ₁
  have h1mem : (1 : ℚ) ∈ Θ₁ := by simp [hΘ₁]
  have hne : Θ₁.Nonempty := ⟨1, h1mem⟩
  have hΘ₁pos : ∀ θ ∈ Θ₁, 0 < θ ∧ θ ≤ 1 := fun θ hθ => (Finset.mem_filter.1 hθ).2
  have hΘsub : ∀ θ ∈ Θ, 0 < θ → θ ≤ 1 → θ ∈ Θ₁ := fun θ hθ h0 h1 =>
    Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hθ, h0, h1⟩

  obtain ⟨t₀, ht₀, ht₀1, hP₀⟩ := hsome
  set θm := Θ₁.min' hne with hθm
  have hθm := hΘ₁pos θm (Finset.min'_mem _ _)
  have hθmR : (0 : ℝ) < θm := by exact_mod_cast hθm.1
  have hPm : P θm := by
    have hmin : (0 : ℝ) < min t₀ θm := lt_min ht₀ hθmR
    refine hconst (min t₀ θm) θm hmin (min_le_right _ _) (by exact_mod_cast hθm.2) (fun θ hθ => ?_)
      (hdown _ t₀ hmin (min_le_left _ _) ht₀1 hP₀)
    by_cases h0 : 0 < θ
    · by_cases h1 : θ ≤ 1
      · right; exact_mod_cast Finset.min'_le _ _ (hΘsub θ hθ h0 h1)
      · right
        push Not at h1
        exact_mod_cast hθm.2.trans h1.le
    · left
      push Not at h0
      have : (θ : ℝ) ≤ 0 := by exact_mod_cast h0
      linarith

  set G := Θ₁.filter fun θ : ℚ => P (θ : ℝ) with hG
  have hGne : G.Nonempty := ⟨θm, Finset.mem_filter.2 ⟨Finset.min'_mem _ _, hPm⟩⟩
  set ρ := G.max' hGne with hρ
  have hρG := Finset.mem_filter.1 (Finset.max'_mem G hGne)
  have hρ01 := hΘ₁pos ρ hρG.1
  rcases eq_or_lt_of_le hρ01.2 with h | h
  · have := hρG.2
    rw [← hρ] at this
    rw [h] at this
    exact_mod_cast this
  exfalso
  obtain ⟨t, hρt, ht1, hPt⟩ := hstep ρ hρ01.1 h hρG.2
  set H := Θ₁.filter fun θ => ρ < θ with hH
  have hHne : H.Nonempty := ⟨1, Finset.mem_filter.2 ⟨h1mem, h⟩⟩
  set ρ' := H.min' hHne with hρ'
  have hρ'H := Finset.mem_filter.1 (Finset.min'_mem H hHne)
  have hρ'01 := hΘ₁pos ρ' hρ'H.1
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ01.1
  have hmin : (ρ : ℝ) < min t ρ' := lt_min hρt (by exact_mod_cast hρ'H.2)
  have hPρ' : P ρ' := by
    refine hconst (min t ρ') ρ' (hρR.trans hmin) (min_le_right _ _) (by exact_mod_cast hρ'01.2)
      (fun θ hθ => ?_) (hdown _ t (hρR.trans hmin) (min_le_left _ _) ht1 hPt)
    by_cases h0 : 0 < θ
    · by_cases h1 : θ ≤ 1
      · by_cases hθρ : ρ < θ
        · right; exact_mod_cast Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hΘsub θ hθ h0 h1, hθρ⟩)
        · left
          push Not at hθρ
          exact lt_of_le_of_lt (by exact_mod_cast hθρ) hmin
      · right
        push Not at h1
        exact_mod_cast hρ'01.2.trans h1.le
    · left
      push Not at h0
      have : (θ : ℝ) ≤ 0 := by exact_mod_cast h0
      linarith
  have hle : ρ' ≤ ρ := Finset.le_max' G ρ' (Finset.mem_filter.2 ⟨hρ'H.1, hPρ'⟩)
  exact absurd hρ'H.2 (not_lt.2 hle)

end Thresholds

section Assembly

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

theorem compareLevels_e_mem {ω : Fin a → ℝ} {ε : Fin s → ℝ} (j : Fin s) {c : ℝ} (hc : c ≤ ε j) :
    e j ∈ valuativeLevel (Fin.append Y e) (Fin.append ω ε) c := by
  intro v _ _ r hr hz
  have h := hz (Fin.natAdd a j)
  simp only [Fin.append_right] at h
  exact le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right hc hr)) h

theorem compareLevels_of_pow_mem {n : ℕ} {z : Fin n → D} {ω : Fin n → ℝ} {c : ℝ} {y : D} {k : ℕ}
    (hk : 0 < k) (h : y ^ k ∈ valuativeLevel z ω (k * c)) : y ∈ valuativeLevel z ω c := by
  intro v hv h0 r hr hz
  have h1 := h v hv h0 r hr hz
  rw [AddValuation.map_pow] at h1
  by_cases htop : v y = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 htop
    rw [← ht] at h1 ⊢
    rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at h1
    rw [WithTop.coe_le_coe]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    nlinarith

theorem compareLevels_ideal_le_filtration (ε : Fin s → ℝ) {c : ℝ} (hc1 : c ≤ 1) :
    compareLevelsIdeal x Y w c ≤ logFiltration (e := e) x Y w ε c := by
  classical
  refine sup_le ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Ideal.subset_span ⟨Pi.single i 1, 0, 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
      simp [hc1]
    · rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
      simp
  · rw [Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    exact Ideal.subset_span ⟨0, β, 0, by simpa using hβ, by simp⟩

end Assembly

section CompletionEquiv

variable {A : Type u} [CommRing A] {H : Type u} [CommRing H] [Algebra A H]
  (𝒜 : ℕ → Submodule A H) [GradedAlgebra 𝒜]
  {A' : Type u} [CommRing A'] {H' : Type u} [CommRing H'] [Algebra A' H']
  (𝒜' : ℕ → Submodule A' H') [GradedAlgebra 𝒜']

theorem compareLevels_decompose_map (φ : H →+* H') (hφ : ∀ a x, x ∈ 𝒜 a → φ x ∈ 𝒜' a)
    (x : H) (a : ℕ) :
    (DirectSum.decompose 𝒜' (φ x) a : H') = φ (DirectSum.decompose 𝒜 x a : H) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
  rw [map_sum]
  rw [show (DirectSum.decompose 𝒜' (∑ b ∈ (DirectSum.decompose 𝒜 x).support,
      φ (DirectSum.decompose 𝒜 x b : H)) a : H') =
      ∑ b ∈ (DirectSum.decompose 𝒜 x).support,
        (DirectSum.decompose 𝒜' (φ (DirectSum.decompose 𝒜 x b : H)) a : H') by
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]]
  rw [Finset.sum_eq_single a]
  · exact DirectSum.decompose_of_mem_same 𝒜' (hφ a _ (Submodule.coe_mem _))
  · intro b _ hb
    exact DirectSum.decompose_of_mem_ne 𝒜' (hφ b _ (Submodule.coe_mem _)) hb
  · intro ha
    rw [DFinsupp.notMem_support_iff.1 ha]
    simp

variable {𝒜 𝒜'}

def compareLevelsCompletionMap {B' : ℕ} (hB' : coneCompletion_Bound 𝒜' B') (φ : H →+* H')
    (hφ : ∀ a x, x ∈ 𝒜 a → φ x ∈ 𝒜' a) : coneCompletion 𝒜 →+* coneCompletion 𝒜' where
  toFun h := coneCompletion_ofComp hB' (fun a => φ (coneComponent 𝒜 a h))
    (fun a => hφ a _ (coneComponent_mem a h))
  map_one' := by
    refine coneComponent_ext_of_bound hB' fun a => ?_
    rw [coneComponent_ofComp, coneComponent_one, coneComponent_one, ← map_one φ,
      compareLevels_decompose_map 𝒜 𝒜' φ hφ]
  map_mul' h h' := by
    refine coneComponent_ext_of_bound hB' fun a => ?_
    rw [coneComponent_ofComp, coneComponent_mul, coneComponent_mul, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coneComponent_ofComp, coneComponent_ofComp, map_mul]
  map_zero' := by
    refine coneComponent_ext_of_bound hB' fun a => ?_
    rw [coneComponent_ofComp, coneComponent_zero, coneComponent_zero, map_zero]
  map_add' h h' := by
    refine coneComponent_ext_of_bound hB' fun a => ?_
    rw [coneComponent_ofComp, coneComponent_add, coneComponent_add, map_add,
      coneComponent_ofComp, coneComponent_ofComp]

theorem compareLevelsCompletionMap_component {B' : ℕ} (hB' : coneCompletion_Bound 𝒜' B')
    (φ : H →+* H') (hφ : ∀ a x, x ∈ 𝒜 a → φ x ∈ 𝒜' a) (a : ℕ) (h : coneCompletion 𝒜) :
    coneComponent 𝒜' a (compareLevelsCompletionMap hB' φ hφ h) = φ (coneComponent 𝒜 a h) :=
  coneComponent_ofComp hB' _ (fun a => hφ a _ (coneComponent_mem a h)) a

theorem compareLevels_completionEquiv {B B' : ℕ} (hB : coneCompletion_Bound 𝒜 B)
    (hB' : coneCompletion_Bound 𝒜' B') (φ : H ≃+* H') (hφ : ∀ a x, x ∈ 𝒜 a → φ x ∈ 𝒜' a)
    (hφ' : ∀ a x, x ∈ 𝒜' a → φ.symm x ∈ 𝒜 a) :
    ∃ Ψ : coneCompletion 𝒜 ≃+* coneCompletion 𝒜',
      ∀ x : H, Ψ (algebraMap H _ x) = algebraMap H' _ (φ x) := by
  have hφr : ∀ a x, x ∈ 𝒜 a → (φ : H →+* H') x ∈ 𝒜' a := hφ
  have hφr' : ∀ a x, x ∈ 𝒜' a → (φ.symm : H' →+* H) x ∈ 𝒜 a := hφ'
  refine ⟨RingEquiv.ofRingHom (compareLevelsCompletionMap hB' (φ : H →+* H') hφr)
    (compareLevelsCompletionMap hB (φ.symm : H' →+* H) hφr')
    (RingHom.ext fun h => coneComponent_ext_of_bound hB' fun a => ?_)
    (RingHom.ext fun h => coneComponent_ext_of_bound hB fun a => ?_), fun x => ?_⟩
  · rw [RingHom.comp_apply, RingHom.id_apply, compareLevelsCompletionMap_component,
      compareLevelsCompletionMap_component]
    exact φ.apply_symm_apply _
  · rw [RingHom.comp_apply, RingHom.id_apply, compareLevelsCompletionMap_component,
      compareLevelsCompletionMap_component]
    exact φ.symm_apply_apply _
  · refine coneComponent_ext_of_bound hB' fun a => ?_
    show coneComponent 𝒜' a (compareLevelsCompletionMap hB' (φ : H →+* H') hφr _) = _
    rw [compareLevelsCompletionMap_component, coneComponent_algebraMap, coneComponent_algebraMap]
    exact (compareLevels_decompose_map 𝒜 𝒜' (φ : H →+* H') hφr x a).symm

end CompletionEquiv

section Vertex

variable {D : Type u} [CommRing D] {s : ℕ} {e : Fin s → D}

theorem compareLevels_single_mem {m a : ℕ} {x : Fin m → D} {Y : Fin a → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} {w : Fin a → ℚ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (k : ℕ) {h : D}
    (hh : h ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((k : ℝ) / N)) :
    (AddMonoidAlgebra.single (fun _ : Fin 1 => -(k : ℤ)) h : Laurent D 1) ∈
      logVertexAlgebra x Y e N nY nE := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hwR : ∀ j, (w j : ℝ) = (nY j : ℝ) / N := fun j => by rw [hw j]; push_cast; rfl
  induction hh using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨α, β, γ, hr, rfl⟩ := hP
    set W : ℕ := N * ∑ i, α i + ∑ j, β j * nY j + ∑ j, γ j * nE j with hW
    have hWR : ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) =
        (W : ℝ) / N := by
      rw [hW, eq_div_iff hN'.ne']
      push_cast
      simp only [hwR, add_mul, Finset.sum_mul]
      have e1 : ∀ j, (β j : ℝ) * ((nY j : ℝ) / N) * N = (β j : ℝ) * (nY j : ℝ) := fun j => by
        field_simp
      have e2 : ∀ j, (γ j : ℝ) * ((nE j : ℝ) / N) * N = (γ j : ℝ) * (nE j : ℝ) := fun j => by
        field_simp
      simp only [e1, e2]
      rw [Finset.mul_sum]
      simp only [mul_comm ((N : ℕ) : ℝ) _]
    have hkW : k ≤ W := by
      have h1 : (k : ℝ) / N ≤ (W : ℝ) / N := hWR ▸ hr
      exact_mod_cast (div_le_div_iff_of_pos_right hN').1 h1
    have hX : ∀ i, (logVertexX x Y e N nY nE i : Laurent D 1) =
        AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) := fun i => rfl
    have hY : ∀ j, (logVertexY x Y e N nY nE j : Laurent D 1) =
        AddMonoidAlgebra.single (fun _ => -(nY j : ℤ)) (Y j) := fun j => rfl
    have hE : ∀ j, (logVertexE x Y e N nY nE j : Laurent D 1) =
        AddMonoidAlgebra.single (fun _ => -(nE j : ℤ)) (e j) := fun j => rfl
    have hT : (logVertexT x Y e N nY nE : Laurent D 1) =
        AddMonoidAlgebra.single (Pi.single 0 1) 1 := rfl
    have heq : (AddMonoidAlgebra.single (fun _ : Fin 1 => -(k : ℤ))
        ((∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j) : Laurent D 1) =
        (∏ i, (logVertexX x Y e N nY nE i : Laurent D 1) ^ α i) *
          (∏ j, (logVertexY x Y e N nY nE j : Laurent D 1) ^ β j) *
          (∏ j, (logVertexE x Y e N nY nE j : Laurent D 1) ^ γ j) *
          (logVertexT x Y e N nY nE : Laurent D 1) ^ (W - k) := by
      simp only [hX, hY, hE, hT, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
        AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      funext t
      have ht : t = 0 := Subsingleton.elim _ _
      subst ht
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
      simp only [nsmul_eq_mul, mul_one, mul_neg, Finset.sum_neg_distrib]
      have hWk : ((W - k : ℕ) : ℤ) = (W : ℤ) - k := Nat.cast_sub hkW
      rw [hWk, hW]
      push_cast
      rw [Finset.mul_sum]
      simp only [mul_comm (N : ℤ)]
      ring
    rw [heq]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_)
      (Subalgebra.pow_mem _ (logVertexT x Y e N nY nE).2 _)
    · exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (logVertexX x Y e N nY nE i).2 _
    · exact Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (logVertexY x Y e N nY nE j).2 _
    · exact Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (logVertexE x Y e N nY nE j).2 _
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [AddMonoidAlgebra.single_add]; exact add_mem h1 h2
  | smul c h' _ ih =>
    rw [← AddMonoidAlgebra.smul_single]
    exact Subalgebra.smul_mem _ ih c

theorem compareLevels_vertex_le {m a m' a' : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {x' : Fin m' → D} {Y' : Fin a' → D} {N : ℕ} {nY : Fin a → ℕ} {nY' : Fin a' → ℕ}
    {nE : Fin s → ℕ} {w : Fin a → ℚ} {w' : Fin a' → ℚ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (hw' : ∀ j, w' j = (nY' j : ℚ) / N)
    (hF : ∀ r : ℝ, logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) r ≤
      logFiltration (e := e) x' Y' w' (fun j => (nE j : ℝ) / N) r) :
    logVertexAlgebra x Y e N nY nE ≤ logVertexAlgebra x' Y' e N nY' nE := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    exact (logVertexT x' Y' e N nY' nE).2
  · have h1 : x i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((N : ℝ) / N) := by
      rw [div_self hN'.ne']
      refine Ideal.subset_span ⟨Pi.single i 1, 0, 0, ?_, ?_⟩
      · rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
        simp
      · rw [Finset.prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
        simp
    exact compareLevels_single_mem hN hw' N (hF _ h1)
  · have h1 : Y j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((nY j : ℝ) / N) := by
      refine Ideal.subset_span ⟨0, Pi.single j 1, 0, ?_, ?_⟩
      · rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
        simp [hw j]
      · rw [Finset.prod_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
        simp
    exact compareLevels_single_mem hN hw' (nY j) (hF _ h1)
  · exact (logVertexE x' Y' e N nY' nE j).2

end Vertex

section GrEquiv

variable {D : Type u} [CommRing D] {s : ℕ} {e : Fin s → D}

theorem compareLevels_grRedEquiv {m a m' a' : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {x' : Fin m' → D} {Y' : Fin a' → D} {N : ℕ} {nY : Fin a → ℕ} {nY' : Fin a' → ℕ}
    {nE : Fin s → ℕ} (h : logVertexAlgebra x Y e N nY nE = logVertexAlgebra x' Y' e N nY' nE) :
    ∃ φ : logGrRed x Y e N nY nE ≃ₐ[D] logGrRed x' Y' e N nY' nE,
      ∀ (b : logVertexAlgebra x Y e N nY nE) (b' : logVertexAlgebra x' Y' e N nY' nE),
        (b : Laurent D 1) = b' →
          φ (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b)) =
            logGrRedMk x' Y' e N nY' nE (Ideal.Quotient.mk _ b') := by
  let φ₀ := Subalgebra.equivOfEq _ _ h
  have hT : Ideal.span {logVertexT x' Y' e N nY' nE} =
      Ideal.map (φ₀ : logVertexAlgebra x Y e N nY nE →+* logVertexAlgebra x' Y' e N nY' nE)
        (Ideal.span {logVertexT x Y e N nY nE}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let φ₁ : logGr x Y e N nY nE ≃ₐ[D] logGr x' Y' e N nY' nE :=
    Ideal.quotientEquivAlg _ _ φ₀ hT
  have hnil : nilradical (logGr x' Y' e N nY' nE) =
      Ideal.map (φ₁ : logGr x Y e N nY nE →+* logGr x' Y' e N nY' nE)
        (nilradical (logGr x Y e N nY nE)) := by
    ext y
    constructor
    · intro hy
      have hy' : φ₁.symm y ∈ nilradical (logGr x Y e N nY nE) :=
        mem_nilradical.2 ((mem_nilradical.1 hy).map
          (φ₁.symm : logGr x' Y' e N nY' nE →+* logGr x Y e N nY nE))
      have := Ideal.mem_map_of_mem (φ₁ : logGr x Y e N nY nE →+* logGr x' Y' e N nY' nE) hy'
      rwa [RingHom.coe_coe, AlgEquiv.apply_symm_apply] at this
    · intro hy
      refine (Ideal.map_le_iff_le_comap.2 (fun z hz => ?_)) hy
      exact mem_nilradical.2 ((mem_nilradical.1 hz).map
        (φ₁ : logGr x Y e N nY nE →+* logGr x' Y' e N nY' nE))
  refine ⟨Ideal.quotientEquivAlg _ _ φ₁ hnil, fun b b' hbb' => ?_⟩
  have hb : φ₀ b = b' := Subtype.ext hbb'
  rw [← hb]
  rfl

theorem compareLevels_grRedEquiv_grading {m a m' a' : ℕ} {x : Fin m → D} {Y : Fin a → D}
    {x' : Fin m' → D} {Y' : Fin a' → D} {N : ℕ} {nY : Fin a → ℕ} {nY' : Fin a' → ℕ}
    {nE : Fin s → ℕ} (φ : logGrRed x Y e N nY nE ≃ₐ[D] logGrRed x' Y' e N nY' nE)
    (hφ : ∀ (b : logVertexAlgebra x Y e N nY nE) (b' : logVertexAlgebra x' Y' e N nY' nE),
      (b : Laurent D 1) = b' →
        φ (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b)) =
          logGrRedMk x' Y' e N nY' nE (Ideal.Quotient.mk _ b'))
    (hle : logVertexAlgebra x Y e N nY nE ≤ logVertexAlgebra x' Y' e N nY' nE) (k : ℕ)
    (z : logGrRed x Y e N nY nE) (hz : z ∈ logGrRedGrading x Y e N nY nE k) :
    φ z ∈ logGrRedGrading x' Y' e N nY' nE k := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, b, hb, rfl⟩ := hz
    rw [hφ b ⟨b, hle b.2⟩ rfl]
    exact Submodule.subset_span ⟨c, ⟨b, hle b.2⟩, hb, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add z z' _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r z _ ih =>
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h1 : (Ideal.Quotient.mk _ d : logConeBase x Y e N nY nE) • z =
        algebraMap D (logGrRed x Y e N nY nE) d * z := rfl
    have h2 : algebraMap D (logGrRed x' Y' e N nY' nE) d * φ z =
        (Ideal.Quotient.mk _ d : logConeBase x' Y' e N nY' nE) • φ z := rfl
    rw [h1, map_mul, AlgEquiv.commutes, h2]
    exact Submodule.smul_mem _ _ ih

end GrEquiv

section Component

theorem compareLevels_component_mem {A H : Type u} [CommRing A] [CommRing H] [Algebra A H]
    (𝒜 : ℕ → Submodule A H) [GradedAlgebra 𝒜] (G' : Subring H) (h0 : ∀ z ∈ 𝒜 0, z ∈ G')
    (S : Set H) (k : ℕ) (hS : ∀ s ∈ S, ∃ d, k ≤ d ∧ s ∈ 𝒜 d ∧ (d = k → s ∈ G')) {z : H}
    (hz : z ∈ Ideal.span S) :
    (∀ i < k, (DirectSum.decompose 𝒜 z i : H) = 0) ∧ (DirectSum.decompose 𝒜 z k : H) ∈ G' := by
  classical
  have hmul : ∀ (r y : H) (i : ℕ), (DirectSum.decompose 𝒜 (r * y) i : H) =
      ∑ b ∈ Finset.range (i + 1),
        (DirectSum.decompose 𝒜 r b : H) * (DirectSum.decompose 𝒜 y (i - b) : H) := by
    intro r y i
    rw [← coneComponent_algebraMap, map_mul, coneComponent_mul]
    simp only [coneComponent_algebraMap]
  induction hz using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨d, hkd, hsd, hsG⟩ := hS s hs
    refine ⟨fun i hi => DirectSum.decompose_of_mem_ne 𝒜 hsd (by omega), ?_⟩
    by_cases hdk : d = k
    · subst hdk
      rw [DirectSum.decompose_of_mem_same 𝒜 hsd]
      exact hsG rfl
    · rw [DirectSum.decompose_of_mem_ne 𝒜 hsd hdk]
      exact G'.zero_mem
  | zero => simp [G'.zero_mem]
  | add y y' _ _ h1 h2 =>
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, h1.1 i hi, h2.1 i hi,
        add_zero]
    · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact G'.add_mem h1.2 h2.2
  | smul r y _ ih =>
    rw [smul_eq_mul]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hmul]
      exact Finset.sum_eq_zero fun b hb => by rw [ih.1 (i - b) (by omega), mul_zero]
    · rw [hmul, Finset.sum_eq_single 0]
      · rw [Nat.sub_zero]
        exact G'.mul_mem (h0 _ (Submodule.coe_mem _)) ih.2
      · intro b hb hb0
        have := Finset.mem_range.1 hb
        rw [ih.1 (k - b) (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos k)) h

end Component

section SettingFacts

theorem compareLevels_common_den {k : ℕ} (q : Fin k → ℚ) (hq : ∀ j, 0 ≤ q j) (M : ℕ)
    (hM : 0 < M) (hdvd : ∀ j, (q j).den ∣ M) : ∃ n : Fin k → ℕ, ∀ j, q j = (n j : ℚ) / M := by
  refine ⟨fun j => (q j).num.toNat * (M / (q j).den), fun j => ?_⟩
  obtain ⟨c, hc⟩ := hdvd j
  have hden : 0 < (q j).den := (q j).den_pos
  have hc' : M / (q j).den = c := by rw [hc, Nat.mul_div_cancel_left _ hden]
  have hc0 : (c : ℚ) ≠ 0 := by
    have : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
    exact_mod_cast this
  have hnum : (((q j).num.toNat : ℕ) : ℚ) = ((q j).num : ℚ) := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.2 (hq j))
    exact_mod_cast this
  show q j = (((q j).num.toNat * (M / (q j).den) : ℕ) : ℚ) / M
  rw [hc', Nat.cast_mul, hnum]
  conv_rhs => rw [hc]
  rw [Nat.cast_mul, mul_div_mul_right _ _ hc0]
  exact (Rat.num_div_den (q j)).symm

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

theorem compareLevels_setting (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hN : 0 < N) (hwN : ∀ j, w j = (nY j : ℚ) / N)
    (hpos : ∀ j, 0 < nE j) (hmem : (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x Y w) :
    IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hweights : Fin.append (fun j => (nY j : ℝ)) (fun j => (nE j : ℝ)) =
      (N : ℝ) • Fin.append (fun j => ((w j : ℚ) : ℝ)) (fun j => (nE j : ℝ) / N) := by
    funext l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hwN j, Rat.cast_div,
        Rat.cast_natCast]
      field_simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
      field_simp
  exact
    { germ := hD
      preLift := hL.isLogPreLift g hD
      N_pos := hN
      nY_pos := fun j => by
        have h := (hL.2.2.1 j).1
        rw [hwN j] at h
        have hNq : (0 : ℚ) < N := by exact_mod_cast hN
        exact_mod_cast (div_pos_iff_of_pos_right hNq).1 h
      mem := fun i => by
        rw [hweights, valuativeLevel_smul_weights _ _ _ hNR, div_self hNR.ne']
        exact hmem.2 i
      allowed := by
        rcases hD.vertical with hp | ⟨hs, -⟩
        · exact Or.inr hp
        · exact Or.inl ⟨⟨0, hs⟩, hpos _⟩
      lift := hL
      w_eq := hwN }

end SettingFacts

section ConeFacts

variable {D : Type u} [CommRing D] {s m a : ℕ} {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem compareLevels_x_mem_grading (i : Fin m) :
    logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ∈ logGrRedGrading x Y e N nY nE N :=
  Submodule.subset_span ⟨x i, logVertexX x Y e N nY nE i, rfl, rfl⟩

theorem compareLevels_Y_mem_grading (j : Fin a) :
    logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ∈
      logGrRedGrading x Y e N nY nE (nY j) :=
  Submodule.subset_span ⟨Y j, logVertexY x Y e N nY nE j, rfl, rfl⟩

theorem compareLevels_grading_zero_le {z : logGrRed x Y e N nY nE}
    (hz : z ∈ logGrRedGrading x Y e N nY nE 0) : z ∈ logGrRedSub x Y e N nY nE := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, b, hb, rfl⟩ := hz
    have hb' : b = algebraMap D (logVertexAlgebra x Y e N nY nE) c := by
      apply Subtype.ext
      rw [hb]
      show AddMonoidAlgebra.single _ c = algebraMap D (Laurent D 1) c
      rw [AddMonoidAlgebra.coe_algebraMap]
      simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_zero,
        neg_zero]
      rfl
    rw [hb', Ideal.Quotient.mk_algebraMap]
    exact Subalgebra.algebraMap_mem _ c
  | zero => exact Subalgebra.zero_mem _
  | add z z' _ _ h1 h2 => exact Subalgebra.add_mem _ h1 h2
  | smul r z _ ih =>
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h1 : (Ideal.Quotient.mk _ d : logConeBase x Y e N nY nE) • z =
        algebraMap D (logGrRed x Y e N nY nE) d * z := rfl
    rw [h1]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ d) ih

variable (x Y e N nY nE) in

theorem compareLevels_T_zero :
    logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexT x Y e N nY nE)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]

theorem compareLevels_class_mem {w : Fin a → ℚ} (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N)
    {c : ℝ} {k : ℕ} (hk : (k : ℝ) = N * c) (hkN : k ≤ N) {y : D}
    (hy : y ∈ compareLevelsIdeal x Y w c) (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) y) :
    logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) ∈ logGrRedLevelIdeal x Y e N nY nE w c := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  suffices H : ∃ b' : logVertexAlgebra x Y e N nY nE,
      (b' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) y ∧
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b') ∈ logGrRedLevelIdeal x Y e N nY nE w c by
    obtain ⟨b', hb', hmem⟩ := H
    have : b = b' := Subtype.ext (hb.trans hb'.symm)
    rw [this]
    exact hmem
  have hT : (logVertexT x Y e N nY nE : Laurent D 1) = AddMonoidAlgebra.single (Pi.single 0 1) 1 :=
    rfl

  have hzero : ∃ b' : logVertexAlgebra x Y e N nY nE,
      (b' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) (0 : D) ∧
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b') ∈ logGrRedLevelIdeal x Y e N nY nE w c :=
    ⟨0, by simp, by simp⟩
  have hadd : ∀ y₁ y₂ : D, (∃ b' : logVertexAlgebra x Y e N nY nE,
      (b' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) y₁ ∧
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b') ∈ logGrRedLevelIdeal x Y e N nY nE w c) →
      (∃ b' : logVertexAlgebra x Y e N nY nE,
      (b' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) y₂ ∧
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b') ∈ logGrRedLevelIdeal x Y e N nY nE w c) →
      ∃ b' : logVertexAlgebra x Y e N nY nE,
      (b' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) (y₁ + y₂) ∧
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b') ∈ logGrRedLevelIdeal x Y e N nY nE w c := by
    rintro y₁ y₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
    refine ⟨b₁ + b₂, ?_, ?_⟩
    · rw [Subalgebra.coe_add, hb₁, hb₂, AddMonoidAlgebra.single_add]
    · rw [RingHom.map_add, RingHom.map_add]; exact Ideal.add_mem _ h₁ h₂
  have hsmul : ∀ (d y₁ : D), (∃ b' : logVertexAlgebra x Y e N nY nE,
      (b' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) y₁ ∧
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b') ∈ logGrRedLevelIdeal x Y e N nY nE w c) →
      ∃ b' : logVertexAlgebra x Y e N nY nE,
      (b' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) (d • y₁) ∧
        logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b') ∈ logGrRedLevelIdeal x Y e N nY nE w c := by
    rintro d y₁ ⟨b₁, hb₁, h₁⟩
    refine ⟨d • b₁, ?_, ?_⟩
    · rw [Subalgebra.coe_smul, hb₁, AddMonoidAlgebra.smul_single]
    · rw [Algebra.smul_def, map_mul, map_mul]; exact Ideal.mul_mem_left _ _ h₁
  clear hb b
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
  clear hy
  refine hadd y₁ y₂ ?_ ?_
  · induction hy₁ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      refine ⟨logVertexX x Y e N nY nE i * logVertexT x Y e N nY nE ^ (N - k), ?_, ?_⟩
      · rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hT]
        show AddMonoidAlgebra.single _ (x i) * _ = _
        rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
        congr 1
        funext t
        have ht : t = 0 := Subsingleton.elim _ _
        subst ht
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
        simp only [nsmul_eq_mul, mul_one, Nat.cast_sub hkN]
        ring
      · rw [map_mul, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    | zero => exact hzero
    | add y₁ y₂ _ _ h₁ h₂ => exact hadd y₁ y₂ h₁ h₂
    | smul d y₁ _ h₁ => exact hsmul d y₁ h₁
  · induction hy₂ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨β, hβ, rfl⟩ := hz
      set d : ℕ := ∑ j, β j * nY j with hd
      have hkd : k ≤ d := by
        have h1 : (k : ℝ) ≤ d := by
          rw [hk, hd]
          push_cast
          have : ∑ j, (β j : ℝ) * (w j : ℝ) = (∑ j, (β j : ℝ) * (nY j : ℝ)) / N := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hw j]; push_cast; ring
          rw [this, le_div_iff₀ hN'] at hβ
          linarith
        exact_mod_cast h1
      refine ⟨(∏ j, logVertexY x Y e N nY nE j ^ β j) * logVertexT x Y e N nY nE ^ (d - k), ?_, ?_⟩
      · rw [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd, hT]
        have hY : ∀ j, (logVertexY x Y e N nY nE j : Laurent D 1) =
            AddMonoidAlgebra.single (fun _ => -(nY j : ℤ)) (Y j) := fun j => rfl
        simp only [Subalgebra.coe_pow, hY, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
          AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
        congr 1
        funext t
        have ht : t = 0 := Subsingleton.elim _ _
        subst ht
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
        have hkd' : k ≤ ∑ j, β j * nY j := hkd
        simp only [nsmul_eq_mul, mul_one, mul_neg, Finset.sum_neg_distrib, hd]
        rw [Nat.cast_sub hkd']
        push_cast
        ring
      · rw [map_mul, map_mul, map_prod, map_prod]
        refine Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.subset_span ⟨β, hβ, ?_⟩))
        simp only [map_pow]
    | zero => exact hzero
    | add y₁ y₂ _ _ h₁ h₂ => exact hadd y₁ y₂ h₁ h₂
    | smul d y₁ _ h₁ => exact hsmul d y₁ h₁

end ConeFacts

section ConeFacts2

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {u : Fin f → D} {p₀ N₀ : ℕ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem compareLevels_mem_spanE (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (G' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G'.val.toRingHom))
    {k : ℕ} {h : D} (hh : h ∈ (Ideal.span (Set.range e)).radical)
    (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) h) :
    logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) ∈
      Ideal.span (Set.range (logGrRedE x Y e N nY nE)) := by
  classical
  obtain ⟨n, hn⟩ := hh

  have hsingle : ∀ (l : Fin 1 → ℤ) (z : D), z ∈ Ideal.span (Set.range e) →
      (AddMonoidAlgebra.single l z : Laurent D 1) ∈
        Ideal.span ((fun j => Laurent.monomial (fun _ => (0 : ℤ)) (e j)) ''
          ((Finset.univ : Finset (Fin s)) : Set (Fin s))) := by
    intro l z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      have : (AddMonoidAlgebra.single l (e j) : Laurent D 1) =
          AddMonoidAlgebra.single l 1 * Laurent.monomial (fun _ => (0 : ℤ)) (e j) := by
        rw [Laurent.monomial, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
        funext t
        simp
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, by simp, rfl⟩)
    | zero => simp
    | add z z' _ _ h1 h2 => rw [AddMonoidAlgebra.single_add]; exact Ideal.add_mem _ h1 h2
    | smul d z _ ih =>
      have : (AddMonoidAlgebra.single l (d • z) : Laurent D 1) =
          AddMonoidAlgebra.single 0 d * AddMonoidAlgebra.single l z := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ ih
  have hprime : ∀ Q : Ideal (logVertexAlgebra x Y e N nY nE), Q.IsPrime →
      logVertexT x Y e N nY nE ∈ Q → (∀ j, logVertexE x Y e N nY nE j ∈ Q) → b ∈ Q := by
    intro Q hQ hT hE
    have hsat := logCone_saturation_le hS Finset.univ Q hT (fun j _ => hE j)
    refine hQ.mem_of_pow_mem n (hsat ?_)
    rw [Ideal.mem_comap]
    show ((b ^ n : logVertexAlgebra x Y e N nY nE) : Laurent D 1) ∈ _
    rw [SubmonoidClass.coe_pow, hb, AddMonoidAlgebra.single_pow]
    exact hsingle _ _ hn

  set I : Ideal (logGr x Y e N nY nE) :=
    Ideal.span (Set.range fun j => Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j)) with hI
  have hrad : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hIP, hP⟩
    have hQ : (P.comap (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}))).IsPrime :=
      Ideal.comap_isPrime _ _
    have := hprime _ hQ (by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
        exact P.zero_mem)
      (fun j => hIP (Ideal.subset_span ⟨j, rfl⟩))
    exact this

  obtain ⟨r, hr⟩ := hrad
  have hr' : (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b)) ^ r ∈
      Ideal.span (Set.range (logGrRedE x Y e N nY nE)) := by
    rw [← map_pow]
    have := Ideal.mem_map_of_mem (logGrRedMk x Y e N nY nE) hr
    rw [hI, Ideal.map_span, ← Set.range_comp] at this
    exact this

  have hredG : IsReduced (logGrRed x Y e N nY nE) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have hredG' : IsReduced G' := isReduced_of_injective G'.val Subtype.val_injective
  let χ := RingEquiv.ofBijective _ hG₂
  have hredQ : IsReduced (logGrRed x Y e N nY nE ⧸ Ideal.span (Set.range (logGrRedE x Y e N nY nE))) :=
    isReduced_of_injective (χ.symm : _ →+* G') χ.symm.injective
  have hJ := (Ideal.isRadical_iff_quotient_reduced _).2 hredQ
  exact hJ ⟨r, hr'⟩

theorem compareLevels_level_of_class_zero (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    {w : Fin a → ℚ} (hw : ∀ j, w j = (nY j : ℚ) / N) {k : ℕ} {h : D}
    (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) h)
    (h0 : logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ b) = 0) :
    ∃ c' : ℝ, (k : ℝ) / N < c' ∧ h ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (nE j : ℝ) / N) c' := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b) :=
    mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨r, hkr, hr⟩ := (logCone_isNilpotent_iff hS k h b hb).1 hnil
  have hweights : Fin.append (fun j => (nY j : ℝ)) (fun j => (nE j : ℝ)) =
      (N : ℝ) • Fin.append (fun j => ((w j : ℚ) : ℝ)) (fun j => (nE j : ℝ) / N) := by
    funext l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hw j, Rat.cast_div,
        Rat.cast_natCast]
      field_simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
      field_simp
  rw [hweights, valuativeLevel_smul_weights _ _ _ hN] at hr
  exact ⟨r / N, div_lt_div_of_pos_right hkr hN, hr⟩

end ConeFacts2

section Scale

variable {D : Type*} [CommRing D] {s a : ℕ} {Y : Fin a → D} {e : Fin s → D}

theorem compareLevels_level_scale {ω : Fin a → ℝ} (hω : ∀ j, 0 ≤ ω j) {q : Fin s → ℝ}
    {ρ t c c' : ℝ} (hρ : 0 < ρ) (hρt : ρ ≤ t) (hcc : c * t ≤ c' * ρ) {h : D}
    (hh : h ∈ valuativeLevel (Fin.append Y e) (Fin.append ω fun j => q j / ρ) c') :
    h ∈ valuativeLevel (Fin.append Y e) (Fin.append ω fun j => q j / t) c := by
  intro v hv h0 r hr hz
  have ht : 0 < t := lt_of_lt_of_le hρ hρt
  have hr' : 0 ≤ r * ρ / t := by positivity
  have h1 := hh v hv h0 (r * ρ / t) hr' fun i => by
    induction i using Fin.addCases with
    | left j =>
      have := hz (Fin.castAdd s j)
      simp only [Fin.append_left] at this ⊢
      refine le_trans (WithTop.coe_le_coe.2 ?_) this
      have : r * ρ / t ≤ r := by
        rw [div_le_iff₀ ht]; nlinarith
      exact mul_le_mul_of_nonneg_left this (hω j)
    | right j =>
      have := hz (Fin.natAdd a j)
      simp only [Fin.append_right] at this ⊢
      refine le_trans (le_of_eq ?_) this
      congr 1
      field_simp
  refine le_trans (WithTop.coe_le_coe.2 ?_) h1
  have : c * r ≤ c' * (r * ρ / t) := by
    rw [show c' * (r * ρ / t) = r * (c' * ρ) / t by ring, le_div_iff₀ ht]
    nlinarith
  exact this

end Scale

section StepProof

set_option maxHeartbeats 400000 in

theorem compareLevels_key {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} {Ng : ℕ} (g : Gauge Ng) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) {m a f m' a' f' : ℕ} {x : Fin m → D}
    {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ} {x' : Fin m' → D} {Y' : Fin a' → D}
    {u' : Fin f' → D} {w' : Fin a' → ℚ} {M : ℕ} {nY : Fin a → ℕ} {nY' : Fin a' → ℕ}
    {nE : Fin s → ℕ} (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w M nY nE)
    (hS' : IsLogConeSetting (e := e) g p₀ N₀ x' Y' u' w' M nY' nE) (hEpos : ∀ j, 0 < nE j)
    {t₀ : ℝ} (ht0 : 1 < t₀)
    (hmemL : (fun j => (nE j : ℝ) / M / t₀) ∈ logOmega (e := e) x Y w)
    (hmemL' : (fun j => (nE j : ℝ) / M / t₀) ∈ logOmega (e := e) x' Y' w')
    (hV : logVertexAlgebra x Y e M nY nE = logVertexAlgebra x' Y' e M nY' nE)
    (φ : logGrRed x Y e M nY nE ≃ₐ[D] logGrRed x' Y' e M nY' nE)
    (hφ : ∀ (b : logVertexAlgebra x Y e M nY nE) (b' : logVertexAlgebra x' Y' e M nY' nE),
      (b : Laurent D 1) = b' →
        φ (logGrRedMk x Y e M nY nE (Ideal.Quotient.mk _ b)) =
          logGrRedMk x' Y' e M nY' nE (Ideal.Quotient.mk _ b'))
    [IsDomain (logConeBase x Y e M nY nE)] [IsDomain (logConeBase x' Y' e M nY' nE)]
    [IsLocalRing (coneCompletion (logGrRedGrading x Y e M nY nE))]
    [IsLocalRing (coneCompletion (logGrRedGrading x' Y' e M nY' nE))]
    (Ψ : coneCompletion (logGrRedGrading x Y e M nY nE) ≃+*
      coneCompletion (logGrRedGrading x' Y' e M nY' nE))
    (hΨ : ∀ z, Ψ (algebraMap (logGrRed x Y e M nY nE) _ z) =
      algebraMap (logGrRed x' Y' e M nY' nE) _ (φ.toRingEquiv z))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e M nY nE)))).comp
      (logGrRedSub x Y e M nY nE).val.toRingHom))
    (z : D) (c : ℝ) (k : ℕ) (hc : 0 < c) (hc1 : c ≤ 1) (hk : (k : ℝ) = M * c) (hkM : k ≤ M)
    (hzF : z ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / M) c)
    (hzJ' : ∀ b' : logVertexAlgebra x' Y' e M nY' nE,
      (b' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) z →
        logGrRedMk x' Y' e M nY' nE (Ideal.Quotient.mk _ b') ∈
          logGrRedLevelIdeal x' Y' e M nY' nE w' c)
    (y : D) (hy : y ∈ compareLevelsIdeal x Y w c)
    (hzy : z - y ∈ (Ideal.span (Set.range e)).radical) :
    ∃ c' : ℝ, c < c' ∧ z - y ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (nE j : ℝ) / M) c' := by
  classical
  have hM : 0 < M := hS.N_pos
  have hwN := hS.w_eq
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hkc : (k : ℝ) / M = c := by rw [hk]; field_simp
  obtain ⟨bz, hbzv⟩ : ∃ b : logVertexAlgebra x Y e M nY nE,
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) z :=
    ⟨⟨_, compareLevels_single_mem hM hwN k (by rw [hkc]; exact hzF)⟩, rfl⟩
  obtain ⟨by', hbyv⟩ : ∃ b : logVertexAlgebra x Y e M nY nE,
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) y :=
    ⟨⟨_, compareLevels_single_mem hM hwN k
      (by rw [hkc]; exact compareLevels_ideal_le_filtration _ hc1 hy)⟩, rfl⟩
  obtain ⟨bz', hbz'v⟩ : ∃ b : logVertexAlgebra x' Y' e M nY' nE, (b : Laurent D 1) = bz :=
    ⟨⟨bz, hV ▸ bz.2⟩, rfl⟩
  have hbg : ((bz - by' : logVertexAlgebra x Y e M nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ => -(k : ℤ)) (z - y) := by
    rw [Subalgebra.coe_sub, hbzv, hbyv, AddMonoidAlgebra.single_sub]

  have hdL := logConeDc_dIdeal g hS hNg hg hEpos ht0 hmemL hc hc1
  have hdL' := logConeDc_dIdeal g hS' hNg hg hEpos ht0 hmemL' hc hc1
  have h1 := hzJ' bz' (hbz'v.trans hbzv)
  have h2 : algebraMap (logGrRed x' Y' e M nY' nE)
      (coneCompletion (logGrRedGrading x' Y' e M nY' nE))
      (logGrRedMk x' Y' e M nY' nE (Ideal.Quotient.mk _ bz')) ∈
      ClassDD.dIdeal (coneCompletion (logGrRedGrading x' Y' e M nY' nE)) g c := by
    rw [hdL']; exact Ideal.mem_map_of_mem _ h1
  rw [ClassDDTransport.dIdeal_eq Ψ g c, ← hφ bz bz' hbz'v.symm] at h2
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = algebraMap (logGrRed x Y e M nY nE)
      (coneCompletion (logGrRedGrading x Y e M nY nE))
      (logGrRedMk x Y e M nY nE (Ideal.Quotient.mk _ bz)) := ⟨_, rfl⟩
  have h3 : algebraMap (logGrRed x' Y' e M nY' nE)
      (coneCompletion (logGrRedGrading x' Y' e M nY' nE))
      (φ (logGrRedMk x Y e M nY nE (Ideal.Quotient.mk _ bz))) = Ψ ξ := by
    rw [hξ]; exact (hΨ _).symm
  rw [h3, Ideal.map_comap_of_equiv, Ideal.mem_comap] at h2
  have h2' : ξ ∈ ClassDD.dIdeal (coneCompletion (logGrRedGrading x Y e M nY nE)) g c := by
    have e1 : (Ψ.symm : coneCompletion (logGrRedGrading x' Y' e M nY' nE) →+*
        coneCompletion (logGrRedGrading x Y e M nY nE)) (Ψ ξ) = ξ := Ψ.symm_apply_apply _
    rw [← e1]; exact h2
  rw [hdL, hξ] at h2'
  have h4 : algebraMap (logGrRed x Y e M nY nE) (coneCompletion (logGrRedGrading x Y e M nY nE))
      (logGrRedMk x Y e M nY nE (Ideal.Quotient.mk _ by')) ∈
      (logGrRedLevelIdeal x Y e M nY nE w c).map
        (algebraMap (logGrRed x Y e M nY nE) (coneCompletion (logGrRedGrading x Y e M nY nE))) :=
    Ideal.mem_map_of_mem _ (compareLevels_class_mem hM hwN hk hkM hy by' hbyv)
  have h5 : algebraMap (logGrRed x Y e M nY nE) (coneCompletion (logGrRedGrading x Y e M nY nE))
      (logGrRedMk x Y e M nY nE (Ideal.Quotient.mk _ (bz - by'))) ∈
      (logGrRedLevelIdeal x Y e M nY nE w c).map
        (algebraMap (logGrRed x Y e M nY nE) (coneCompletion (logGrRedGrading x Y e M nY nE))) := by
    let χ : logVertexAlgebra x Y e M nY nE →+* coneCompletion (logGrRedGrading x Y e M nY nE) :=
      (algebraMap (logGrRed x Y e M nY nE) _).comp
        ((logGrRedMk x Y e M nY nE).comp (Ideal.Quotient.mk _))
    change χ (bz - by') ∈ _
    rw [χ.map_sub]
    exact sub_mem h2' h4

  have hJhom : (logGrRedLevelIdeal x Y e M nY nE w c).IsHomogeneous (logGrRedGrading x Y e M nY nE) := by
    refine Ideal.IsHomogeneous.sup (Ideal.homogeneous_span _ _ ?_) (Ideal.homogeneous_span _ _ ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨M, compareLevels_x_mem_grading i⟩
    · rintro _ ⟨β, -, rfl⟩
      exact ⟨_, SetLike.prod_pow_mem_graded _ (fun j => nY j) _ β
        fun j _ => compareLevels_Y_mem_grading j⟩
  have h6 := coneComponent_mem_of_isHomogeneous_aux (𝒜 := logGrRedGrading x Y e M nY nE) _ hJhom h5 k
  have hgk : logGrRedMk x Y e M nY nE (Ideal.Quotient.mk _ (bz - by')) ∈
      logGrRedGrading x Y e M nY nE k := Submodule.subset_span ⟨z - y, bz - by', hbg, rfl⟩
  rw [coneComponent_algebraMap, DirectSum.decompose_of_mem_same _ hgk] at h6

  have hspan : logGrRedLevelIdeal x Y e M nY nE w c = Ideal.span
      (Set.range (fun i => logGrRedMk x Y e M nY nE (logConeX x Y e M nY nE i)) ∪
        {z | ∃ β : Fin a → ℕ, c ≤ ∑ j, (β j : ℝ) * (w j : ℝ) ∧
          z = ∏ j, logGrRedMk x Y e M nY nE (Ideal.Quotient.mk _ (logVertexY x Y e M nY nE j)) ^ β j}) := by
    rw [Ideal.span_union]; rfl
  rw [hspan] at h6
  have h7 := (compareLevels_component_mem (logGrRedGrading x Y e M nY nE)
    (logGrRedSub x Y e M nY nE).toSubring (fun z hz => compareLevels_grading_zero_le hz) _ k
    (fun s hs => ?_) h6).2
  rotate_left
  · rcases hs with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
    · exact ⟨M, hkM, compareLevels_x_mem_grading i,
        fun _ => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩
    · refine ⟨∑ j, β j • nY j, ?_, SetLike.prod_pow_mem_graded _ (fun j => nY j) _ β
        fun j _ => compareLevels_Y_mem_grading j, fun _ => ?_⟩
      · have h1 : (k : ℝ) ≤ ((∑ j, β j • nY j : ℕ) : ℝ) := by
          rw [hk]
          simp only [smul_eq_mul]
          push_cast
          have : ∑ j, (β j : ℝ) * (w j : ℝ) = (∑ j, (β j : ℝ) * (nY j : ℝ)) / M := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hwN j]; push_cast; ring
          rw [this, le_div_iff₀ hMR] at hβ
          linarith
        exact_mod_cast h1
      · show _ ∈ logGrRedSub x Y e M nY nE
        exact Subalgebra.prod_mem (logGrRedSub x Y e M nY nE) fun j _ =>
          Subalgebra.pow_mem (logGrRedSub x Y e M nY nE) (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)) _
  rw [DirectSum.decompose_of_mem_same _ hgk] at h7

  have h8 := compareLevels_mem_spanE hS.toIsLogConeData (logGrRedSub x Y e M nY nE) hG₂ hzy
    (bz - by') hbg

  have h9 : logGrRedMk x Y e M nY nE (Ideal.Quotient.mk _ (bz - by')) = 0 := by
    have := hG₂.1 (a₁ := ⟨_, h7⟩) (a₂ := 0) (by
      simp only [RingHom.comp_apply, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h8)
    exact congrArg Subtype.val this
  obtain ⟨c', hc', hlev⟩ := compareLevels_level_of_class_zero hS.toIsLogConeData hwN
    (bz - by') hbg h9
  exact ⟨c', hkc ▸ hc', hlev⟩

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

theorem compareLevels_step_proof (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL : IsLogGermLift (e := e) g x Y u w)
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') {q : Fin s → ℚ} (hq : ∀ j, 0 < q j)
    (hqL : (fun j => (q j : ℝ)) ∈ logOmega (e := e) x Y w)
    (hqL' : (fun j => (q j : ℝ)) ∈ logOmega (e := e) x' Y' w') {ρ : ℚ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx' : ∀ i, x' i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / ρ) 1)
    (hY' : ∀ j, Y' j ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / ρ) (w' j)) :
    ∃ t : ℝ, (ρ : ℝ) < t ∧ t ≤ 1 ∧
      (∀ i, x' i ∈ valuativeLevel (Fin.append Y e)
        (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / t) 1) ∧
      ∀ j, Y' j ∈ valuativeLevel (Fin.append Y e)
        (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / t) (w' j) := by
  classical
  have := hD.isNoetherianRing
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  have hρ1R : (ρ : ℝ) < 1 := by exact_mod_cast hρ1
  have hqR : ∀ j, (0 : ℝ) < q j := fun j => by exact_mod_cast hq j
  have hw'0 : ∀ j, (0 : ℝ) < w' j := fun j => by exact_mod_cast (hL'.2.2.1 j).1
  have hw'1 : ∀ j, (w' j : ℝ) ≤ 1 := fun j => by exact_mod_cast (hL'.2.2.1 j).2

  set qq : Fin s → ℚ := fun j => q j / ρ with hqq
  have hqq0 : ∀ j, 0 < qq j := fun j => div_pos (hq j) hρ0
  set M : ℕ := (∏ j, (w j).den) * (∏ j, (w' j).den) * ∏ j, (qq j).den with hMdef
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun j _ => (w j).den_pos)
    (Finset.prod_pos fun j _ => (w' j).den_pos)) (Finset.prod_pos fun j _ => (qq j).den_pos)
  obtain ⟨nY, hwN⟩ := compareLevels_common_den w (fun j => (hL.2.2.1 j).1.le) M hM
    (fun j => Dvd.dvd.mul_right (Dvd.dvd.mul_right
      (Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ j)) _) _)
  obtain ⟨nY', hw'N⟩ := compareLevels_common_den w' (fun j => (hL'.2.2.1 j).1.le) M hM
    (fun j => Dvd.dvd.mul_right (Dvd.dvd.mul_left
      (Finset.dvd_prod_of_mem (fun j => (w' j).den) (Finset.mem_univ j)) _) _)
  obtain ⟨nE, hEN⟩ := compareLevels_common_den qq (fun j => (hqq0 j).le) M hM
    (fun j => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun j => (qq j).den) (Finset.mem_univ j)) _)
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hEpos : ∀ j, 0 < nE j := fun j => by
    have h := hqq0 j
    rw [hEN j] at h
    have hMq : (0 : ℚ) < M := by exact_mod_cast hM
    exact_mod_cast (div_pos_iff_of_pos_right hMq).1 h
  have hfun : (fun j => (nE j : ℝ) / M) = fun j => (q j : ℝ) / ρ := by
    funext j
    have h : ((q j / ρ : ℚ) : ℝ) = ((nE j / M : ℚ) : ℝ) := congrArg (fun r : ℚ => (r : ℝ)) (hEN j)
    push_cast at h
    exact h.symm
  have hΩL : (fun j => (nE j : ℝ) / M) ∈ logOmega (e := e) x Y w := by
    rw [hfun]; exact compareLevels_omega_mono hqL fun j => le_div_self (hqR j).le hρR hρ1R.le
  have hΩL' : (fun j => (nE j : ℝ) / M) ∈ logOmega (e := e) x' Y' w' := by
    rw [hfun]; exact compareLevels_omega_mono hqL' fun j => le_div_self (hqR j).le hρR hρ1R.le
  have hS := compareLevels_setting g hD hL hM hwN hEpos hΩL
  have hS' := compareLevels_setting g hD hL' hM hw'N hEpos hΩL'

  have hx'F : ∀ i, x' i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / M) 1 := fun i => by
    rw [← logLevel_eq_logFiltration g hD hL hΩL one_pos le_rfl, hfun]; exact hx' i
  have hY'F : ∀ j, Y' j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / M) (w' j) :=
    fun j => by
      rw [← logLevel_eq_logFiltration g hD hL hΩL (hw'0 j) (hw'1 j), hfun]; exact hY' j
  obtain ⟨-, -, hF⟩ := logCompare_change g hS hNg hg hL' hx'F hY'F
  have hV : logVertexAlgebra x Y e M nY nE = logVertexAlgebra x' Y' e M nY' nE :=
    le_antisymm (compareLevels_vertex_le hM hwN hw'N fun r => (hF r).ge)
      (compareLevels_vertex_le hM hw'N hwN fun r => (hF r).le)
  obtain ⟨φ, hφ⟩ := compareLevels_grRedEquiv hV
  have hφs : ∀ (b : logVertexAlgebra x' Y' e M nY' nE) (b' : logVertexAlgebra x Y e M nY nE),
      (b : Laurent D 1) = b' →
        φ.symm (logGrRedMk x' Y' e M nY' nE (Ideal.Quotient.mk _ b)) =
          logGrRedMk x Y e M nY nE (Ideal.Quotient.mk _ b') := by
    intro b b' hbb
    rw [AlgEquiv.symm_apply_eq, hφ b' b hbb.symm]

  have ht0 : (1 : ℝ) < 1 / ρ := by rw [lt_div_iff₀ hρR]; linarith
  have hdiv : (fun j => (nE j : ℝ) / M / (1 / ρ)) = fun j => (q j : ℝ) := by
    funext j
    have h : (nE j : ℝ) / M = (q j : ℝ) / ρ := congrFun hfun j
    rw [h]
    field_simp
  have hmemL : (fun j => (nE j : ℝ) / M / (1 / ρ)) ∈ logOmega (e := e) x Y w := by
    rw [hdiv]; exact hqL
  have hmemL' : (fun j => (nE j : ℝ) / M / (1 / ρ)) ∈ logOmega (e := e) x' Y' w' := by
    rw [hdiv]; exact hqL'
  obtain ⟨hG₁, hG₂⟩ := logCompare_split g hS hEpos ht0 hmemL

  have hPL : (RingHom.ker (algebraMap D (logGr x Y e M nY nE))).IsPrime :=
    (logConeBase_equiv hS.toIsLogConeData).1
  have hPL' : (RingHom.ker (algebraMap D (logGr x' Y' e M nY' nE))).IsPrime :=
    (logConeBase_equiv hS'.toIsLogConeData).1
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  have : IsDomain (logConeBase x Y e M nY nE) := Ideal.Quotient.isDomain _
  have : IsDomain (logConeBase x' Y' e M nY' nE) := Ideal.Quotient.isDomain _
  have : IsLocalRing (logConeBase x Y e M nY nE) := sepFinite_quotient_isLocalRing _ hPL.ne_top
  have : IsLocalRing (logConeBase x' Y' e M nY' nE) := sepFinite_quotient_isLocalRing _ hPL'.ne_top
  have : IsAdicComplete (maximalIdeal (logConeBase x Y e M nY nE)) (logConeBase x Y e M nY nE) :=
    sepFinite_quotient_isAdicComplete _ hPL.ne_top
  have : IsAdicComplete (maximalIdeal (logConeBase x' Y' e M nY' nE))
      (logConeBase x' Y' e M nY' nE) := sepFinite_quotient_isAdicComplete _ hPL'.ne_top
  obtain ⟨hcd, -⟩ := logGrRed_isConeCompletionData hS.toIsLogConeData
  obtain ⟨hcd', -⟩ := logGrRed_isConeCompletionData hS'.toIsLogConeData
  obtain ⟨hloc, -⟩ := coneCompletion_structure (𝒜 := logGrRedGrading x Y e M nY nE) hcd
  obtain ⟨hloc', -⟩ := coneCompletion_structure (𝒜 := logGrRedGrading x' Y' e M nY' nE) hcd'
  have := hloc
  have := hloc'
  have := coneCompletion_isNoetherianRing_of_data (𝒜 := logGrRedGrading x Y e M nY nE) hcd
  have := coneCompletion_isNoetherianRing_of_data (𝒜 := logGrRedGrading x' Y' e M nY' nE) hcd'
  obtain ⟨B, hB⟩ := coneCompletion_exists_bound (𝒜 := logGrRedGrading x Y e M nY nE)
  obtain ⟨B', hB'⟩ := coneCompletion_exists_bound (𝒜 := logGrRedGrading x' Y' e M nY' nE)

  have hgr : ∀ k z, z ∈ logGrRedGrading x Y e M nY nE k →
      φ.toRingEquiv z ∈ logGrRedGrading x' Y' e M nY' nE k :=
    fun k z hz => compareLevels_grRedEquiv_grading φ hφ hV.le k z hz
  have hgr' : ∀ k z, z ∈ logGrRedGrading x' Y' e M nY' nE k →
      φ.toRingEquiv.symm z ∈ logGrRedGrading x Y e M nY nE k :=
    fun k z hz => compareLevels_grRedEquiv_grading φ.symm hφs hV.ge k z hz
  obtain ⟨Ψ, hΨ⟩ := compareLevels_completionEquiv hB hB' φ.toRingEquiv hgr hgr'

  obtain ⟨hdx, hdY⟩ := compareLevels_stratum_decomp g hD hNg hg hL hL'
  choose yx hyx hgx using hdx
  choose yY hyY hgY using hdY
  have hXk : ∀ i, ∃ c' : ℝ, 1 < c' ∧ x' i - yx i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (nE j : ℝ) / M) c' := by
    intro i
    refine compareLevels_key g hNg hg hS hS' hEpos ht0 hmemL hmemL' hV φ hφ Ψ hΨ hG₂ (x' i)
      1 M one_pos le_rfl (by ring) le_rfl (hx'F i) (fun b' hb' => ?_) (yx i) (hyx i) (hgx i)
    · have : b' = logVertexX x' Y' e M nY' nE i := Subtype.ext hb'
      rw [this]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hYk : ∀ j, ∃ c' : ℝ, (w' j : ℝ) < c' ∧ Y' j - yY j ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (nE j : ℝ) / M) c' := by
    intro j
    have hk : ((nY' j : ℕ) : ℝ) = M * (w' j : ℝ) := by
      rw [hw'N j]; push_cast; field_simp
    have hkM : nY' j ≤ M := by
      have h1 := hw'1 j
      rw [hw'N j] at h1
      push_cast at h1
      rw [div_le_one hMR] at h1
      exact_mod_cast h1
    refine compareLevels_key g hNg hg hS hS' hEpos ht0 hmemL hmemL' hV φ hφ Ψ hΨ hG₂ (Y' j)
      (w' j) (nY' j) (hw'0 j) (hw'1 j) hk hkM (hY'F j) (fun b' hb' => ?_) (yY j) (hyY j) (hgY j)
    have : b' = logVertexY x' Y' e M nY' nE j := Subtype.ext hb'
    rw [this]
    refine Ideal.mem_sup_right (Ideal.subset_span ⟨Pi.single j 1, ?_, ?_⟩)
    · rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp
    · rw [Finset.prod_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
      simp

  choose cx hcx hlx using hXk
  choose cY hcY hlY using hYk
  rw [hfun] at hlx hlY
  have hev : ∀ᶠ t in nhds (ρ : ℝ), t < 1 ∧ (∀ i, 1 * t < cx i * ρ) ∧
      ∀ j, (w' j : ℝ) * t < cY j * ρ := by
    refine (eventually_lt_nhds hρ1R).and ((Filter.eventually_all.2 fun i => ?_).and
      (Filter.eventually_all.2 fun j => ?_))
    · have h : 1 * (ρ : ℝ) < cx i * ρ := by nlinarith [hcx i]
      exact (by fun_prop : Continuous fun t : ℝ => 1 * t).continuousAt.eventually_lt
        continuousAt_const h
    · have h : (w' j : ℝ) * ρ < cY j * ρ := mul_lt_mul_of_pos_right (hcY j) hρR
      exact (by fun_prop : Continuous fun t : ℝ => (w' j : ℝ) * t).continuousAt.eventually_lt
        continuousAt_const h
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  have htd : dist ((ρ : ℝ) + δ / 2) ρ < δ := by
    rw [Real.dist_eq, show (ρ : ℝ) + δ / 2 - ρ = δ / 2 by ring, abs_of_pos (by linarith)]
    linarith
  obtain ⟨ht1, htx, htY⟩ := hδP htd
  have hρt : (ρ : ℝ) < ρ + δ / 2 := by linarith
  have ht0' : (0 : ℝ) < ρ + δ / 2 := by linarith
  have hΩt : (fun j => (q j : ℝ) / (ρ + δ / 2)) ∈ logOmega (e := e) x Y w :=
    compareLevels_omega_mono hqL fun j => le_div_self (hqR j).le ht0' ht1.le
  have hwnn : ∀ j, (0 : ℝ) ≤ w j := fun j => by exact_mod_cast (hL.2.2.1 j).1.le
  refine ⟨ρ + δ / 2, hρt, ht1.le, fun i => ?_, fun j => ?_⟩
  · have h1 : yx i ∈ valuativeLevel (Fin.append Y e)
        (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / (ρ + δ / 2)) 1 := by
      rw [logLevel_eq_logFiltration g hD hL hΩt one_pos le_rfl]
      exact compareLevels_ideal_le_filtration _ le_rfl (hyx i)
    have h2 := compareLevels_level_scale hwnn hρR hρt.le (htx i).le (hlx i)
    have := add_mem h1 h2
    rwa [add_sub_cancel] at this
  · have h1 : yY j ∈ valuativeLevel (Fin.append Y e)
        (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / (ρ + δ / 2)) (w' j) := by
      rw [logLevel_eq_logFiltration g hD hL hΩt (hw'0 j) (hw'1 j)]
      exact compareLevels_ideal_le_filtration _ (hw'1 j) (hyY j)
    have h2 := compareLevels_level_scale hwnn hρR hρt.le (htY j).le (hlY j)
    have := add_mem h1 h2
    rwa [add_sub_cancel] at this

end StepProof

section CompareLevelsMain

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

theorem compareLevels_rat (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL : IsLogGermLift (e := e) g x Y u w)
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') {q : Fin s → ℚ} (hq : ∀ j, 0 < q j)
    (hqL : (fun j => (q j : ℝ)) ∈ logOmega (e := e) x Y w)
    (hqL' : (fun j => (q j : ℝ)) ∈ logOmega (e := e) x' Y' w') :
    (∀ i, x' i ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ)) 1) ∧
      ∀ j, Y' j ∈ valuativeLevel (Fin.append Y e)
        (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ)) (w' j) := by
  classical
  set P : ℝ → Prop := fun t =>
    (∀ i, x' i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / t) 1) ∧
    ∀ j, Y' j ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / t) (w' j) with hP
  have hqR : ∀ j, (0 : ℝ) < q j := fun j => by exact_mod_cast hq j
  have hw'0 : ∀ j, (0 : ℝ) < w' j := fun j => by exact_mod_cast (hL'.2.2.1 j).1
  have hw'1 : ∀ j, (w' j : ℝ) ≤ 1 := fun j => by exact_mod_cast (hL'.2.2.1 j).2

  have hΩ : ∀ t : ℝ, 0 < t → t ≤ 1 → (fun j => (q j : ℝ) / t) ∈ logOmega (e := e) x Y w :=
    fun t ht ht1 => compareLevels_omega_mono hqL fun j => le_div_self (hqR j).le ht ht1
  have hmono : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → ∀ c : ℝ,
      valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / t₂) c ≤
        valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / t₁) c :=
    fun t₁ t₂ ht₁ ht c => compareLevels_level_mono (fun k => by
      induction k using Fin.addCases with
      | left j => simp
      | right j =>
        simp only [Fin.append_right]
        exact div_le_div_of_nonneg_left (hqR j).le ht₁ ht) c
  have hdown : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ → t₂ ≤ 1 → P t₂ → P t₁ :=
    fun t₁ t₂ ht₁ ht _ h => ⟨fun i => hmono t₁ t₂ ht₁ ht 1 (h.1 i),
      fun j => hmono t₁ t₂ ht₁ ht _ (h.2 j)⟩

  have hsome : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ P t₀ := by
    obtain ⟨hdx, hdY⟩ := compareLevels_stratum_decomp g hD hNg hg hL hL'
    choose yx hyx hgx using hdx
    choose yY hyY hgY using hdY
    have hpow : ∀ {z : D}, z ∈ (Ideal.span (Set.range e)).radical →
        ∃ k : ℕ, 0 < k ∧ z ^ k ∈ Ideal.span (Set.range e) := by
      intro z ⟨n, hn⟩
      exact ⟨n + 1, n.succ_pos, by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hn⟩
    choose kx hkx hkx' using fun i => hpow (hgx i)
    choose kY hkY hkY' using fun j => hpow (hgY j)
    set K : ℕ := ∑ i, kx i + ∑ j, kY j + 1 with hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    set S : ℝ := 1 + ∑ j, 1 / (q j : ℝ) with hS
    have hS1 : 1 ≤ S := by
      have : 0 ≤ ∑ j, 1 / (q j : ℝ) := Finset.sum_nonneg fun j _ => (one_div_pos.2 (hqR j)).le
      linarith
    set t₀ : ℝ := 1 / (K * S) with ht₀
    have hKS : 1 ≤ (K : ℝ) * S := by nlinarith
    have ht₀pos : 0 < t₀ := by positivity
    have ht₀1 : t₀ ≤ 1 := by rw [ht₀, div_le_one (by linarith)]; exact hKS
    have hbig : ∀ j, (K : ℝ) ≤ (q j : ℝ) / t₀ := by
      intro j
      rw [ht₀, div_div_eq_mul_div, div_one]
      have h1 : 1 / (q j : ℝ) ≤ ∑ k, 1 / (q k : ℝ) :=
        Finset.single_le_sum (f := fun k => 1 / (q k : ℝ)) (fun k _ => (one_div_pos.2 (hqR k)).le)
          (Finset.mem_univ j)
      have h2 : 1 ≤ (q j : ℝ) * S := by
        have : (q j : ℝ) * (1 / (q j : ℝ)) = 1 := mul_one_div_cancel (hqR j).ne'
        nlinarith [hqR j]
      nlinarith

    have hlev : ∀ {c : ℝ} {z y : D} {k : ℕ}, 0 < c → c ≤ 1 → 0 < k → k ≤ K →
        y ∈ compareLevelsIdeal x Y w c → (z - y) ^ k ∈ Ideal.span (Set.range e) →
        z ∈ valuativeLevel (Fin.append Y e)
          (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / t₀) c := by
      intro c z y k hc hc1 hk hkK hy hzy
      have h1 : y ∈ valuativeLevel (Fin.append Y e)
          (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / t₀) c := by
        rw [logLevel_eq_logFiltration g hD hL (hΩ t₀ ht₀pos ht₀1) hc hc1]
        exact compareLevels_ideal_le_filtration _ hc1 hy
      have h2 : z - y ∈ valuativeLevel (Fin.append Y e)
          (Fin.append (fun j => (w j : ℝ)) fun j => (q j : ℝ) / t₀) c := by
        refine compareLevels_of_pow_mem hk ?_
        refine (show Ideal.span (Set.range e) ≤ _ from ?_) hzy
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        refine compareLevels_e_mem j ?_
        have : (k : ℝ) * c ≤ K := by
          have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
          nlinarith
        exact this.trans (hbig j)
      have := add_mem h1 h2
      rwa [add_sub_cancel] at this
    refine ⟨t₀, ht₀pos, ht₀1, fun i => hlev one_pos le_rfl (hkx i) ?_ (hyx i) (hkx' i),
      fun j => hlev (hw'0 j) (hw'1 j) (hkY j) ?_ (hyY j) (hkY' j)⟩
    · have : kx i ≤ ∑ i, kx i := Finset.single_le_sum (f := kx) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    · have : kY j ≤ ∑ j, kY j := Finset.single_le_sum (f := kY) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega

  have hwpos : ∀ j, 0 < w j := fun j => (hL.2.2.1 j).1
  obtain ⟨Θ₁, hΘ₁⟩ := compareLevels_thresholds (e := e) x Y hwpos hq (c := 1) le_rfl
  choose Θ hΘ using fun j => compareLevels_thresholds (e := e) x Y hwpos hq (c := w' j)
    (hL'.2.2.1 j).2
  have hconst : ∀ t t' : ℝ, 0 < t → t ≤ t' → t' ≤ 1 →
      (∀ θ ∈ Θ₁ ∪ Finset.univ.biUnion Θ, (θ : ℝ) < t ∨ t' ≤ θ) → P t → P t' := by
    intro t t' ht htt' ht'1 hθ hPt
    have ht' : 0 < t' := lt_of_lt_of_le ht htt'
    have ht1 : t ≤ 1 := htt'.trans ht'1
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have h := hPt.1 i
      rw [logLevel_eq_logFiltration g hD hL (hΩ t ht ht1) one_pos le_rfl] at h
      rw [logLevel_eq_logFiltration g hD hL (hΩ t' ht' ht'1) one_pos le_rfl]
      exact_mod_cast hΘ₁ t t' ht htt' ht'1 (fun θ h' => hθ θ (Finset.mem_union_left _ h'))
        (by exact_mod_cast h)
    · have h := hPt.2 j
      rw [logLevel_eq_logFiltration g hD hL (hΩ t ht ht1) (hw'0 j) (hw'1 j)] at h
      rw [logLevel_eq_logFiltration g hD hL (hΩ t' ht' ht'1) (hw'0 j) (hw'1 j)]
      exact hΘ j t t' ht htt' ht'1 (fun θ h' => hθ θ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h'⟩))) h
  have h1 := compareLevels_reach_one P hdown hsome _ hconst fun ρ hρ0 hρ1 hPρ =>
    compareLevels_step_proof g hD hNg hg hL hL' hq hqL hqL' hρ0 hρ1 hPρ.1 hPρ.2
  simpa only [hP, div_one] using h1

theorem compareLevels_real (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL : IsLogGermLift (e := e) g x Y u w)
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') {ε : Fin s → ℝ}
    (hε : ε ∈ logOmega (e := e) x Y w) (hε' : ε ∈ logOmega (e := e) x' Y' w') (j : Fin a') :
    Y' j ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) (w' j) := by
  refine compareLevels_mem_of_rat g hD hL hε (by exact_mod_cast (hL'.2.2.1 j).1)
    (by exact_mod_cast (hL'.2.2.1 j).2) fun q hq => ?_
  have hq0 : ∀ j, 0 < q j := fun j => by
    have := lt_of_le_of_lt (hε.1 j) (hq j)
    exact_mod_cast this
  exact (compareLevels_rat g hD hNg hg hL hL' hq0 (compareLevels_omega_mono hε fun j => (hq j).le)
    (compareLevels_omega_mono hε' fun j => (hq j).le)).2 j

theorem compareLevels_main (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') {ε : Fin s → ℝ}
    (hε : ε ∈ logOmega (e := e) x Y w) (hε' : ε ∈ logOmega (e := e) x' Y' w') (r : ℝ) :
    valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) r =
      valuativeLevel (Fin.append Y' e) (Fin.append (fun j => (w' j : ℝ)) ε) r :=
  le_antisymm (compareLevels_le_of_mem (compareLevels_real g hD hNg hg hL' hL hε' hε) r)
    (compareLevels_le_of_mem (compareLevels_real g hD hNg hg hL hL' hε hε') r)

theorem logCompare_levels (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') {ε : Fin s → ℝ}
    (hε : ε ∈ logOmega (e := e) x Y w) (hε' : ε ∈ logOmega (e := e) x' Y' w') (r : ℝ) :
    valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) r =
      valuativeLevel (Fin.append Y' e) (Fin.append (fun j => (w' j : ℝ)) ε) r :=
  compareLevels_main g hD hL hNg hg hL' hε hε' r

end CompareLevelsMain

end LargeCharacteristic.Mixed

end
