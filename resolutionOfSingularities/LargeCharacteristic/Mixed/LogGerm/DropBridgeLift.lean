import LargeCharacteristic.Mixed.LogGerm.DropBridgeCone
import LargeCharacteristic.Mixed.LogGerm.CompareLevels
import LargeCharacteristic.Mixed.LogGerm.DropLevel
import LargeCharacteristic.Mixed.LogGerm.LogLevelStable
import LargeCharacteristic.Mixed.LogGerm.LiftDecompose
import LargeCharacteristic.Mixed.LogGerm.DropRecognise
import LargeCharacteristic.Mixed.LogGerm.DropHomLift
import LargeCharacteristic.Mixed.LogGerm.DropBridgeHomog
import LargeCharacteristic.Mixed.LogGerm.DropBridgeClassLift

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropBridgeGeneric

variable {E : Type u} [CommRing E] [IsLocalRing E] {t : ℕ} {eE : Fin t → E} {q₀ N₀ Ng : ℕ}
  {gE : Gauge Ng}

theorem logDropBridge_levelStable (hD : IsLogGerm E eE q₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : gE.Good (ringChar (ResidueField E))) (τ : E ≃+* E) (c : Fin t → Eˣ)
    (hτ : ∀ j, τ (eE j) = c j * eE j) {m₁ a₁ f₁ : ℕ} {x₁ : Fin m₁ → E} {Y₁ : Fin a₁ → E}
    {u₁ : Fin f₁ → E} {w₁ : Fin a₁ → ℚ} (hL₁ : IsLogGermLift (e := eE) gE x₁ Y₁ u₁ w₁)
    {ε' : Fin t → ℝ} (hε' : ε' ∈ logOmega (e := eE) x₁ Y₁ w₁) (r : ℝ) {z : E}
    (hz : z ∈ valuativeLevel (Fin.append Y₁ eE) (Fin.append (fun j => (w₁ j : ℝ)) ε') r) :
    τ z ∈ valuativeLevel (Fin.append Y₁ eE) (Fin.append (fun j => (w₁ j : ℝ)) ε') r := by
  exact logLevelStable_mem gE hD hNg hg hL₁ hε' τ (fun j => (c j : E)) (fun j => (c j).isUnit) hτ r hz

theorem logDropBridge_decompose (hD : IsLogGerm E eE q₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : gE.Good (ringChar (ResidueField E))) {m₀ a₀ f₀ : ℕ} {x₀ : Fin m₀ → E}
    {Y₀ : Fin a₀ → E} {u₀ : Fin f₀ → E} {w₀ : Fin a₀ → ℚ}
    (hL₀ : IsLogGermLift (e := eE) gE x₀ Y₀ u₀ w₀) {m₁ a₁ f₁ : ℕ} {x₁ : Fin m₁ → E}
    {Y₁ : Fin a₁ → E} {u₁ : Fin f₁ → E} {w₁ : Fin a₁ → ℚ}
    (hL₁ : IsLogGermLift (e := eE) gE x₁ Y₁ u₁ w₁) {ε' : Fin t → ℝ}
    (hε' : ε' ∈ logOmega (e := eE) x₁ Y₁ w₁) :
    (∀ i, ∃ y h : E, x₀ i = y + h ∧
      y ∈ valuativeLevel (Fin.append Y₁ eE) (Fin.append (fun j => (w₁ j : ℝ)) ε') 1 ∧
      h ∈ Ideal.span (Set.range eE)) ∧
    (∀ j, ∃ y h : E, Y₀ j = y + h ∧
      y ∈ valuativeLevel (Fin.append Y₁ eE) (Fin.append (fun j => (w₁ j : ℝ)) ε') (w₀ j) ∧
      h ∈ Ideal.span (Set.range eE)) := by
  obtain ⟨h1, h2⟩ := logLiftDecompose_main gE hD hNg hg hL₀ hL₁ hε'
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨y, hy, h, hh, he⟩ := h1 i
    exact ⟨y, h, he, hy, hh⟩
  · obtain ⟨y, hy, h, hh, he⟩ := h2 j
    exact ⟨y, h, he, hy, hh⟩

theorem logDropBridge_recognise (hD : IsLogGerm E eE q₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : gE.Good (ringChar (ResidueField E))) {m₁ a₁ f₁ : ℕ} {x₁ : Fin m₁ → E}
    {Y₁ : Fin a₁ → E} {u₁ : Fin f₁ → E} {w₁ : Fin a₁ → ℚ}
    (hL₁ : IsLogGermLift (e := eE) gE x₁ Y₁ u₁ w₁) {m' a' f' : ℕ} {x' : Fin m' → E}
    {Y' : Fin a' → E} {u' : Fin f' → E} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := eE) gE x' Y' u' w') {ε' : Fin t → ℝ}
    (hε' : ε' ∈ logOmega (e := eE) x₁ Y₁ w₁)
    (hx' : ∀ i, x' i ∈ valuativeLevel (Fin.append Y₁ eE) (Fin.append (fun j => (w₁ j : ℝ)) ε') 1)
    (hY' : ∀ j, Y' j ∈
      valuativeLevel (Fin.append Y₁ eE) (Fin.append (fun j => (w₁ j : ℝ)) ε') (w' j)) :
    ε' ∈ logOmega (e := eE) x' Y' w' := by
  exact logDropRecognise_of_levels gE hD hNg hg hL₁ hL' hε' hx' hY'

theorem logDropBridge_level_map {R R' : Type*} [CommRing R] [CommRing R'] (F : R ≃+* R') {n : ℕ}
    (z : Fin n → R) (ω : Fin n → ℝ) (r : ℝ) {y : R} (hy : y ∈ valuativeLevel z ω r) :
    F y ∈ valuativeLevel (fun i => F (z i)) ω r :=
  logTransport_vl_map F z ω r hy

end DropBridgeGeneric

section DropBridgeLift

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {p₀ d : ℕ} {g : Gauge (d + 2)}
  {u : Fin f → D} {w : Fin a → ℚ}

private theorem logDropInduced_val_of_equation {R : Type*} [CommRing R] (v : RealValuation R)
    (g : R) (M : ℕ) (c : ℕ → R) (r : ℝ)
    (hc : ∀ l ∈ Finset.Icc 1 M, (((l : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (c l))
    (heq : g ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) = 0) :
    ((r : ℝ) : WithTop ℝ) ≤ v g := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht] at hlt
  have htk : t < r := by exact_mod_cast hlt
  have hsum : ((M * t : ℝ) : WithTop ℝ) < v (∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l)) := by
    refine v.map_lt_sum (WithTop.coe_ne_top) fun l hl => ?_
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.1 hl
    rw [v.map_mul, v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
    refine lt_of_lt_of_le ?_ (add_le_add (hc l hl) le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hlM' : (l : ℝ) ≤ M := by exact_mod_cast hlM
    push_cast [Nat.cast_sub hlM]
    nlinarith
  have hgm : v (g ^ M) = ((M * t : ℝ) : WithTop ℝ) := by
    rw [v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have e : g ^ M = -∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) := eq_neg_of_add_eq_zero_left heq
  rw [e, v.map_neg] at hgm
  rw [hgm] at hsum
  exact lt_irrefl _ hsum

private theorem logDropInduced_le_monomial {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R)
    (n : Fin k → ℕ) (v : RealValuation R) {r : ℝ}
    (hz : ∀ i, (((n i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) (β : Fin k → ℕ) (S : Finset (Fin k)) :
    (((∑ i ∈ S, (n i * β i : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (∏ i ∈ S, z i ^ β i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, v.map_mul, v.map_pow, add_mul,
      WithTop.coe_add]
    refine add_le_add ?_ ih
    have h1 : ((((n j * β j : ℕ) : ℝ) * r : ℝ) : WithTop ℝ) =
        β j • (((n j : ℝ) * r : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_nsmul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h1]
    exact nsmul_le_nsmul_right (hz j) _

private theorem logDropInduced_le_monomialIdeal {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R)
    (n : Fin k → ℕ) (v : RealValuation R) (h0 : ∀ h : R, 0 ≤ v h) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i, (((n i : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (z i)) {K : ℕ} {c : R}
    (hc : c ∈ valuativeMonomialIdeal z n K) : (((K : ℝ) * r : ℝ) : WithTop ℝ) ≤ v c := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, hβ, rfl⟩ := hy
    refine le_trans ?_ (logDropInduced_le_monomial z n v hz β Finset.univ)
    refine WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right ?_ hr)
    exact_mod_cast hβ
  | zero => simp
  | add y y' _ _ hy hy' => exact le_trans (le_min hy hy') (v.map_add y y')
  | smul c y _ hy =>
    rw [smul_eq_mul, v.map_mul]
    simpa using add_le_add (h0 c) hy

private theorem logDropInduced_equation_of_rat {R : Type*} [CommRing R] [IsReduced R]
    [IsNoetherianRing R] {n : ℕ} (z : Fin n → R) (ω : Fin n → ℚ) (hω : ∀ i, 0 ≤ ω i) (g : R)
    (hg : g ∈ valuativeLevel z (fun i => (ω i : ℝ)) 1) :
    ∃ (K : ℕ) (k : Fin n → ℕ) (M : ℕ) (c : ℕ → R), 0 < K ∧ (∀ i, (k i : ℝ) = K * (ω i : ℝ)) ∧
      (∀ l, c l ∈ valuativeMonomialIdeal z k (l * K)) ∧
      g ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) = 0 := by
  set K : ℕ := ∏ i, (ω i).den with hK
  have hKpos : 0 < K := Finset.prod_pos fun i _ => (ω i).den_pos
  have hdvd : ∀ i, (ω i).den ∣ K := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let k : Fin n → ℕ := fun i => K / (ω i).den * (ω i).num.toNat
  have hk : ∀ i, (k i : ℝ) = K * (ω i : ℝ) := by
    intro i
    have hnum : ((ω i).num.toNat : ℤ) = (ω i).num := Int.toNat_of_nonneg (Rat.num_nonneg.2 (hω i))
    have hden : ((ω i).den : ℝ) ≠ 0 := by exact_mod_cast (ω i).den_nz
    have h1 : ((K / (ω i).den : ℕ) : ℝ) = (K : ℝ) / (ω i).den := Nat.cast_div (hdvd i) hden
    have h2 : (((ω i).num.toNat : ℕ) : ℝ) = ((ω i).num : ℝ) := by exact_mod_cast hnum
    have h3 : ((ω i : ℚ) : ℝ) = ((ω i).num : ℝ) / (ω i).den := Rat.cast_def _
    simp only [k, Nat.cast_mul, h1, h2, h3]
    field_simp
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hlev : valuativeLevel z (fun i => (k i : ℝ)) (K : ℝ) =
      valuativeLevel z (fun i => (ω i : ℝ)) 1 := by
    have : (fun i => (k i : ℝ)) = (K : ℝ) • (fun i => (ω i : ℝ)) := by
      funext i
      simp [hk i]
    rw [this, valuativeLevel_smul_weights _ _ _ hKr, div_self hKr.ne']
  rw [← hlev, valuativeLevel_iff_equation] at hg
  obtain ⟨M, c, _, hc, heq⟩ := hg
  exact ⟨K, k, M, c, hKpos, hk, hc, heq⟩

private theorem logDropInduced_map_equation {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : R) (M : ℕ) (c : ℕ → R) (heq : g ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) = 0) :
    φ g ^ M + ∑ l ∈ Finset.Icc 1 M, φ (c l) * φ g ^ (M - l) = 0 := by
  have h := congrArg φ heq
  simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using h

private theorem logDropInduced_dim_cancel {y : WithBot ℕ∞} {n : ℕ}
    (h : y + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) : y = (n : WithBot ℕ∞) := by
  induction y using WithBot.recBotCoe with
  | bot =>
    exfalso
    rw [WithBot.bot_add] at h
    exact (WithBot.natCast_ne_bot (n + 1)) h.symm
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]
      rw [this, ← WithBot.coe_natCast, WithBot.coe_inj] at h
      exact ENat.top_ne_natCast _ h
    | coe k =>
      have h' : ((k + 1 : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← h]; norm_cast
      have : k + 1 = n + 1 := by exact_mod_cast h'
      norm_cast
      omega

private theorem logDropInduced_omega {R S : Type*} [CommRing R] [IsReduced R] [IsNoetherianRing R]
    [CommRing S] (π : R →+* S) {a'' s : ℕ} (Y'' : Fin a'' → R) (fam : Fin (s + 1) → R)
    (eS : Fin s → S) (hT : π (fam 0) = 0) (hE : ∀ j, π (fam j.succ) = eS j) (w'' : Fin a'' → ℚ)
    (hw : ∀ j, 0 < w'' j) (ε : Fin (s + 1) → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (y : R)
    (hy : y ∈ valuativeLevel (Fin.append Y'' fam) (Fin.append (fun j => (w'' j : ℝ)) ε) 1) :
    π y ∈ valuativeLevel (Fin.append (fun j => π (Y'' j)) eS)
      (Fin.append (fun j => (w'' j : ℝ)) (fun j => ε j.succ)) 1 := by
  intro v hv h0 r hr hz
  rw [logTransport_forall_append] at hz
  obtain ⟨hzY, hzE⟩ := hz
  have key : ∀ t : ℝ, 0 < t → t < 1 → ((t * r : ℝ) : WithTop ℝ) ≤ v (π y) := by
    intro t ht0 ht1
    have hq : ∀ j : Fin s, ∃ q : ℚ, ε j.succ ≤ q ∧ (q : ℝ) * t ≤ ε j.succ := by
      intro j
      rcases (hε0 j.succ).lt_or_eq with hpos | hzero
      · have hlt : ε j.succ < ε j.succ / t := by
          rw [lt_div_iff₀ ht0]
          nlinarith
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        refine ⟨q, hq1.le, ?_⟩
        rw [lt_div_iff₀ ht0] at hq2
        linarith
      · exact ⟨0, by rw [← hzero]; simp, by rw [← hzero]; simp⟩
    choose q hq1 hq2 using hq
    obtain ⟨q0, hq0⟩ := exists_rat_gt (ε 0)
    obtain ⟨ω, hωdef⟩ : ∃ ω : Fin (a'' + (s + 1)) → ℚ, ω = Fin.append w'' (Fin.cons q0 q) :=
      ⟨_, rfl⟩
    have hω0 : ∀ k, 0 ≤ ω k := by
      intro k
      induction k using Fin.addCases with
      | left j =>
        rw [hωdef, Fin.append_left]
        exact (hw j).le
      | right k =>
        rw [hωdef, Fin.append_right]
        induction k using Fin.cases with
        | zero =>
          rw [Fin.cons_zero]
          exact_mod_cast (hε0 0).trans hq0.le
        | succ j =>
          rw [Fin.cons_succ]
          exact_mod_cast (hε0 j.succ).trans (hq1 j)
    have hxlev : y ∈ valuativeLevel (Fin.append Y'' fam) (fun k => (ω k : ℝ)) 1 := by
      refine compareLevels_level_mono (fun k => ?_) 1 hy
      induction k using Fin.addCases with
      | left j => rw [hωdef, Fin.append_left, Fin.append_left]
      | right k =>
        rw [hωdef, Fin.append_right, Fin.append_right]
        induction k using Fin.cases with
        | zero =>
          rw [Fin.cons_zero]
          exact hq0.le
        | succ j =>
          rw [Fin.cons_succ]
          exact hq1 j
    obtain ⟨K, k, M, c, hK, hk, hc, heq⟩ :=
      logDropInduced_equation_of_rat _ ω hω0 _ hxlev
    have heq' := logDropInduced_map_equation π y M c heq
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have htr : 0 ≤ t * r := mul_nonneg ht0.le hr
    refine logDropInduced_val_of_equation v _ M (fun l => π (c l)) (t * r) (fun l _ => ?_) heq'
    have hzk : ∀ idx, (((k idx : ℝ) * (t * r / K) : ℝ) : WithTop ℝ) ≤
        (v.comap π) (Fin.append Y'' fam idx) := by
      intro idx
      show _ ≤ v (π (Fin.append Y'' fam idx))
      rw [hk idx, show (K : ℝ) * (ω idx : ℝ) * (t * r / K) = (ω idx : ℝ) * (t * r) by
        field_simp]
      induction idx using Fin.addCases with
      | left j =>
        rw [hωdef, Fin.append_left, Fin.append_left]
        refine le_trans (WithTop.coe_le_coe.2 ?_) (hzY j)
        have hwj : (0 : ℝ) ≤ ((w'' j : ℚ) : ℝ) := by exact_mod_cast (hw j).le
        have htr' : t * r ≤ r := by nlinarith
        exact mul_le_mul_of_nonneg_left htr' hwj
      | right k' =>
        rw [hωdef, Fin.append_right, Fin.append_right]
        induction k' using Fin.cases with
        | zero =>
          rw [hT, v.map_zero]
          exact le_top
        | succ j =>
          rw [Fin.cons_succ, hE j]
          refine le_trans (WithTop.coe_le_coe.2 ?_) (hzE j)
          calc ((q j : ℚ) : ℝ) * (t * r) = ((q j : ℝ) * t) * r := by ring
            _ ≤ ε j.succ * r := mul_le_mul_of_nonneg_right (hq2 j) hr
    have hb := logDropInduced_le_monomialIdeal _ k (v.comap π) (fun h => h0 (π h))
      (div_nonneg htr hKr.le) hzk (hc l)
    refine le_trans (le_of_eq ?_) hb
    congr 1
    push_cast
    field_simp
  by_contra hlt
  push Not at hlt
  obtain ⟨c0, hc0⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hc0] at hlt
  have hlt' : c0 < 1 * r := by exact_mod_cast hlt
  have hc0nn : 0 ≤ c0 := by
    have := h0 (π y)
    rw [← hc0] at this
    exact_mod_cast this
  have hrpos : 0 < r := by linarith
  have hdiv : c0 / r < 1 := by rw [div_lt_one hrpos]; linarith
  have ht0 : 0 < (c0 / r + 1) / 2 := by positivity
  have ht1 : (c0 / r + 1) / 2 < 1 := by linarith
  have hk := key _ ht0 ht1
  rw [← hc0, WithTop.coe_le_coe] at hk
  have he : (c0 / r + 1) / 2 * r = (c0 + r) / 2 := by field_simp
  rw [he] at hk
  linarith

private theorem logDropInduced_strata {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (π : R →+* S) (hπs : Function.Surjective π) {s : ℕ} (fam : Fin (s + 1) → R)
    (eS : Fin s → S) (hT : π (fam 0) = 0) (hE : ∀ j, π (fam j.succ) = eS j)
    (hπk : RingHom.ker π ≤ (Ideal.span {fam 0}).radical) :
    ∃ Φ : logStratum R fam ≃+* logStratum S eS, ∀ y, Φ (logStratumMk R fam y) = logStratumMk S eS (π y) := by
  have hspanE : Ideal.span (Set.range eS) = (Ideal.span (Set.range fam)).map π := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← hE j]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      induction k using Fin.cases with
      | zero => rw [hT]; exact zero_mem _
      | succ j => rw [hE j]; exact Ideal.subset_span ⟨j, rfl⟩
  let φ : R →+* logStratum S eS := (Ideal.Quotient.mk _).comp π
  have hφs : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp hπs
  have hker : (Ideal.span (Set.range fam)).radical = RingHom.ker φ := by
    have h1 : RingHom.ker φ = (Ideal.span (Set.range eS)).radical.comap π := by
      ext y
      simp only [φ, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_comap]
    rw [h1, Ideal.comap_radical, hspanE, Ideal.comap_map_of_surjective π hπs,
      ← RingHom.ker_eq_comap_bot]
    apply le_antisymm
    · exact Ideal.radical_mono le_sup_left
    · have hk : RingHom.ker π ≤ (Ideal.span (Set.range fam)).radical :=
        hπk.trans (Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem _).2
          (Ideal.subset_span ⟨0, rfl⟩)))
      calc (Ideal.span (Set.range fam) ⊔ RingHom.ker π).radical
          ≤ (Ideal.span (Set.range fam)).radical.radical :=
            Ideal.radical_mono (sup_le Ideal.le_radical hk)
        _ = _ := Ideal.radical_idem _
  exact ⟨(Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hφs), fun y => rfl⟩

private theorem logDropInduced_lift {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (π : R →+* S) (hπs : Function.Surjective π) {s : ℕ} (fam : Fin (s + 1) → R)
    (eS : Fin s → S) (hT : π (fam 0) = 0) (hE : ∀ j, π (fam j.succ) = eS j)
    (hπk : RingHom.ker π ≤ (Ideal.span {fam 0}).radical) (hmemT : fam 0 ∈ maximalIdeal R)
    {Ng : ℕ} (g : Gauge Ng) {m'' a'' f'' : ℕ} {x'' : Fin m'' → R} {Y'' : Fin a'' → R}
    {u'' : Fin f'' → R} {w'' : Fin a'' → ℚ} (hL'' : IsLogGermLift (e := fam) g x'' Y'' u'' w'')
    (hdimS : ringKrullDim S = ((a'' + f'' + s : ℕ) : WithBot ℕ∞)) :
    IsLogGermLift (e := eS) g (fun i => π (x'' i)) (fun j => π (Y'' j)) (fun k => π (u'' k)) w'' := by
  obtain ⟨hspan, _, hw, hψ, hx⟩ := hL''
  have hkerm : RingHom.ker π ≤ maximalIdeal R :=
    hπk.trans ((Ideal.IsPrime.radical_le_iff (maximalIdeal.isMaximal _).isPrime).2
      ((Ideal.span_singleton_le_iff_mem _).2 hmemT))
  have hmax : (maximalIdeal R).map π = maximalIdeal S := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective π hπs (maximalIdeal.isMaximal _) with h | h
    · exfalso
      have h1 : (1 : R) ∈ ((maximalIdeal R).map π).comap π := by
        rw [h, Ideal.comap_top]
        exact Submodule.mem_top
      rw [Ideal.comap_map_of_surjective π hπs, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hkerm] at h1
      exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h1)
    · exact IsLocalRing.eq_maximalIdeal h
  have hL1 : Ideal.span (Set.range (fun i => π (x'' i)) ∪ Set.range (fun j => π (Y'' j)) ∪
      Set.range (fun k => π (u'' k)) ∪ Set.range eS) = maximalIdeal S := by
    rw [← hmax, ← hspan]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨j, rfl⟩)
      · exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
      · exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
      · exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩)))
      · rw [SetLike.mem_coe, ← hE j]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨_, rfl⟩))
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
      · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
      · exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
      · exact Ideal.subset_span (Or.inl (Or.inr ⟨k, rfl⟩))
      · rw [SetLike.mem_coe, Ideal.mem_comap]
        induction k using Fin.cases with
        | zero => rw [hT]; exact zero_mem _
        | succ j => rw [hE j]; exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  obtain ⟨Φ, hΦ⟩ := logDropInduced_strata π hπs fam eS hT hE hπk
  have hinv : logInv1 S eS g = logInv1 R fam g := by
    unfold logInv1
    by_cases h : Nontrivial (logStratum R fam)
    · have h' : Nontrivial (logStratum S eS) := Φ.symm.toEquiv.nontrivial
      rw [dif_pos h, dif_pos h']
      exact ClassDDTransport.inv_eq Φ g
    · have h' : ¬ Nontrivial (logStratum S eS) := fun h' => h Φ.toEquiv.nontrivial
      rw [dif_neg h, dif_neg h']
  refine ⟨hL1, hdimS, hw, ?_, ?_⟩
  · rw [hinv]
    exact hψ
  · intro i
    have := logTransport_vl_map Φ _ (fun j => ((w'' j : ℚ) : ℝ)) 1 (hx i)
    simpa only [hΦ] using this

theorem logDropBridge_induced (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2))
    [IsLocalRing (logDropCone x Y e N nY nE)]
    (π : logDropRing x Y e N nY nE →+* logDropCone x Y e N nY nE) (hπs : Function.Surjective π)
    (hπ : ∀ z : logVertexAlgebra x Y e N nY nE, π (logDropMk x Y e N nY nE z) =
      logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ z)))
    (hπk : RingHom.ker π ≤
      (Ideal.span {logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0}).radical)
    (hdim : ringKrullDim (logDropRing x Y e N nY nE) = ringKrullDim D + 1)
    {m'' a'' f'' : ℕ} {x'' : Fin m'' → logDropRing x Y e N nY nE}
    {Y'' : Fin a'' → logDropRing x Y e N nY nE} {u'' : Fin f'' → logDropRing x Y e N nY nE}
    {w'' : Fin a'' → ℚ}
    (hL'' : IsLogGermLift (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g
      x'' Y'' u'' w'')
    {ε : Fin (s + 1) → ℝ}
    (hε : ε ∈ logOmega (e := logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
      x'' Y'' w'') :
    IsLogGermLift (e := logDropConeE x Y e N nY nE) g (fun i => π (x'' i)) (fun j => π (Y'' j))
        (fun k => π (u'' k)) w'' ∧
      (fun j => ε j.succ) ∈ logOmega (e := logDropConeE x Y e N nY nE) (fun i => π (x'' i))
        (fun j => π (Y'' j)) w'' := by
  have hT : π (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0) = 0 := by
    have h1 : logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) 0 =
        logDropMk x Y e N nY nE (logVertexT x Y e N nY nE) := by
      rw [logDropFamily, Fin.cons_zero]
      rfl
    rw [h1, hπ]
    have h2 : (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
        (logVertexT x Y e N nY nE)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [h2, map_zero, map_zero]
  have hE : ∀ j, π (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) j.succ) =
      logDropConeE x Y e N nY nE j := by
    intro j
    have h1 : logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE) j.succ =
        logDropMk x Y e N nY nE (logVertexE x Y e N nY nE j) := by
      rw [logDropFamily, Fin.cons_succ]
      rfl
    rw [h1, hπ]
    rfl
  have hdimC : ringKrullDim (logDropCone x Y e N nY nE) = ((a'' + f'' + s : ℕ) : WithBot ℕ∞) := by
    rw [(logDropBridge_isLogGerm hS).2.1]
    apply logDropInduced_dim_cancel
    rw [← hdim, hL''.2.1, ← Nat.add_assoc]
  have := hG.isReduced
  have := hG.isNoetherianRing
  refine ⟨logDropInduced_lift π hπs _ _ hT hE hπk (hG.mem_maximalIdeal 0) g hL'' hdimC,
    fun j => hε.1 j.succ, fun i => ?_⟩
  exact logDropInduced_omega π Y'' _ _ hT hE w'' (fun j => (hL''.2.2.1 j).1) ε hε.1 (x'' i) (hε.2 i)

theorem logDropBridge_componentStable (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)] (J : Ideal (logDropCone x Y e N nY nE))
    (hJ : ∀ τ : logDropCone x Y e N nY nE ≃+* logDropCone x Y e N nY nE,
      (∀ j, ∃ c : (logDropCone x Y e N nY nE)ˣ,
        τ (logDropConeE x Y e N nY nE j) = c * logDropConeE x Y e N nY nE j) →
      ∀ z ∈ J, τ z ∈ J)
    {z : logDropCone x Y e N nY nE} (hz : z ∈ J) (k : ℕ) :
    logDropConeMk x Y e N nY nE (coneComponent (logGrRedGrading x Y e N nY nE) k z) ∈ J := by
  exact dropBridgeHomog_componentStable hS J hJ hz k

theorem logDropBridge_classLift (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)]
    (hinv : logInv1 (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE) g = logInv1 D e g) :
    IsLogGermLift (e := logDropConeE x Y e N nY nE) g
      (fun i => logDropConeMk x Y e N nY nE (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)))
      (fun j => logDropConeMk x Y e N nY nE
        (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))
      (fun k => logDropConeMk x Y e N nY nE (algebraMap D (logGrRed x Y e N nY nE) (u k))) w := by
  exact logDropClassLift_lift hS hinv

theorem logDropBridge_homogeneous (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [IsLocalRing (logDropCone x Y e N nY nE)]
    (hinv : logInv1 (logDropCone x Y e N nY nE) (logDropConeE x Y e N nY nE) g = logInv1 D e g)
    {m₁ a₁ f₁ : ℕ} {x₁ : Fin m₁ → logDropCone x Y e N nY nE}
    {Y₁ : Fin a₁ → logDropCone x Y e N nY nE} {u₁ : Fin f₁ → logDropCone x Y e N nY nE}
    {w₁ : Fin a₁ → ℚ}
    (hL₁ : IsLogGermLift (e := logDropConeE x Y e N nY nE) g x₁ Y₁ u₁ w₁)
    {ε' : Fin s → ℝ} (hε' : ε' ∈ logOmega (e := logDropConeE x Y e N nY nE) x₁ Y₁ w₁) :
    ∃ (xc : Fin m → logGrRed x Y e N nY nE) (Yc : Fin a → logGrRed x Y e N nY nE),
      (∀ i, xc i ∈ logGrRedGrading x Y e N nY nE N) ∧
      (∀ j, Yc j ∈ logGrRedGrading x Y e N nY nE (nY j)) ∧
      (∀ i, xc i - logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ∈
        Ideal.span (Set.range (logGrRedE x Y e N nY nE))) ∧
      (∀ j, Yc j - logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ∈
        Ideal.span (Set.range (logGrRedE x Y e N nY nE))) ∧
      ε' ∈ logOmega (e := logDropConeE x Y e N nY nE)
        (fun i => logDropConeMk x Y e N nY nE (xc i))
        (fun j => logDropConeMk x Y e N nY nE (Yc j)) w := by
  exact dropBridgeHomog_main hS hL₁ hε' (logDropBridge_classLift hS hinv)

theorem logDropBridge_lift (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    (xc : Fin m → logGrRed x Y e N nY nE) (Yc : Fin a → logGrRed x Y e N nY nE)
    (hxc : ∀ i, xc i ∈ logGrRedGrading x Y e N nY nE N)
    (hYc : ∀ j, Yc j ∈ logGrRedGrading x Y e N nY nE (nY j))
    (hxe : ∀ i, xc i - logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ∈
      Ideal.span (Set.range (logGrRedE x Y e N nY nE)))
    (hYe : ∀ j, Yc j - logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ∈
      Ideal.span (Set.range (logGrRedE x Y e N nY nE)))
    {ε' : Fin s → ℝ} (hε'0 : ∀ j, 0 ≤ ε' j)
    (hlev : ∀ i, logDropConeMk x Y e N nY nE (xc i) ∈
      valuativeLevel (Fin.append (fun j => logDropConeMk x Y e N nY nE (Yc j))
        (logDropConeE x Y e N nY nE)) (Fin.append (fun j => (w j : ℝ)) ε') 1) :
    ∃ (x₁ : Fin m → D) (Y₁ : Fin a → D),
      IsLogConeSetting (e := e) g p₀ (d + 2) x₁ Y₁ u w N nY nE ∧
      IsDomain (logConeBase x₁ Y₁ e N nY nE) ∧
      ∀ i, logDropConeMk x₁ Y₁ e N nY nE
          (logGrRedMk x₁ Y₁ e N nY nE (logConeX x₁ Y₁ e N nY nE i)) ∈
        valuativeLevel (Fin.append (fun j => logDropConeMk x₁ Y₁ e N nY nE
            (logGrRedMk x₁ Y₁ e N nY nE (Ideal.Quotient.mk _ (logVertexY x₁ Y₁ e N nY nE j))))
          (logDropConeE x₁ Y₁ e N nY nE)) (Fin.append (fun j => (w j : ℝ)) ε') 1 := by
  exact logDropHomLift_lift hS xc Yc hxc hYc hxe hYe hε'0 hlev

end DropBridgeLift

end LargeCharacteristic.Mixed

end
