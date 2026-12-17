import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.StratumInv
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.Foundations.FiniteAlgebraRoots

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Compare

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem logCompareChange_anti {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (ω : Fin n → ℝ) {r r' : ℝ} (h : r' ≤ r) : valuativeLevel z ω r ≤ valuativeLevel z ω r' := by
  intro g hg v hv h0 t ht hz
  exact le_trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_right h ht)) (hg v hv h0 t ht hz)

theorem logCompareChange_val_prod {R : Type*} [CommRing R] (v : RealValuation R) {ι : Type*}
    (S : Finset ι) (h : ι → R) : v (∏ k ∈ S, h k) = ∑ k ∈ S, v (h k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, AddValuation.map_mul, ih]

theorem logCompareChange_prod_mem_level {R : Type*} [CommRing R] {a f : ℕ} (z : Fin a → R)
    (uu : Fin f → R) (ω : Fin a → ℝ) (b : Fin (a + f) → ℕ) (r : ℝ)
    (hb : r ≤ ∑ k, (b k : ℝ) * Fin.append ω (fun _ : Fin f => (0 : ℝ)) k) :
    ∏ k, Fin.append z uu k ^ b k ∈ valuativeLevel z ω r := by
  intro v hv h0 t ht hz
  rw [logCompareChange_val_prod]
  simp only [AddValuation.map_pow]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.sum_univ_add] at hb
  simp only [Fin.append_left, Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero] at hb
  have h1 : ((r * t : ℝ) : WithTop ℝ) ≤ ((∑ j, (b (Fin.castAdd f j) : ℝ) * (ω j * t) : ℝ) :
      WithTop ℝ) := by
    rw [WithTop.coe_le_coe]
    have : ∑ j, (b (Fin.castAdd f j) : ℝ) * (ω j * t) =
        (∑ j, (b (Fin.castAdd f j) : ℝ) * ω j) * t := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hb ht
  refine le_trans h1 (le_trans ?_ (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => nsmul_nonneg (h0 _) _)))
  rw [WithTop.coe_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← nsmul_eq_mul, WithTop.coe_nsmul]
  exact nsmul_le_nsmul_right (hz j) _

theorem logCompareChange_map_centre_le {R : Type*} [CommRing R] {k : Type*} [Field k] {a f : ℕ}
    (z : Fin a → R) (uu : Fin f → R) (ω : Fin a → ℝ)
    (hω : ∀ k, 0 ≤ Fin.append ω (fun _ : Fin f => (0 : ℝ)) k)
    (Φ : MvPowerSeries (Fin (a + f)) k →+* R)
    (hΦX : ∀ k, Φ (MvPowerSeries.X k) = Fin.append z uu k) (r : ℝ) :
    ((Centre.standard (Fin.append ω (fun _ : Fin f => (0 : ℝ))) hω).ideal r).map Φ ≤
      valuativeLevel z ω r := by
  rw [Centre.ideal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  show Φ (familyMonomial MvPowerSeries.X b) ∈ _
  simp only [familyMonomial, map_prod, map_pow, hΦX]
  exact logCompareChange_prod_mem_level z uu ω (fun k => b k) r hb

theorem logCompareChange_dIdeal [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hD : IsLogGerm D e p₀ N₀)
    [Nontrivial (logStratum D e)] (hDD : IsClassDD (logStratum D e))
    (hL : IsLogGermLift (e := e) g x Y u w) :
    ∃ Φ : MvPowerSeries (Fin (a + f)) (ResidueField (logStratum D e)) →+* logStratum D e,
      (∀ k, Φ (MvPowerSeries.X k) = Fin.append (fun j => logStratumMk D e (Y j))
        (fun i => logStratumMk D e (u i)) k) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → ClassDD.dIdeal (logStratum D e) g r =
        Ideal.span (Set.range fun i => logStratumMk D e (x i)) ⊔
          ((Centre.standard (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))
            (logStratumInv_weights_nonneg hL.2.2.1)).ideal r).map Φ := by
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hD.prime_residueChar⟩
  have := logStratumInv_residue_charP hD
  obtain ⟨ι, Φ, F, -, -, hΦX, hΦ, hsurj, hF, hadm⟩ :=
    logStratumInv_exists_data hD hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.2
  have hred := logStratumInv_isReductionProjection hD hDD hL.2.2.1 hL.2.2.2.2 hΦ hΦX hsurj
  have hle : a + f < Ng := by
    obtain ⟨n, hn, hdn, -⟩ := hD.equidimensional
    rw [hL.2.1] at hdn
    have : a + f + s = n := by exact_mod_cast hdn
    omega
  have hdim : ringKrullDim (logStratum D e) < Ng := by
    rw [logStratumInv_ringKrullDim hD hL.2.1]
    exact_mod_cast hle
  have hinv : ENNReal.ofReal (g.psi (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ))))
      ≤ ClassDD.inv (logStratum D e) g := by
    rw [logStratumInv_psi_append g _ (fun j => by exact_mod_cast (hL.2.2.1 j).1.le) hle.le,
      hL.2.2.2.1]
    exact le_of_eq (dif_pos ‹_›)
  refine ⟨Φ, hΦX, fun r hr hr1 => ?_⟩
  rw [ClassDD.dIdeal_eq_of_admissible hDD g hg hdim hred hsurj hF hadm hinv hr hr1]
  congr 2
  apply congrArg Set.range
  funext i
  simp

theorem logCompareChange_stratum [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D}
    {u' : Fin f' → D} {w' : Fin a' → ℚ} (hL' : IsLogGermLift (e := e) g x' Y' u' w') :
    (∀ i, logStratumMk D e (x i) ∈
      valuativeLevel (fun j => logStratumMk D e (Y' j)) (fun j => (w' j : ℝ)) 1) ∧
    ∀ j, logStratumMk D e (Y j) ∈
      valuativeLevel (fun j => logStratumMk D e (Y' j)) (fun j => (w' j : ℝ)) (w j) := by
  obtain ⟨hnt, hDD⟩ := logStratum_isClassDD hD
  obtain ⟨Φ, hΦX, hdI⟩ := logCompareChange_dIdeal g hNg hg hD hDD hL
  obtain ⟨Φ', hΦX', hdI'⟩ := logCompareChange_dIdeal g hNg hg hD hDD hL'
  have hle : ∀ r : ℝ, 0 < r → r ≤ 1 → ClassDD.dIdeal (logStratum D e) g r ≤
      valuativeLevel (fun j => logStratumMk D e (Y' j)) (fun j => (w' j : ℝ)) r := by
    intro r hr hr1
    rw [hdI' r hr hr1]
    refine sup_le ?_ (logCompareChange_map_centre_le _ _ _ _ Φ' hΦX' r)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact logCompareChange_anti _ _ hr1 (hL'.2.2.2.2 i)
  refine ⟨fun i => hle 1 one_pos le_rfl ?_, fun j => ?_⟩
  · rw [hdI 1 one_pos le_rfl]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  · have hw0 : (0 : ℝ) < w j := by exact_mod_cast (hL.2.2.1 j).1
    have hw1 : (w j : ℝ) ≤ 1 := by exact_mod_cast (hL.2.2.1 j).2
    refine hle (w j) hw0 hw1 ?_
    rw [hdI (w j) hw0 hw1]
    refine Ideal.mem_sup_right ?_
    have hX := (Centre.standard (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))
      (logStratumInv_weights_nonneg hL.2.2.1) : Centre (Fin (a + f))
        (ResidueField (logStratum D e))).Y_mem_ideal (Fin.castAdd f j)
    have hY : logStratumMk D e (Y j) = Φ (MvPowerSeries.X (Fin.castAdd f j)) := by
      rw [hΦX, Fin.append_left]
    rw [hY]
    refine Ideal.mem_map_of_mem Φ ?_
    have hw : Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)) (Fin.castAdd f j) =
        (w j : ℝ) := Fin.append_left _ _ _
    change MvPowerSeries.X (Fin.castAdd f j) ∈ _ at hX
    change _ ∈ Centre.ideal _ (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ))
      (Fin.castAdd f j)) at hX
    rw [hw] at hX
    exact hX

theorem logCompareChange_nat_of_den_dvd {q : ℚ} (hq : 0 ≤ q) {N' : ℕ} (hN' : 0 < N')
    (h : q.den ∣ N') : ∃ n : ℕ, q = (n : ℚ) / N' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨q.num.toNat * c, ?_⟩
  have hnum : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  have hc0 : (c : ℚ) ≠ 0 := by
    rintro h0
    have : c = 0 := by exact_mod_cast h0
    rw [this, mul_zero] at hc
    omega
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [hc]
  push_cast
  rw [hnum]
  nth_rewrite 1 [← Rat.num_div_den q]
  field_simp

theorem logCompareChange_equation (hD : IsLogGerm D e p₀ N₀) {a' : ℕ} (Y' : Fin a' → D)
    (w' : Fin a' → ℚ) (hw' : ∀ j, 0 ≤ w' j) {lam : ℚ} (hlam : 0 ≤ lam) (g₀ : D)
    (hg₀ : logStratumMk D e g₀ ∈
      valuativeLevel (fun j => logStratumMk D e (Y' j)) (fun j => (w' j : ℝ)) (lam : ℝ)) :
    ∃ (N' k : ℕ) (n' : Fin a' → ℕ), 0 < N' ∧ lam = (k : ℚ) / N' ∧
      (∀ j, w' j = (n' j : ℚ) / N') ∧ ∃ (M : ℕ) (c : ℕ → D), 1 ≤ M ∧
        (∀ l, c l ∈ valuativeMonomialIdeal Y' n' (l * k)) ∧
        g₀ ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g₀ ^ (M - l) ∈ (Ideal.span (Set.range e)).radical := by
  have := hD.isNoetherianRing
  have := logStratumInv_isReduced (D := D) (e := e)
  set N' : ℕ := (∏ j, (w' j).den) * lam.den with hN'
  have hN'pos : 0 < N' := Nat.mul_pos (Finset.prod_pos fun j _ => (w' j).den_pos) lam.den_pos
  have hwn : ∀ j, ∃ n : ℕ, w' j = (n : ℚ) / N' := fun j =>
    logCompareChange_nat_of_den_dvd (hw' j) hN'pos
      (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  choose n' hn' using hwn
  obtain ⟨k, hk⟩ := logCompareChange_nat_of_den_dvd hlam hN'pos (Dvd.intro_left _ rfl)
  have hN'R : (0 : ℝ) < N' := by exact_mod_cast hN'pos
  have hscale : valuativeLevel (fun j => logStratumMk D e (Y' j)) (fun j => (w' j : ℝ)) (lam : ℝ) =
      valuativeLevel (fun j => logStratumMk D e (Y' j)) (fun j => (n' j : ℝ)) (k : ℝ) := by
    have h1 : (fun j => (w' j : ℝ)) = (1 / (N' : ℝ)) • fun j => (n' j : ℝ) := by
      funext j
      rw [hn' j]
      simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [h1, valuativeLevel_smul_weights _ _ _ (by positivity), hk]
    congr 1
    push_cast
    field_simp
  rw [hscale] at hg₀
  obtain ⟨M, c, hM, hc, heq⟩ := (valuativeLevel_iff_equation _ _ _ _).1 hg₀
  have hlift : ∀ l, ∃ c' ∈ valuativeMonomialIdeal Y' n' (l * k), logStratumMk D e c' = c l := by
    intro l
    have hmap : valuativeMonomialIdeal (fun j => logStratumMk D e (Y' j)) n' (l * k) =
        (valuativeMonomialIdeal Y' n' (l * k)).map (logStratumMk D e) := by
      rw [valuativeMonomialIdeal, valuativeMonomialIdeal, Ideal.map_span]
      congr 1
      ext z
      constructor
      · rintro ⟨β, hβ, rfl⟩
        exact ⟨_, ⟨β, hβ, rfl⟩, by simp [map_prod, map_pow]⟩
      · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
        exact ⟨β, hβ, by simp [map_prod, map_pow]⟩
    have := hc l
    rw [hmap] at this
    exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 this
  choose c' hc' hc'eq using hlift
  refine ⟨N', k, n', hN'pos, hk, hn', M, c', hM, hc', ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have : logStratumMk D e (g₀ ^ M + ∑ l ∈ Finset.Icc 1 M, c' l * g₀ ^ (M - l)) =
      logStratumMk D e g₀ ^ M + ∑ l ∈ Finset.Icc 1 M, c l * logStratumMk D e g₀ ^ (M - l) := by
    simp only [map_add, map_sum, map_mul, map_pow, hc'eq]
  exact this.trans heq

theorem logCompareChange_filt_top (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    {r : ℝ} (hr : r ≤ 0) : logFiltration (e := e) x Y w ε r = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  apply Ideal.subset_span
  exact ⟨0, 0, 0, by simpa using hr, by simp⟩

theorem logCompareChange_filt_anti (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {r r' : ℝ} (h : r ≤ r') :
    logFiltration (e := e) x Y w ε r' ≤ logFiltration (e := e) x Y w ε r :=
  Ideal.span_mono fun _ ⟨α, β, γ, hr, hg⟩ => ⟨α, β, γ, h.trans hr, hg⟩

theorem logCompareChange_filt_mul (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (r₁ r₂ : ℝ) :
    logFiltration (e := e) x Y w ε r₁ * logFiltration (e := e) x Y w ε r₂ ≤
      logFiltration (e := e) x Y w ε (r₁ + r₂) := by
  unfold logFiltration
  rw [Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨_, ⟨α, β, γ, h₁, rfl⟩, _, ⟨α', β', γ', h₂, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨α + α', β + β', γ + γ', ?_, ?_⟩
  · simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring

theorem logCompareChange_prod_single {R : Type*} [CommMonoid R] {n : ℕ} (z : Fin n → R)
    (i : Fin n) : ∏ k, z k ^ (Pi.single i 1 : Fin n → ℕ) k = z i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem logCompareChange_x_mem (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (i : Fin m) : x i ∈ logFiltration (e := e) x Y w ε 1 :=
  Ideal.subset_span ⟨Pi.single i 1, 0, 0, by
    simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp, by rw [logCompareChange_prod_single]; simp⟩

theorem logCompareChange_Y_mem (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (j : Fin a) : Y j ∈ logFiltration (e := e) x Y w ε (w j) :=
  Ideal.subset_span ⟨0, Pi.single j 1, 0, by
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_mul, add_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp, by rw [logCompareChange_prod_single]; simp⟩

theorem logCompareChange_e_mem (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (j : Fin s) : e j ∈ logFiltration (e := e) x Y w ε (ε j) :=
  Ideal.subset_span ⟨0, 0, Pi.single j 1, by
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_mul, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp, by rw [logCompareChange_prod_single]; simp⟩

theorem logCompareChange_coeff_mem (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (w : Fin a → ℚ) (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N) {b : Laurent D 1}
    (hb : b ∈ logVertexAlgebra x Y e N nY nE) (d : Fin 1 → ℤ) :
    b.coeff d ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (-(d 0 : ℝ) / N) := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hlev : ∀ (d' l : Fin 1 → ℤ) (r : ℝ), l = d' → (-(l 0 : ℝ) / N = r) →
      ∀ z, z ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) r →
        z ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (-(d' 0 : ℝ) / N) := by
    rintro d' l r rfl rfl z hz
    exact hz
  unfold logVertexAlgebra at hb
  induction hb using Algebra.adjoin_induction generalizing d with
  | mem z hz =>
    rcases hz with ((hT | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hT
      subst hT
      simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · rw [logCompareChange_filt_top]
        · exact Submodule.mem_top
        · rw [← h]
          simp only [Pi.single_eq_same, Int.cast_one]
          exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hNR.le
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · refine hlev _ _ 1 h ?_ _ (logCompareChange_x_mem (e := e) x Y w _ i)
        simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
        exact div_self hNR.ne'
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · refine hlev _ _ (w j) h ?_ _ (logCompareChange_Y_mem (e := e) x Y w _ j)
        simp only [Int.cast_neg, Int.cast_natCast, neg_neg, hw j]
        push_cast
        rfl
      · exact zero_mem _
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · refine hlev _ _ ((nE j : ℝ) / N) h ?_ _ (logCompareChange_e_mem (e := e) x Y w _ j)
        simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
      · exact zero_mem _
  | algebraMap c =>
    rw [AddMonoidAlgebra.coe_algebraMap]
    simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [logCompareChange_filt_top]
      · exact Submodule.mem_top
      · rw [← h]
        simp
    · exact zero_mem _
  | add b c _ _ hb hc =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hb d) (hc d)
  | mul b c _ _ hb hc =>
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Ideal.sum_mem _ fun d₁ _ => ?_
    rw [Finsupp.sum]
    refine Ideal.sum_mem _ fun d₂ _ => ?_
    split_ifs with h
    · have hmul := logCompareChange_filt_mul (e := e) x Y w (fun j => (nE j : ℝ) / N)
        (-(d₁ 0 : ℝ) / N) (-(d₂ 0 : ℝ) / N) (Ideal.mul_mem_mul (hb d₁) (hc d₂))
      refine hlev _ _ _ h ?_ _ hmul
      rw [Pi.add_apply]
      push_cast
      ring
    · exact zero_mem _

theorem logCompareChange_prod_monomial {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → Fin 1 → ℤ)
    (r : Fin n → R) (k : Fin n → ℕ) :
    ∏ i, (Laurent.monomial (d i) (r i) : Laurent R 1) ^ k i =
      Laurent.monomial (∑ i, k i • d i) (∏ i, r i ^ k i) := by
  simp only [Laurent.monomial, AddMonoidAlgebra.single_pow]
  rw [AddMonoidAlgebra.prod_single]

theorem logCompareChange_monomial_mem (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (w : Fin a → ℚ) (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N) (k : ℕ) {z : D}
    (hz : z ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((k : ℝ) / N)) :
    Laurent.monomial (fun _ => -(k : ℤ)) z ∈ logVertexAlgebra x Y e N nY nE := by
  classical
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  induction hz using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, β, γ, hr, rfl⟩ := hg
    set S : ℕ := N * ∑ i, α i + ∑ j, β j * nY j + ∑ j, γ j * nE j with hS
    have hkS : k ≤ S := by
      have h1 : (k : ℝ) ≤ N * (∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) +
          ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N)) := by
        rw [div_le_iff₀ hNR] at hr
        linarith
      have h2 : (N : ℝ) * (∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) +
          ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N)) = (S : ℝ) := by
        rw [hS]
        push_cast
        simp only [hw]
        push_cast
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp
        · refine Finset.sum_congr rfl fun j _ => ?_
          field_simp
      rw [h2] at h1
      exact_mod_cast h1
    have hmemX : ∀ i, (Laurent.monomial (fun _ => -(N : ℤ)) (x i) : Laurent D 1) ∈
        logVertexAlgebra x Y e N nY nE := fun i => (logVertexX x Y e N nY nE i).2
    have hmemY : ∀ j, (Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j) : Laurent D 1) ∈
        logVertexAlgebra x Y e N nY nE := fun j => (logVertexY x Y e N nY nE j).2
    have hmemE : ∀ j, (Laurent.monomial (fun _ => -(nE j : ℤ)) (e j) : Laurent D 1) ∈
        logVertexAlgebra x Y e N nY nE := fun j => (logVertexE x Y e N nY nE j).2
    have hmemT : (Laurent.tau 0 : Laurent D 1) ∈ logVertexAlgebra x Y e N nY nE :=
      (logVertexT x Y e N nY nE).2
    have hP : (∏ i, (Laurent.monomial (fun _ => -(N : ℤ)) (x i) : Laurent D 1) ^ α i) *
        (∏ j, (Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j) : Laurent D 1) ^ β j) *
        (∏ j, (Laurent.monomial (fun _ => -(nE j : ℤ)) (e j) : Laurent D 1) ^ γ j) *
        (Laurent.tau 0 : Laurent D 1) ^ (S - k) ∈ logVertexAlgebra x Y e N nY nE :=
      mul_mem (mul_mem (mul_mem (prod_mem fun i _ => pow_mem (hmemX i) _)
        (prod_mem fun j _ => pow_mem (hmemY j) _)) (prod_mem fun j _ => pow_mem (hmemE j) _))
        (pow_mem hmemT _)
    convert hP using 1
    rw [logCompareChange_prod_monomial, logCompareChange_prod_monomial,
      logCompareChange_prod_monomial]
    simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.single_mul_single, mul_one, one_pow]
    congr 1
    funext t
    have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same]
    simp only [nsmul_eq_mul, mul_neg, Finset.sum_neg_distrib, mul_one]
    have hSk : ((S - k : ℕ) : ℤ) = (S : ℤ) - k := Nat.cast_sub hkS
    rw [← Finset.sum_mul, hSk, hS]
    push_cast
    ring
  | zero =>
    simp only [Laurent.monomial, AddMonoidAlgebra.single_zero]
    exact zero_mem _
  | add z₁ z₂ _ _ h₁ h₂ =>
    simp only [Laurent.monomial, AddMonoidAlgebra.single_add] at h₁ h₂ ⊢
    exact add_mem h₁ h₂
  | smul c z _ h =>
    have : (Laurent.monomial (fun _ => -(k : ℤ)) (c • z) : Laurent D 1) =
        algebraMap D (Laurent D 1) c * Laurent.monomial (fun _ => -(k : ℤ)) z := by
      simp only [Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add,
        smul_eq_mul]
    rw [this]
    exact mul_mem (Subalgebra.algebraMap_mem _ c) h

theorem logCompareChange_val_filt (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (v : RealValuation D) (h0 : ∀ y, 0 ≤ v y) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ i, ((t : ℝ) : WithTop ℝ) ≤ v (x i))
    (hY : ∀ j, (((w j : ℝ) * t : ℝ) : WithTop ℝ) ≤ v (Y j))
    (he : ∀ j, ((ε j * t : ℝ) : WithTop ℝ) ≤ v (e j)) {r : ℝ} {f : D}
    (hf : f ∈ logFiltration (e := e) x Y w ε r) : ((r * t : ℝ) : WithTop ℝ) ≤ v f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, β, γ, hr, rfl⟩ := hg
    rw [AddValuation.map_mul, AddValuation.map_mul, logCompareChange_val_prod,
      logCompareChange_val_prod, logCompareChange_val_prod]
    simp only [AddValuation.map_pow]
    have h1 : ((r * t : ℝ) : WithTop ℝ) ≤
        ((∑ i, (α i : ℝ) * t + ∑ j, (β j : ℝ) * ((w j : ℝ) * t) + ∑ j, (γ j : ℝ) * (ε j * t) : ℝ) :
          WithTop ℝ) := by
      rw [WithTop.coe_le_coe]
      have : ∑ i, (α i : ℝ) * t + ∑ j, (β j : ℝ) * ((w j : ℝ) * t) +
          ∑ j, (γ j : ℝ) * (ε j * t) =
          (∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ε j) * t := by
        simp only [add_mul, Finset.sum_mul]
        congr 1
        · congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hr ht
    refine le_trans h1 ?_
    rw [WithTop.coe_add, WithTop.coe_add, WithTop.coe_sum, WithTop.coe_sum, WithTop.coe_sum]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [← nsmul_eq_mul, WithTop.coe_nsmul]
      exact nsmul_le_nsmul_right (hx i) _
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [← nsmul_eq_mul, WithTop.coe_nsmul]
      exact nsmul_le_nsmul_right (hY i) _
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [← nsmul_eq_mul, WithTop.coe_nsmul]
      exact nsmul_le_nsmul_right (he i) _
  | zero =>
    rw [AddValuation.map_zero]
    exact le_top
  | add f₁ f₂ _ _ h₁ h₂ =>
    exact le_trans (le_min h₁ h₂) (AddValuation.map_add v f₁ f₂)
  | smul c f _ h =>
    rw [smul_eq_mul, AddValuation.map_mul]
    exact le_trans h (le_add_of_nonneg_left (h0 c))

theorem logCompareChange_val_sum_gt (v : RealValuation D) {ι : Type*} (S : Finset ι) (g : ι → D)
    (B : ℝ) (h : ∀ i ∈ S, ((B : ℝ) : WithTop ℝ) < v (g i)) :
    ((B : ℝ) : WithTop ℝ) < v (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, AddValuation.map_zero]
    exact WithTop.coe_lt_top _
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_lt_of_le (lt_min (h i (Finset.mem_insert_self i S))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))) (AddValuation.map_add v _ _)

theorem logCompareChange_add_lt {A B : ℝ} {p q : WithTop ℝ} (hp : (A : WithTop ℝ) < p)
    (hq : (B : WithTop ℝ) ≤ q) : ((A + B : ℝ) : WithTop ℝ) < p + q := by
  induction p using WithTop.recTopCoe with
  | top => rw [top_add]; exact WithTop.coe_lt_top _
  | coe p =>
    induction q using WithTop.recTopCoe with
    | top => rw [add_top]; exact WithTop.coe_lt_top _
    | coe q =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      rw [WithTop.coe_lt_coe] at hp
      rw [WithTop.coe_le_coe] at hq
      linarith

theorem logCompareChange_val_gt (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (v : RealValuation D) (h0 : ∀ y, 0 ≤ v y) {t : ℝ} (ht : 0 < t)
    (hx : ∀ i, ((t : ℝ) : WithTop ℝ) ≤ v (x i))
    (hY : ∀ j, (((w j : ℝ) * t : ℝ) : WithTop ℝ) ≤ v (Y j))
    (he : ∀ j, ((((nE j : ℝ) / N) * t : ℝ) : WithTop ℝ) < v (e j)) {q : ℕ} {ρ : D}
    (hρF : ρ ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((q : ℝ) / N))
    (hρe : ρ ∈ (Ideal.span (Set.range e)).radical) :
    (((q : ℝ) / N * t : ℝ) : WithTop ℝ) < v ρ := by
  classical
  have hN : 0 < N := hS.N_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hw := hS.w_eq
  have hpow : ∀ n : ℕ, ρ ^ n ∈
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (((n * q : ℕ) : ℝ) / N) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, logCompareChange_filt_top]
      · exact Submodule.mem_top
      · simp
    | succ n ih =>
      rw [pow_succ]
      have := logCompareChange_filt_mul (e := e) x Y w (fun j => (nE j : ℝ) / N) _ _
        (Ideal.mul_mem_mul ih hρF)
      convert this using 2
      push_cast
      ring
  obtain ⟨K, hK⟩ := hρe
  have hK' : ρ ^ (K + 1) ∈ Ideal.span (Set.range e) := by
    rw [pow_succ]; exact Ideal.mul_mem_right _ _ hK
  set k : ℕ := (K + 1) * q with hk
  have hbB := logCompareChange_monomial_mem (nE := nE) x Y e w hN hw k (hpow (K + 1))
  set bB : logVertexAlgebra x Y e N nY nE :=
    ⟨Laurent.monomial (fun _ => -(k : ℤ)) (ρ ^ (K + 1)), hbB⟩ with hbBdef
  have hsat : ∀ Q : Ideal (logVertexAlgebra x Y e N nY nE), Q.IsPrime →
      logVertexT x Y e N nY nE ∈ Q → (∀ j, logVertexE x Y e N nY nE j ∈ Q) → bB ∈ Q := by
    intro Q hQ hT hJ
    apply logCone_saturation_le hS.toIsLogConeData Finset.univ Q hT (fun j _ => hJ j)
    rw [Ideal.mem_comap]
    show Laurent.monomial (fun _ => -(k : ℤ)) (ρ ^ (K + 1)) ∈ _
    have hsplit : (Laurent.monomial (fun _ => -(k : ℤ)) (ρ ^ (K + 1)) : Laurent D 1) =
        Laurent.monomial (fun _ => -(k : ℤ)) 1 * algebraMap D (Laurent D 1) (ρ ^ (K + 1)) := by
      simp only [Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
        Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      funext t
      simp
    rw [hsplit]
    refine Ideal.mul_mem_left _ _ ?_
    have hmap := Ideal.mem_map_of_mem (algebraMap D (Laurent D 1)) hK'
    rw [Ideal.map_span] at hmap
    refine (Ideal.span_mono ?_) hmap
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), ?_⟩
    simp only [Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  set I₀ : Ideal (logVertexAlgebra x Y e N nY nE) := Ideal.span
    (insert (logVertexT x Y e N nY nE) (Set.range (logVertexE x Y e N nY nE))) with hI₀
  have hrad : bB ∈ I₀.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro Q ⟨hle, hQ⟩
    exact hsat Q hQ (hle (Ideal.subset_span (Set.mem_insert _ _)))
      (fun j => hle (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
  obtain ⟨R, hR⟩ := hrad
  have hR' : bB ^ (R + 1) ∈ I₀ := by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hR
  rw [hI₀, Ideal.span_insert] at hR'
  obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := Submodule.mem_sup.mp hR'
  obtain ⟨a₀, rfl⟩ := Ideal.mem_span_singleton'.mp hz₁
  obtain ⟨c', hc'⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hz₂

  have hL : ((bB ^ (R + 1) : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      (a₀ : Laurent D 1) * Laurent.tau 0 +
        ∑ j, (c' j : Laurent D 1) * Laurent.monomial (fun _ => -(nE j : ℤ)) (e j) := by
    rw [← hsum, ← hc']
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum]
    rfl
  set d₀ : Fin 1 → ℤ := fun _ => -((k * (R + 1) : ℕ) : ℤ) with hd₀
  have hlhs : ((bB ^ (R + 1) : logVertexAlgebra x Y e N nY nE) : Laurent D 1).coeff d₀ =
      ρ ^ ((K + 1) * (R + 1)) := by
    rw [SubmonoidClass.coe_pow]
    show ((Laurent.monomial (fun _ => -(k : ℤ)) (ρ ^ (K + 1)) : Laurent D 1) ^ (R + 1)).coeff d₀ = _
    simp only [Laurent.monomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rw [if_pos, ← pow_mul]
    funext t
    simp only [hd₀, Pi.smul_apply]
    push_cast
    ring

  have hT : ((a₀ : Laurent D 1) * Laurent.tau 0).coeff d₀ =
      (a₀ : Laurent D 1).coeff (-(Pi.single 0 1) + d₀) := by
    rw [mul_comm, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  have hE : ∀ j, ((c' j : Laurent D 1) * Laurent.monomial (fun _ => -(nE j : ℤ)) (e j)).coeff d₀ =
      e j * (c' j : Laurent D 1).coeff (-(fun _ => -(nE j : ℤ)) + d₀) := by
    intro j
    rw [mul_comm, Laurent.monomial, AddMonoidAlgebra.coeff_single_mul_apply]
  have hcoeff := congrArg (fun z : Laurent D 1 => z.coeff d₀) hL
  rw [hlhs, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hT] at hcoeff
  have hsumc : (∑ j, (c' j : Laurent D 1) * Laurent.monomial (fun _ => -(nE j : ℤ)) (e j)).coeff d₀ =
      ∑ j, e j * (c' j : Laurent D 1).coeff (-(fun _ => -(nE j : ℤ)) + d₀) := by
    rw [← Finset.sum_congr rfl fun j _ => hE j]
    induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hsumc] at hcoeff

  set B : ℝ := ((k * (R + 1) : ℕ) : ℝ) / N * t with hB
  have hT1 : ((B : ℝ) : WithTop ℝ) < v ((a₀ : Laurent D 1).coeff (-(Pi.single 0 1) + d₀)) := by
    have hmem := logCompareChange_coeff_mem (nE := nE) x Y e w hN hw a₀.2 (-(Pi.single 0 1) + d₀)
    have hv := logCompareChange_val_filt (e := e) x Y w _ v h0 ht.le hx hY
      (fun j => le_of_lt (he j)) hmem
    refine lt_of_lt_of_le ?_ hv
    rw [WithTop.coe_lt_coe, hB]
    simp only [hd₀, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hNR]
    nlinarith
  have hE1 : ∀ j, ((B : ℝ) : WithTop ℝ) <
      v (e j * (c' j : Laurent D 1).coeff (-(fun _ => -(nE j : ℤ)) + d₀)) := by
    intro j
    have hmem := logCompareChange_coeff_mem (nE := nE) x Y e w hN hw (c' j).2
      (-(fun _ => -(nE j : ℤ)) + d₀)
    have hv := logCompareChange_val_filt (e := e) x Y w _ v h0 ht.le hx hY
      (fun j => le_of_lt (he j)) hmem
    rw [AddValuation.map_mul]
    have := logCompareChange_add_lt (he j) hv
    refine lt_of_le_of_lt (le_of_eq ?_) this
    rw [hB]
    congr 1
    simp only [hd₀, Pi.add_apply, Pi.neg_apply, neg_neg]
    push_cast
    field_simp
    ring
  have hρv : ((B : ℝ) : WithTop ℝ) < v (ρ ^ ((K + 1) * (R + 1))) := by
    rw [hcoeff]
    exact lt_of_lt_of_le (lt_min hT1 (logCompareChange_val_sum_gt v _ _ B fun j _ => hE1 j))
      (AddValuation.map_add v _ _)
  rw [AddValuation.map_pow] at hρv
  induction h : v ρ using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top _
  | coe r₀ =>
    rw [h, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul] at hρv
    rw [WithTop.coe_lt_coe]
    have hpos : (0 : ℝ) < ((K + 1) * (R + 1) : ℕ) := by positivity
    rw [hB, hk] at hρv
    push_cast at hρv hpos
    have : ((K : ℝ) + 1) * ((R : ℝ) + 1) * ((q : ℝ) / N * t) <
        ((K : ℝ) + 1) * ((R : ℝ) + 1) * r₀ := by
      calc ((K : ℝ) + 1) * ((R : ℝ) + 1) * ((q : ℝ) / N * t) =
          ((K : ℝ) + 1) * q * ((R : ℝ) + 1) / N * t := by ring
        _ < _ := hρv
    exact lt_of_mul_lt_mul_left this hpos.le

theorem logCompareChange_filt_pow (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {r : ℝ} {z : D} (hz : z ∈ logFiltration (e := e) x Y w ε r) (n : ℕ) :
    z ^ n ∈ logFiltration (e := e) x Y w ε (n * r) := by
  induction n with
  | zero =>
    rw [pow_zero, logCompareChange_filt_top]
    · exact Submodule.mem_top
    · simp
  | succ n ih =>
    rw [pow_succ]
    have := logCompareChange_filt_mul (e := e) x Y w ε _ _ (Ideal.mul_mem_mul ih hz)
    convert this using 2
    push_cast
    ring

theorem logCompareChange_filt_prod (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {n : ℕ} (z : Fin n → D) (r : Fin n → ℝ)
    (hz : ∀ j, z j ∈ logFiltration (e := e) x Y w ε (r j)) (β : Fin n → ℕ) :
    ∏ j, z j ^ β j ∈ logFiltration (e := e) x Y w ε (∑ j, (β j : ℝ) * r j) := by
  classical
  have key : ∀ S : Finset (Fin n),
      ∏ j ∈ S, z j ^ β j ∈ logFiltration (e := e) x Y w ε (∑ j ∈ S, (β j : ℝ) * r j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, logCompareChange_filt_top]
      · exact Submodule.mem_top
      · exact le_rfl
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact logCompareChange_filt_mul (e := e) x Y w ε _ _
        (Ideal.mul_mem_mul (logCompareChange_filt_pow (e := e) x Y w ε (hz j) (β j)) ih)
  exact key Finset.univ

theorem logCompareChange_monomialIdeal_le (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {a' : ℕ} (Y' : Fin a' → D) (n' : Fin a' → ℕ) {N' : ℕ} (hN' : 0 < N')
    (hY' : ∀ j, Y' j ∈ logFiltration (e := e) x Y w ε ((n' j : ℝ) / N')) (K : ℕ) :
    valuativeMonomialIdeal Y' n' K ≤ logFiltration (e := e) x Y w ε ((K : ℝ) / N') := by
  have hN'R : (0 : ℝ) < N' := by exact_mod_cast hN'
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  refine logCompareChange_filt_anti (e := e) x Y w ε ?_
    (logCompareChange_filt_prod (e := e) x Y w ε Y' _ hY' β)
  have h1 : (K : ℝ) ≤ ∑ i, (n' i : ℝ) * (β i : ℝ) := by exact_mod_cast hβ
  rw [div_le_iff₀ hN'R, Finset.sum_mul]
  refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  field_simp

theorem logCompareChange_val_monomialIdeal {a' : ℕ} (Y' : Fin a' → D) (n' : Fin a' → ℕ)
    {N' : ℕ} (hN' : 0 < N') (v : RealValuation D) (h0 : ∀ y, 0 ≤ v y) {t : ℝ} (ht : 0 ≤ t)
    (hY' : ∀ j, ((((n' j : ℝ) / N') * t : ℝ) : WithTop ℝ) ≤ v (Y' j)) (K : ℕ) {c : D}
    (hc : c ∈ valuativeMonomialIdeal Y' n' K) : ((((K : ℝ) / N') * t : ℝ) : WithTop ℝ) ≤ v c := by
  have hN'R : (0 : ℝ) < N' := by exact_mod_cast hN'
  induction hc using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨β, hβ, rfl⟩ := hz
    rw [logCompareChange_val_prod]
    simp only [AddValuation.map_pow]
    have h1 : ((((K : ℝ) / N') * t : ℝ) : WithTop ℝ) ≤
        ((∑ j, (β j : ℝ) * (((n' j : ℝ) / N') * t) : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_le_coe]
      have h2 : (K : ℝ) ≤ ∑ i, (n' i : ℝ) * (β i : ℝ) := by exact_mod_cast hβ
      have h3 : ∑ j, (β j : ℝ) * (((n' j : ℝ) / N') * t) =
          (∑ i, (n' i : ℝ) * (β i : ℝ)) / N' * t := by
        rw [Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 hN'R.le) ht
    refine le_trans h1 ?_
    rw [WithTop.coe_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← nsmul_eq_mul, WithTop.coe_nsmul]
    exact nsmul_le_nsmul_right (hY' j) _
  | zero => rw [AddValuation.map_zero]; exact le_top
  | add f₁ f₂ _ _ h₁ h₂ => exact le_trans (le_min h₁ h₂) (AddValuation.map_add v f₁ f₂)
  | smul c f _ h =>
    rw [smul_eq_mul, AddValuation.map_mul]
    exact le_trans h (le_add_of_nonneg_left (h0 c))

theorem logCompareChange_no_tight (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    {a' : ℕ} (Y' : Fin a' → D) (w' : Fin a' → ℚ) (hw' : ∀ j, 0 ≤ w' j)
    (hY'F : ∀ j, Y' j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (w' j))
    (v : RealValuation D) (h0 : ∀ y, 0 ≤ v y) {t₁ t : ℝ} (ht₁ : 0 < t₁) (htt : t₁ < t)
    (hx₁ : ∀ i, ((t₁ : ℝ) : WithTop ℝ) ≤ v (x i))
    (hY₁ : ∀ j, (((w j : ℝ) * t₁ : ℝ) : WithTop ℝ) ≤ v (Y j))
    (he₁ : ∀ j, ((((nE j : ℝ) / N) * t₁ : ℝ) : WithTop ℝ) < v (e j))
    (hY't : ∀ j, (((w' j : ℝ) * t : ℝ) : WithTop ℝ) ≤ v (Y' j))
    (g₀ : D) {lam : ℚ} (hlam : 0 < lam) (q : ℕ) (hq : (q : ℝ) / N = lam)
    (hg₀F : g₀ ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) lam)
    (hg₀S : logStratumMk D e g₀ ∈
      valuativeLevel (fun j => logStratumMk D e (Y' j)) (fun j => (w' j : ℝ)) lam) :
    v g₀ ≠ (((lam : ℝ) * t₁ : ℝ) : WithTop ℝ) := by
  intro hv
  obtain ⟨N', k, n', hN', hk, hn', M, c, hM, hc, hρ⟩ :=
    logCompareChange_equation hS.germ Y' w' hw' hlam.le g₀ hg₀S
  have hN'R : (0 : ℝ) < N' := by exact_mod_cast hN'
  have hlamR : (lam : ℝ) = (k : ℝ) / N' := by rw [hk]; push_cast; rfl
  have hw'R : ∀ j, (w' j : ℝ) = (n' j : ℝ) / N' := fun j => by rw [hn' j]; push_cast; rfl
  have hY'F' : ∀ j, Y' j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N)
      ((n' j : ℝ) / N') := fun j => by rw [← hw'R]; exact hY'F j
  have hc' : ∀ l : ℕ, c l ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N)
      ((l : ℝ) * lam) := by
    intro l
    have := logCompareChange_monomialIdeal_le (e := e) x Y w _ Y' n' hN' hY'F' (l * k) (hc l)
    convert this using 2
    rw [hlamR]
    push_cast
    ring

  have hρF : g₀ ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g₀ ^ (M - l) ∈
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (((M * q : ℕ) : ℝ) / N) := by
    have hlev : (((M * q : ℕ) : ℝ) / N) = (M : ℝ) * lam := by
      push_cast
      rw [← hq]
      ring
    rw [hlev]
    refine Ideal.add_mem _ (logCompareChange_filt_pow (e := e) x Y w _ hg₀F M)
      (Ideal.sum_mem _ fun l hl => ?_)
    have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
    have := logCompareChange_filt_mul (e := e) x Y w _ _ _
      (Ideal.mul_mem_mul (hc' l) (logCompareChange_filt_pow (e := e) x Y w _ hg₀F (M - l)))
    convert this using 2
    rw [Nat.cast_sub hlM]
    ring
  have hρv := logCompareChange_val_gt g hS v h0 ht₁ hx₁ hY₁ he₁ hρF hρ

  have hterm : ∀ l ∈ Finset.Icc 1 M, (((M : ℝ) * lam * t₁ : ℝ) : WithTop ℝ) <
      v (c l * g₀ ^ (M - l)) := by
    intro l hl
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.mp hl
    have hcl := logCompareChange_val_monomialIdeal Y' n' hN' v h0 (ht₁.trans htt).le
      (fun j => by rw [← hw'R]; exact hY't j) (l * k) (hc l)
    rw [AddValuation.map_mul, AddValuation.map_pow, hv, ← WithTop.coe_nsmul]
    have hlt : (M : ℝ) * lam * t₁ < ((l * k : ℕ) : ℝ) / N' * t + (M - l : ℕ) • ((lam : ℝ) * t₁) := by
      rw [nsmul_eq_mul, Nat.cast_sub hlM]
      push_cast
      have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      have hlam0 : (0 : ℝ) < lam := by exact_mod_cast hlam
      have : (l : ℝ) * k / N' = l * lam := by rw [hlamR]; ring
      rw [this]
      have hpos : 0 < (l : ℝ) * lam * (t - t₁) :=
        mul_pos (mul_pos (by linarith) hlam0) (by linarith)
      nlinarith [hpos]
    calc (((M : ℝ) * lam * t₁ : ℝ) : WithTop ℝ) <
        ((((l * k : ℕ) : ℝ) / N' * t + (M - l : ℕ) • ((lam : ℝ) * t₁) : ℝ) : WithTop ℝ) :=
          WithTop.coe_lt_coe.mpr hlt
      _ = (((((l * k : ℕ) : ℝ) / N' * t : ℝ) : WithTop ℝ) +
          (((M - l : ℕ) • ((lam : ℝ) * t₁) : ℝ) : WithTop ℝ)) := WithTop.coe_add _ _
      _ ≤ _ := add_le_add hcl le_rfl
  have hsumv := logCompareChange_val_sum_gt v _ _ _ hterm
  have hgM : g₀ ^ M = (g₀ ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g₀ ^ (M - l)) -
      ∑ l ∈ Finset.Icc 1 M, c l * g₀ ^ (M - l) := by ring
  have hbig : (((M : ℝ) * lam * t₁ : ℝ) : WithTop ℝ) < v (g₀ ^ M) := by
    rw [hgM]
    refine lt_of_lt_of_le (lt_min ?_ hsumv) (AddValuation.map_sub v _ _)
    convert hρv using 2
    push_cast
    rw [← hq]
    ring
  rw [AddValuation.map_pow, hv, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul] at hbig
  linarith

theorem logCompareChange_untopD_le (c : ℝ) (p : WithTop ℝ) :
    ((WithTop.untopD c p : ℝ) : WithTop ℝ) ≤ p := by
  induction p using WithTop.recTopCoe with
  | top => exact le_top
  | coe r => simp

theorem logCompareChange_untopD_pos {c : ℝ} (hc : 0 < c) {p : WithTop ℝ}
    (hp : ((0 : ℝ) : WithTop ℝ) < p) : 0 < WithTop.untopD c p := by
  induction p using WithTop.recTopCoe with
  | top => simpa using hc
  | coe r => simpa using hp

theorem logCompareChange_untopD_eq {c r : ℝ} {p : WithTop ℝ} (h : WithTop.untopD c p = r)
    (hne : r ≠ c) : p = ((r : ℝ) : WithTop ℝ) := by
  induction p using WithTop.recTopCoe with
  | top => simp at h; exact absurd h.symm hne
  | coe q => simp at h; rw [h]

theorem logCompareChange_key (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w')
    (hY' : ∀ j, Y' j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (w' j)) :
    (∀ i, x i ∈ valuativeLevel (Fin.append Y' e)
        (Fin.append (fun j => (w' j : ℝ)) fun j => (nE j : ℝ) / N) 1) ∧
      ∀ j, Y j ∈ valuativeLevel (Fin.append Y' e)
        (Fin.append (fun j => (w' j : ℝ)) fun j => (nE j : ℝ) / N) (w j) := by
  have hD := hS.germ
  have := hD.isNoetherianRing
  have := hD.isReduced
  have hN : 0 < N := hS.N_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hmax : ∀ z ∈ Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e,
      z ∈ maximalIdeal D := fun z hz => hS.lift.1 ▸ Ideal.subset_span hz
  have hxm : ∀ i, x i ∈ maximalIdeal D := fun i => hmax _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hYm : ∀ j, Y j ∈ maximalIdeal D := fun j => hmax _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hzm : ∀ k, Fin.append Y' e k ∈ maximalIdeal D := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left, ← hL'.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]; exact hD.mem_maximalIdeal j
  have hω : ∀ k, 0 ≤ Fin.append (fun j => (w' j : ℝ)) (fun j => (nE j : ℝ) / N) k := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]; exact_mod_cast (hL'.2.2.1 j).1.le
    · rw [Fin.append_right]; positivity
  obtain ⟨hxS, hYS⟩ := logCompareChange_stratum g hNg hg hD hS.lift hL'
  have hwpos : ∀ j, (0 : ℝ) < w j := fun j => by exact_mod_cast (hS.lift.2.2.1 j).1
  have core : ∀ v : RealValuation D, (∀ y, 0 ≤ v y) → (∀ y ∈ maximalIdeal D, 0 < v y) →
      ∀ t : ℝ, 0 ≤ t → (∀ k, ((Fin.append (fun j => (w' j : ℝ)) (fun j => (nE j : ℝ) / N) k *
        t : ℝ) : WithTop ℝ) ≤ v (Fin.append Y' e k)) →
      (∀ i, ((t : ℝ) : WithTop ℝ) ≤ v (x i)) ∧
        ∀ j, (((w j : ℝ) * t : ℝ) : WithTop ℝ) ≤ v (Y j) := by
    intro v h0 hpos t ht hz
    have hY't : ∀ j, (((w' j : ℝ) * t : ℝ) : WithTop ℝ) ≤ v (Y' j) := fun j => by
      have := hz (Fin.castAdd s j)
      rwa [Fin.append_left, Fin.append_left] at this
    have het : ∀ j, ((((nE j : ℝ) / N) * t : ℝ) : WithTop ℝ) ≤ v (e j) := fun j => by
      have := hz (Fin.natAdd a' j)
      rwa [Fin.append_right, Fin.append_right] at this
    rcases ht.eq_or_lt with ht0 | ht0
    · subst ht0
      refine ⟨fun i => by simpa using h0 (x i), fun j => by simpa using h0 (Y j)⟩
    let A : Option (Fin m ⊕ Fin a) → ℝ := fun c => match c with
      | none => t
      | some (Sum.inl i) => min t (WithTop.untopD t (v (x i)))
      | some (Sum.inr j) => min t (WithTop.untopD t (v (Y j)) / (w j : ℝ))
    obtain ⟨c₀, -, hmin⟩ := Finset.exists_min_image Finset.univ A ⟨none, Finset.mem_univ _⟩
    generalize ht₁ : A c₀ = t₁ at hmin
    have hAx : ∀ i, t₁ ≤ min t (WithTop.untopD t (v (x i))) := fun i =>
      hmin (some (Sum.inl i)) (Finset.mem_univ _)
    have hAY : ∀ j, t₁ ≤ min t (WithTop.untopD t (v (Y j)) / (w j : ℝ)) := fun j =>
      hmin (some (Sum.inr j)) (Finset.mem_univ _)
    have ht₁t : t₁ ≤ t := hmin none (Finset.mem_univ _)
    have hx₁ : ∀ i, ((t₁ : ℝ) : WithTop ℝ) ≤ v (x i) := fun i =>
      le_trans (WithTop.coe_le_coe.mpr ((hAx i).trans (min_le_right _ _)))
        (logCompareChange_untopD_le _ _)
    have hY₁ : ∀ j, (((w j : ℝ) * t₁ : ℝ) : WithTop ℝ) ≤ v (Y j) := fun j => by
      have h1 := (hAY j).trans (min_le_right _ _)
      rw [le_div_iff₀ (hwpos j)] at h1
      exact le_trans (WithTop.coe_le_coe.mpr (by linarith)) (logCompareChange_untopD_le _ _)
    have ht₁pos : 0 < t₁ := by
      rw [← ht₁]
      rcases c₀ with _ | (i | j)
      · exact ht0
      · exact lt_min ht0 (logCompareChange_untopD_pos ht0 (by simpa using hpos _ (hxm i)))
      · exact lt_min ht0 (div_pos (logCompareChange_untopD_pos ht0
          (by simpa using hpos _ (hYm j))) (hwpos j))
    rcases ht₁t.eq_or_lt with heq | hlt
    · exact ⟨fun i => heq ▸ hx₁ i, fun j => heq ▸ hY₁ j⟩
    exfalso
    have he₁ : ∀ j, ((((nE j : ℝ) / N) * t₁ : ℝ) : WithTop ℝ) < v (e j) := by
      intro j
      rcases Nat.eq_zero_or_pos (nE j) with h0' | h0'
      · rw [h0']; simpa using hpos _ (hD.mem_maximalIdeal j)
      · refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) (het j)
        have : (0 : ℝ) < (nE j : ℝ) / N := by positivity
        exact mul_lt_mul_of_pos_left hlt this
    have hw'0 : ∀ j, 0 ≤ w' j := fun j => (hL'.2.2.1 j).1.le
    rcases c₀ with _ | (i | j)
    · change t = t₁ at ht₁
      exact lt_irrefl t (ht₁ ▸ hlt)
    · have hu : WithTop.untopD t (v (x i)) = t₁ := by
        rcases le_total t (WithTop.untopD t (v (x i))) with h | h
        · change min t _ = t₁ at ht₁
          rw [min_eq_left h] at ht₁
          exact absurd ht₁ (ne_of_gt hlt)
        · change min t _ = t₁ at ht₁
          rwa [min_eq_right h] at ht₁
      have hvx := logCompareChange_untopD_eq hu (ne_of_lt hlt)
      refine logCompareChange_no_tight g hS Y' w' hw'0 hY' v h0 ht₁pos hlt hx₁ hY₁ he₁ hY't
        (x i) (lam := 1) one_pos N (by rw [div_self hNR.ne']; simp) ?_ ?_ ?_
      · simpa using logCompareChange_x_mem (e := e) x Y w (fun j => (nE j : ℝ) / N) i
      · simpa using hxS i
      · rw [hvx]; simp
    · have hu : WithTop.untopD t (v (Y j)) / (w j : ℝ) = t₁ := by
        rcases le_total t (WithTop.untopD t (v (Y j)) / (w j : ℝ)) with h | h
        · change min t _ = t₁ at ht₁
          rw [min_eq_left h] at ht₁
          exact absurd ht₁ (ne_of_gt hlt)
        · change min t _ = t₁ at ht₁
          rwa [min_eq_right h] at ht₁
      have hu' : WithTop.untopD t (v (Y j)) = (w j : ℝ) * t₁ := by
        rw [← hu]
        exact (mul_div_cancel₀ _ (hwpos j).ne').symm
      have hne : (w j : ℝ) * t₁ ≠ t := by
        have h1 : (w j : ℝ) ≤ 1 := by exact_mod_cast (hS.lift.2.2.1 j).2
        nlinarith [hwpos j]
      have hvY := logCompareChange_untopD_eq hu' hne
      refine logCompareChange_no_tight g hS Y' w' hw'0 hY' v h0 ht₁pos hlt hx₁ hY₁ he₁ hY't
        (Y j) (lam := w j) (hS.lift.2.2.1 j).1 (nY j) ?_ ?_ (hYS j) ?_
      · rw [hS.w_eq j]; push_cast; rfl
      · exact logCompareChange_Y_mem (e := e) x Y w _ j
      · rw [hvY]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [logLevel_iff_centred _ hzm _ hω]
    intro v _ h0 hpos t ht hz
    simpa using (core v h0 hpos t ht hz).1 i
  · rw [logLevel_iff_centred _ hzm _ hω]
    intro v _ h0 hpos t ht hz
    exact (core v h0 hpos t ht hz).2 j

theorem logCompareChange_level_nonpos {n : ℕ} (z : Fin n → D) (ω : Fin n → ℝ) {r : ℝ}
    (hr : r ≤ 0) (y : D) : y ∈ valuativeLevel z ω r := by
  intro v _ h0 t ht _
  refine le_trans ?_ (h0 y)
  rw [← WithTop.coe_zero, WithTop.coe_le_coe]
  exact mul_nonpos_of_nonpos_of_nonneg hr ht

theorem logCompareChange_level_mul {n : ℕ} (z : Fin n → D) (ω : Fin n → ℝ) {r₁ r₂ : ℝ}
    {y₁ y₂ : D} (h₁ : y₁ ∈ valuativeLevel z ω r₁) (h₂ : y₂ ∈ valuativeLevel z ω r₂) :
    y₁ * y₂ ∈ valuativeLevel z ω (r₁ + r₂) := by
  intro v hv h0 t ht hz
  rw [AddValuation.map_mul, add_mul, WithTop.coe_add]
  exact add_le_add (h₁ v hv h0 t ht hz) (h₂ v hv h0 t ht hz)

theorem logCompareChange_level_pow {n : ℕ} (z : Fin n → D) (ω : Fin n → ℝ) {r : ℝ} {y : D}
    (h : y ∈ valuativeLevel z ω r) (k : ℕ) : y ^ k ∈ valuativeLevel z ω (k * r) := by
  induction k with
  | zero => simpa using logCompareChange_level_nonpos z ω (le_refl 0) (1 : D)
  | succ k ih =>
    rw [pow_succ]
    have := logCompareChange_level_mul z ω ih h
    convert this using 2
    push_cast
    ring

theorem logCompareChange_level_prod {n n' : ℕ} (z : Fin n → D) (ω : Fin n → ℝ)
    (y : Fin n' → D) (r : Fin n' → ℝ) (hy : ∀ j, y j ∈ valuativeLevel z ω (r j))
    (β : Fin n' → ℕ) : ∏ j, y j ^ β j ∈ valuativeLevel z ω (∑ j, (β j : ℝ) * r j) := by
  classical
  have key : ∀ S : Finset (Fin n'),
      ∏ j ∈ S, y j ^ β j ∈ valuativeLevel z ω (∑ j ∈ S, (β j : ℝ) * r j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact logCompareChange_level_nonpos z ω le_rfl 1
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact logCompareChange_level_mul z ω (logCompareChange_level_pow z ω (hy j) (β j)) ih
  exact key Finset.univ

theorem logCompareChange_filt_le_level (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {n : ℕ} (z : Fin n → D) (ω : Fin n → ℝ)
    (hx : ∀ i, x i ∈ valuativeLevel z ω 1) (hY : ∀ j, Y j ∈ valuativeLevel z ω (w j))
    (he : ∀ j, e j ∈ valuativeLevel z ω (ε j)) (r : ℝ) :
    logFiltration (e := e) x Y w ε r ≤ valuativeLevel z ω r := by
  unfold logFiltration
  rw [Ideal.span_le]
  rintro _ ⟨α, β, γ, hr, rfl⟩
  have h1 := logCompareChange_level_prod z ω x (fun _ => 1) hx α
  have h2 := logCompareChange_level_prod z ω Y (fun j => (w j : ℝ)) hY β
  have h3 := logCompareChange_level_prod z ω e ε he γ
  have h := logCompareChange_level_mul z ω (logCompareChange_level_mul z ω h1 h2) h3
  refine logCompareChange_anti z ω ?_ h
  simpa using hr

theorem logCompareChange_filt_le_filt (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {m₂ a₂ : ℕ} (x₂ : Fin m₂ → D) (Y₂ : Fin a₂ → D) (w₂ : Fin a₂ → ℚ)
    (hx : ∀ i, x i ∈ logFiltration (e := e) x₂ Y₂ w₂ ε 1)
    (hY : ∀ j, Y j ∈ logFiltration (e := e) x₂ Y₂ w₂ ε (w j)) (r : ℝ) :
    logFiltration (e := e) x Y w ε r ≤ logFiltration (e := e) x₂ Y₂ w₂ ε r := by
  conv_lhs => unfold logFiltration
  rw [Ideal.span_le]
  rintro _ ⟨α, β, γ, hr, rfl⟩
  have h1 := logCompareChange_filt_prod (e := e) x₂ Y₂ w₂ ε x (fun _ => 1) hx α
  have h2 := logCompareChange_filt_prod (e := e) x₂ Y₂ w₂ ε Y (fun j => (w j : ℝ)) hY β
  have h3 := logCompareChange_filt_prod (e := e) x₂ Y₂ w₂ ε e ε
    (logCompareChange_e_mem (e := e) x₂ Y₂ w₂ ε) γ
  have h := logCompareChange_filt_mul (e := e) x₂ Y₂ w₂ ε _ _
    (Ideal.mul_mem_mul (logCompareChange_filt_mul (e := e) x₂ Y₂ w₂ ε _ _
      (Ideal.mul_mem_mul h1 h2)) h3)
  refine logCompareChange_filt_anti (e := e) x₂ Y₂ w₂ ε ?_ h
  simpa using hr

theorem logCompareChange_level_le_level {n n' : ℕ} (z : Fin n → D) (ω : Fin n → ℝ)
    (z' : Fin n' → D) (ω' : Fin n' → ℝ) (h : ∀ k, z' k ∈ valuativeLevel z ω (ω' k)) (r : ℝ) :
    valuativeLevel z' ω' r ≤ valuativeLevel z ω r := by
  intro g hg v hv h0 t ht hz
  exact hg v hv h0 t ht fun k => by simpa using h k v hv h0 t ht hz

theorem logCompare_change (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w')
    (hx' : ∀ i, x' i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) 1)
    (hY' : ∀ j, Y' j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (w' j)) :
    (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x' Y' w' ∧
      (∀ r : ℝ, valuativeLevel (Fin.append Y' e)
          (Fin.append (fun j => (w' j : ℝ)) fun j => (nE j : ℝ) / N) r =
        valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) fun j => (nE j : ℝ) / N) r) ∧
      ∀ r : ℝ, logFiltration (e := e) x' Y' w' (fun j => (nE j : ℝ) / N) r =
        logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) r := by
  have hD := hS.germ
  have hN : 0 < N := hS.N_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hkx, hkY⟩ := logCompareChange_key g hS hNg hg hL' hY'
  have he' : ∀ j, e j ∈ valuativeLevel (Fin.append Y' e)
      (Fin.append (fun j => (w' j : ℝ)) fun j => (nE j : ℝ) / N) ((nE j : ℝ) / N) := by
    intro j v _ _ t _ hz
    simpa [Fin.append_right] using hz (Fin.natAdd a' j)
  have heL : ∀ j, e j ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (nE j : ℝ) / N) ((nE j : ℝ) / N) := by
    intro j v _ _ t _ hz
    simpa [Fin.append_right] using hz (Fin.natAdd a j)
  have hYL : ∀ j, Y j ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (nE j : ℝ) / N) (w j) := by
    intro j v _ _ t _ hz
    simpa [Fin.append_left] using hz (Fin.castAdd s j)
  have hxL : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ)) fun j => (nE j : ℝ) / N) 1 := by
    intro i
    have happ : (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
        (N : ℝ) • Fin.append (fun j => (w j : ℝ)) (fun j => (nE j : ℝ) / N) := by
      funext k
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hS.w_eq j]
        push_cast
        field_simp
      · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
        field_simp
    have h := hS.mem i
    rw [happ, valuativeLevel_smul_weights _ _ _ hNR, div_self hNR.ne'] at h
    exact h
  have hFL := logCompareChange_filt_le_level (e := e) x Y w (fun j => (nE j : ℝ) / N) _ _
    hxL hYL heL
  have hFL' := logCompareChange_filt_le_level (e := e) x Y w (fun j => (nE j : ℝ) / N) _ _
    hkx hkY he'
  have hε' : (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x' Y' w' :=
    ⟨fun j => by positivity, fun i => hFL' 1 (hx' i)⟩
  refine ⟨hε', fun r => le_antisymm ?_ ?_, fun r => le_antisymm ?_ ?_⟩
  · refine logCompareChange_level_le_level _ _ _ _ (fun k => ?_) r
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]; exact hFL _ (hY' j)
    · simp only [Fin.append_right]; exact heL j
  · refine logCompareChange_level_le_level _ _ _ _ (fun k => ?_) r
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]; exact hkY j
    · simp only [Fin.append_right]; exact he' j
  · exact logCompareChange_filt_le_filt (e := e) x' Y' w' _ x Y w hx' hY' r
  · have hw0 : ∀ j, (0 : ℝ) < w j := fun j => by exact_mod_cast (hS.lift.2.2.1 j).1
    have hw1 : ∀ j, (w j : ℝ) ≤ 1 := fun j => by exact_mod_cast (hS.lift.2.2.1 j).2
    refine logCompareChange_filt_le_filt (e := e) x Y w _ x' Y' w' (fun i => ?_) (fun j => ?_) r
    · rw [← logLevel_eq_logFiltration (g := g) hD hL' hε' one_pos le_rfl]
      exact hkx i
    · rw [← logLevel_eq_logFiltration (g := g) hD hL' hε' (hw0 j) (hw1 j)]
      exact hkY j

def logGrRed (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) : Type u :=
  logGr x Y e N nY nE ⧸ nilradical (logGr x Y e N nY nE)

instance (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) : CommRing (logGrRed x Y e N nY nE) :=
  Ideal.Quotient.commRing _

instance (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) : Algebra D (logGrRed x Y e N nY nE) :=
  Ideal.Quotient.algebra D

def logGrRedMk (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) : logGr x Y e N nY nE →+* logGrRed x Y e N nY nE :=
  Ideal.Quotient.mk _

def logGrRedSub (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) : Subalgebra D (logGrRed x Y e N nY nE) :=
  Algebra.adjoin D (Set.range (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ∪
    Set.range (fun j => logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))

def logGrRedE (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) (j : Fin s) : logGrRed x Y e N nY nE :=
  logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j))

private theorem logCompareSplit_tau : (Laurent.tau (0 : Fin 1) : Laurent D 1) =
    AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 := by
  have : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = fun _ => (1 : ℤ) := by
    funext t; fin_cases t; rfl
  simp only [Laurent.tau, Laurent.monomial, this]

private theorem logCompareSplit_isIntegralElem {R G K B : Type*} [CommRing R] [CommRing G]
    [Algebra R G] [CommRing K] [CommRing B] (S : Subalgebra R G) (q : G →+* K) (f : B →+* K)
    (hS : ∀ z ∈ S, q z ∈ Set.range f) {z : G} (hz : IsIntegral S z) :
    f.IsIntegralElem (q z) := by
  obtain ⟨p, hpm, hp0⟩ := hz
  have hl : p.map (q.comp (algebraMap S G)) ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hS _ (p.coeff n).2
  obtain ⟨p', hp', -, hm'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hpm.map _)
  refine ⟨p', hm', ?_⟩
  rw [← Polynomial.eval_map, hp', Polynomial.eval_map, ← Polynomial.hom_eval₂, hp0, map_zero]

private theorem logCompareSplit_core {K A T : Type*} [CommRing K] [IsDomain K] [CommRing A]
    [CommRing T] {ι κ : Type*} (Φ : MvPolynomial (ι ⊕ κ) A →+* K) (hΦ : Function.Injective Φ)
    (τ : T →+* K)
    (hτ : ∀ t, (Φ.comp (MvPolynomial.rename Sum.inl).toRingHom).IsIntegralElem (τ t))
    (P : MvPolynomial κ T)
    (hP : MvPolynomial.eval₂ τ (fun k => Φ (MvPolynomial.X (Sum.inr k))) P = 0) (d : κ →₀ ℕ) :
    τ (P.coeff d) = 0 := by
  classical
  let _ : Algebra A K := (Φ.comp MvPolynomial.C).toAlgebra
  set y : ι → K := fun j => Φ (MvPolynomial.X (Sum.inl j))
  set ε : κ → K := fun k => Φ (MvPolynomial.X (Sum.inr k))
  have hall : AlgebraicIndependent A (Sum.elim y ε) := by
    have heq : ∀ R, MvPolynomial.aeval (Sum.elim y ε) R = Φ R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C r => rw [MvPolynomial.aeval_C]; rfl
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]
        rcases v with j | k <;> rfl
    intro R₁ R₂ h
    apply hΦ
    rw [← heq, ← heq]
    exact h
  have h2 : AlgebraicIndependent A (Sum.elim ε y) := by
    have := hall.comp Sum.swap Sum.swap_leftInverse.injective
    convert this using 1
    funext v
    rcases v with j | j <;> rfl
  obtain ⟨-, h3⟩ := AlgebraicIndependent.sumElim_iff.1 h2
  let B : Subalgebra A K := Algebra.adjoin A (Set.range y)
  let T : Subalgebra B K := integralClosure B K
  letI aBT : Algebra B T := T.algebra
  letI aTK : Algebra T K := T.toAlgebra
  let aBK : Algebra B K := B.toAlgebra
  letI : @IsScalarTower B T K aBT.toSMul aTK.toSMul aBK.toSMul :=
    @IsScalarTower.of_algebraMap_eq B T K B.toCommSemiring T.toCommSemiring inferInstance
      aBT aTK aBK (fun _ => rfl)
  letI : Algebra.IsIntegral B T := integralClosure.algebraIsIntegral
  have h4 : AlgebraicIndependent T ε := h3.extendScalars_of_isIntegral T
  have hren : ∀ b, Φ (MvPolynomial.rename Sum.inl b) ∈ Algebra.adjoin A (Set.range y) := by
    intro b
    induction b using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.rename_C]
      exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, map_mul, MvPolynomial.rename_X]
      exact mul_mem hp (Algebra.subset_adjoin ⟨v, rfl⟩)
  let θ := RingHom.codRestrict (Φ.comp (MvPolynomial.rename Sum.inl).toRingHom)
    (Algebra.adjoin A (Set.range y)) hren
  have hint : ∀ t, IsIntegral (Algebra.adjoin A (Set.range y)) (τ t) := by
    intro t
    obtain ⟨p, hpm, hp0⟩ := hτ t
    refine ⟨p.map θ, hpm.map θ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp0
  let ψ := RingHom.codRestrict τ (integralClosure (Algebra.adjoin A (Set.range y)) K)
    (fun t => (mem_integralClosure_iff _ _).2 (hint t))
  have hmap : MvPolynomial.aeval ε (MvPolynomial.map ψ P) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact hP
  have hzero : MvPolynomial.map ψ P = 0 := h4 (by rw [hmap, map_zero])
  have hc := congrArg (MvPolynomial.coeff d) hzero
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at hc
  exact congrArg Subtype.val hc

private theorem logCompareSplit_monomial_class {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (hpos : ∀ j, 0 < nE j)
    {p q : ℕ} (hqp : q < p) (l : ℕ) {c : D}
    (hc : c ∈ valuativeMonomialIdeal (Fin.append Y e)
      (Fin.append (fun j => nY j * p) (fun j => nE j * q)) (l * (N * p))) :
    ∃ b : logVertexAlgebra x Y e N nY nE,
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((l * N : ℕ) : ℤ)) c ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b ∈
        Algebra.adjoin D (Set.range fun j =>
          Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexY x Y e N nY nE j)) := by
  have halg : ∀ r : D, algebraMap D (Laurent D 1) r = AddMonoidAlgebra.single 0 r := fun r => rfl
  induction hc using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨β, hβ, rfl⟩ := hP
    set SY := ∑ j, nY j * β (Fin.castAdd s j) with hSY
    set SE := ∑ j, nE j * β (Fin.natAdd a j) with hSE
    have hsum : l * (N * p) ≤ p * SY + q * SE := by
      rw [Fin.sum_univ_add] at hβ
      simp only [Fin.append_left, Fin.append_right] at hβ
      rw [hSY, hSE, Finset.mul_sum, Finset.mul_sum]
      convert hβ using 2 <;> refine Finset.sum_congr rfl (fun j _ => by ring)
    have hge : l * N ≤ SY + SE := by
      by_contra h
      push Not at h
      have h1 : p * (SY + SE) < p * (l * N) := Nat.mul_lt_mul_of_pos_left h (by omega)
      have h2 : q * SE ≤ p * SE := Nat.mul_le_mul_right _ hqp.le
      nlinarith
    refine ⟨(∏ j, logVertexY x Y e N nY nE j ^ β (Fin.castAdd s j)) *
      (∏ j, logVertexE x Y e N nY nE j ^ β (Fin.natAdd a j)) *
      logVertexT x Y e N nY nE ^ (SY + SE - l * N), ?_, ?_⟩
    · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow,
        logVertexY, logVertexE, logVertexT, Laurent.monomial, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.prod_single]
      rw [logCompareSplit_tau, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, one_pow, mul_one]
      congr 1
      funext t
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, mul_neg, mul_one, Finset.sum_neg_distrib]
      have hcast : ((SY + SE - l * N : ℕ) : ℤ) = (SY : ℤ) + SE - (l * N : ℕ) := by
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [hcast, hSY, hSE]
      push_cast
      have e1 : ∑ x, (β (Fin.castAdd s x) : ℤ) * (nY x : ℤ) =
          ∑ x, (nY x : ℤ) * (β (Fin.castAdd s x) : ℤ) :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      have e2 : ∑ x, (β (Fin.natAdd a x) : ℤ) * (nE x : ℤ) =
          ∑ x, (nE x : ℤ) * (β (Fin.natAdd a x) : ℤ) :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [e1, e2]
      ring
    · rw [map_mul, map_mul, map_pow]
      rcases Nat.eq_zero_or_pos (SY + SE - l * N) with hd | hd
      · have hSE0 : SE = 0 := by
          by_contra hne
          have h1 : p * SY + q * SE < p * (SY + SE) := by
            have : q * SE < p * SE := Nat.mul_lt_mul_of_pos_right hqp (Nat.pos_of_ne_zero hne)
            nlinarith
          have h2 : p * (SY + SE) ≤ p * (l * N) := Nat.mul_le_mul_left _ (by omega)
          nlinarith
        have hγ : ∀ j, β (Fin.natAdd a j) = 0 := by
          intro j
          have := (Finset.sum_eq_zero_iff.1 (hSE ▸ hSE0 : ∑ j, nE j * β (Fin.natAdd a j) = 0))
            j (Finset.mem_univ j)
          rcases Nat.mul_eq_zero.1 this with h | h
          · exact absurd h (hpos j).ne'
          · exact h
        rw [hd, pow_zero, mul_one]
        simp only [hγ, pow_zero, Finset.prod_const_one, map_one, mul_one, map_prod, map_pow]
        exact Subalgebra.prod_mem _
          (fun j _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self j)) _)
      · have hT : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
            (logVertexT x Y e N nY nE) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
        rw [hT, zero_pow hd.ne', mul_zero]
        exact zero_mem _
  | zero => exact ⟨0, by simp, by simp⟩
  | add c₁ c₂ _ _ ih₁ ih₂ =>
    obtain ⟨b₁, hb₁, hm₁⟩ := ih₁
    obtain ⟨b₂, hb₂, hm₂⟩ := ih₂
    exact ⟨b₁ + b₂, by rw [Subalgebra.coe_add, hb₁, hb₂, AddMonoidAlgebra.single_add],
      by rw [map_add]; exact add_mem hm₁ hm₂⟩
  | smul d c _ ih =>
    obtain ⟨b₁, hb₁, hm₁⟩ := ih
    refine ⟨algebraMap D _ d * b₁, ?_, ?_⟩
    · rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, hb₁, halg,
        AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul]
    · rw [map_mul, Ideal.Quotient.mk_algebraMap]
      exact mul_mem (Subalgebra.algebraMap_mem _ d) hm₁

private theorem logCompareSplit_surjective {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    Function.Surjective (MvPolynomial.eval₂Hom (logGrRedSub x Y e N nY nE).val.toRingHom
        (logGrRedE x Y e N nY nE)) := by
  classical
  intro z
  obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.Quotient.mk_surjective z₁
  show ∃ P, MvPolynomial.eval₂Hom (logGrRedSub x Y e N nY nE).val.toRingHom
    (logGrRedE x Y e N nY nE) P = logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ ⟨b, hb⟩)
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    rcases hb with ((hT | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hT
      subst hT
      have : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
          (logVertexT x Y e N nY nE) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
      refine ⟨0, ?_⟩
      change _ = logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexT x Y e N nY nE))
      rw [this, map_zero, map_zero]
    · exact ⟨MvPolynomial.C ⟨_, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩,
        by simp only [MvPolynomial.eval₂Hom_C]; rfl⟩
    · exact ⟨MvPolynomial.C ⟨_, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩,
        by simp only [MvPolynomial.eval₂Hom_C]; rfl⟩
    · exact ⟨MvPolynomial.X j, by simp only [MvPolynomial.eval₂Hom_X']; rfl⟩
  | algebraMap r =>
    exact ⟨MvPolynomial.C (algebraMap D _ r), by simp only [MvPolynomial.eval₂Hom_C]; rfl⟩
  | add b₁ b₂ hb₁ hb₂ h₁ h₂ =>
    obtain ⟨P₁, hP₁⟩ := h₁
    obtain ⟨P₂, hP₂⟩ := h₂
    refine ⟨P₁ + P₂, ?_⟩
    have : (⟨b₁ + b₂, add_mem hb₁ hb₂⟩ : logVertexAlgebra x Y e N nY nE) =
        ⟨b₁, hb₁⟩ + ⟨b₂, hb₂⟩ := rfl
    rw [this, RingHom.map_add, RingHom.map_add, RingHom.map_add, hP₁, hP₂]
  | mul b₁ b₂ hb₁ hb₂ h₁ h₂ =>
    obtain ⟨P₁, hP₁⟩ := h₁
    obtain ⟨P₂, hP₂⟩ := h₂
    refine ⟨P₁ * P₂, ?_⟩
    have : (⟨b₁ * b₂, mul_mem hb₁ hb₂⟩ : logVertexAlgebra x Y e N nY nE) =
        ⟨b₁, hb₁⟩ * ⟨b₂, hb₂⟩ := rfl
    rw [this, map_mul, map_mul, map_mul, hP₁, hP₂]

private theorem logCompareSplit_level_mono {n : ℕ} (z : Fin n → D) {ω ω' : Fin n → ℝ}
    (h : ∀ k, ω k ≤ ω' k) (a : ℝ) {g : D} (hg : g ∈ valuativeLevel z ω a) :
    g ∈ valuativeLevel z ω' a := by
  intro v hv h0 r hr hz
  exact hg v hv h0 r hr
    (fun k => le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right (h k) hr)) (hz k))

private theorem logCompareSplit_single_sum {ι : Type*} (S : Finset ι) (f : ι → D)
    (d : Fin 1 → ℤ) : (AddMonoidAlgebra.single d (∑ k ∈ S, f k) : Laurent D 1) =
      ∑ k ∈ S, AddMonoidAlgebra.single d (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, AddMonoidAlgebra.single_add, ih]

private theorem logCompareSplit_integral (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hpos : ∀ j, 0 < nE j) {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hmem : (fun j => (nE j : ℝ) / N / t₀) ∈ logOmega (e := e) x Y w) (i : Fin m) :
    IsIntegral (Algebra.adjoin D (Set.range fun j =>
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexY x Y e N nY nE j)))
      (logConeX x Y e N nY nE i) := by
  classical
  have := hS.germ.isReduced
  have := hS.germ.isNoetherianRing
  obtain ⟨q₀, hq₀⟩ := exists_nat_one_div_lt (sub_pos.2 ht₀)
  have hNpos : 0 < N := hS.N_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hqr : (0 : ℝ) < (q₀ : ℝ) + 1 := by positivity
  have hpt : ((q₀ : ℝ) + 2) / ((q₀ : ℝ) + 1) ≤ t₀ := by
    rw [div_le_iff₀ hqr]
    have : (q₀ : ℝ) + 2 = ((q₀ : ℝ) + 1) * (1 + 1 / ((q₀ : ℝ) + 1)) := by field_simp; ring
    rw [this]
    nlinarith
  have hw' : ∀ j, (w j : ℝ) = nY j / N := fun j => by rw [hS.w_eq j]; push_cast; ring
  have hx1 : x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (w j : ℝ))
        (fun j => (nE j : ℝ) / N * (((q₀ : ℝ) + 1) / ((q₀ : ℝ) + 2)))) 1 := by
    refine logCompareSplit_level_mono _ (fun k => ?_) 1 (hmem.2 i)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, le_refl]
    · simp only [Fin.append_right]
      rw [div_eq_mul_inv ((nE j : ℝ) / N) t₀]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
      exact hpt
  set n : Fin (a + s) → ℕ := Fin.append (fun j => nY j * (q₀ + 2)) (fun j => nE j * (q₀ + 1))
    with hn
  have hω : (fun k => (n k : ℝ)) = ((N * (q₀ + 2) : ℕ) : ℝ) •
      Fin.append (fun j => (w j : ℝ))
        (fun j => (nE j : ℝ) / N * (((q₀ : ℝ) + 1) / ((q₀ : ℝ) + 2))) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [hn, Fin.append_left, Pi.smul_apply, smul_eq_mul, hw' j]
      push_cast
      field_simp
    · simp only [hn, Fin.append_right, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  have hx2 : x i ∈ valuativeLevel (Fin.append Y e) (fun k => (n k : ℝ)) ((N * (q₀ + 2) : ℕ) : ℝ) := by
    rw [hω, valuativeLevel_smul_weights _ _ _ (by positivity), div_self (by positivity)]
    exact hx1
  obtain ⟨mm, c, hm1, hc, heq⟩ :=
    (valuativeLevel_iff_equation (Fin.append Y e) n (N * (q₀ + 2)) (x i)).1 hx2
  have hB := fun l => logCompareSplit_monomial_class x Y e N nY nE hpos
    (p := q₀ + 2) (q := q₀ + 1) (by omega) l (hc l)
  choose B hB hBm using hB
  have hX : (logVertexX x Y e N nY nE i : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) := rfl
  have hzero : logVertexX x Y e N nY nE i ^ mm +
      ∑ l ∈ Finset.Icc 1 mm, B l * logVertexX x Y e N nY nE i ^ (mm - l) = 0 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul, ZeroMemClass.coe_zero]
    rw [hX, AddMonoidAlgebra.single_pow]
    have hterm : ∀ l ∈ Finset.Icc 1 mm, (B l : Laurent D 1) *
        AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) ^ (mm - l) =
        AddMonoidAlgebra.single (fun _ => -((mm * N : ℕ) : ℤ)) (c l * x i ^ (mm - l)) := by
      intro l hl
      have hl' := Finset.mem_Icc.1 hl
      rw [hB l, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      congr 1
      funext t
      simp only [Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast [Nat.cast_sub hl'.2]
      ring
    have hdeg : (mm • fun _ : Fin 1 => -(N : ℤ)) = fun _ => -((mm * N : ℕ) : ℤ) := by
      funext t
      simp only [Pi.smul_apply, nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← logCompareSplit_single_sum, hdeg,
      ← AddMonoidAlgebra.single_add, heq, AddMonoidAlgebra.single_zero]
  have hmk := congrArg (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) hzero
  rw [map_add, map_pow, map_sum, map_zero] at hmk
  simp only [map_mul, map_pow] at hmk
  refine ⟨Polynomial.X ^ mm + ∑ l ∈ Finset.Icc 1 mm,
    Polynomial.C (⟨_, hBm l⟩ : Algebra.adjoin D (Set.range fun j =>
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logVertexY x Y e N nY nE j))) *
      Polynomial.X ^ (mm - l), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero (fun l hl => ?_)
    have hl' := Finset.mem_Icc.1 hl
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    exact hmk

private theorem logCompareSplit_injective (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hpos : ∀ j, 0 < nE j) {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hmem : (fun j => (nE j : ℝ) / N / t₀) ∈ logOmega (e := e) x Y w) :
    Function.Injective (MvPolynomial.eval₂Hom (logGrRedSub x Y e N nY nE).val.toRingHom
        (logGrRedE x Y e N nY nE)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext d
  rw [MvPolynomial.coeff_zero_apply, ZeroMemClass.coe_zero]
  obtain ⟨ct, hct⟩ := Ideal.Quotient.mk_surjective
    ((MvPolynomial.coeff d P : logGrRedSub x Y e N nY nE) : logGrRed x Y e N nY nE)
  rw [← hct]
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  rw [nilradical, ← Ideal.sInf_minimalPrimes]
  refine Ideal.mem_sInf.2 (fun Q' hQ' => ?_)
  have hQp : Q'.IsPrime := hQ'.1.1
  have : IsDomain (logGr x Y e N nY nE ⧸ Q') := Ideal.Quotient.isDomain Q'
  let Φ := (Ideal.Quotient.mk Q').comp (logConeMap x Y e N nY nE)
  have hinj : Function.Injective Φ := by
    refine (RingHom.injective_iff_ker_eq_bot _).2 ?_
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact logCone_minimalPrimes_comap hS.toIsLogConeData Q' hQ'
  let fY := Φ.comp (MvPolynomial.rename (Sum.inl : Fin a → LogConeVar a nE)).toRingHom
  have hf1 : ∀ r : D, Ideal.Quotient.mk Q' (algebraMap D (logGr x Y e N nY nE) r) =
      fY (MvPolynomial.C (Ideal.Quotient.mk _ r)) := fun r => by
    simp only [fY, Φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_C, logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]
  have hf2 : ∀ j, Ideal.Quotient.mk Q' (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (logVertexY x Y e N nY nE j)) = fY (MvPolynomial.X j) := fun j => by
    simp only [fY, Φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_X, logConeMap, MvPolynomial.eval₂Hom_X']
    rfl
  have hSG : ∀ z ∈ Algebra.adjoin D (Set.range fun j =>
      (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) (logVertexY x Y e N nY nE j)),
      Ideal.Quotient.mk Q' z ∈ Set.range fY := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact ⟨_, (hf2 j).symm⟩
    | algebraMap r => exact ⟨_, (hf1 r).symm⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨b₁, hb₁⟩ := h₁
      obtain ⟨b₂, hb₂⟩ := h₂
      exact ⟨b₁ + b₂, by rw [RingHom.map_add, RingHom.map_add, hb₁, hb₂]⟩
    | mul z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨b₁, hb₁⟩ := h₁
      obtain ⟨b₂, hb₂⟩ := h₂
      exact ⟨b₁ * b₂, by rw [RingHom.map_mul, RingHom.map_mul, hb₁, hb₂]⟩
  let π : logGrRed x Y e N nY nE →+* logGr x Y e N nY nE ⧸ Q' :=
    Ideal.Quotient.factor (nilradical_le_prime Q')
  have hall : ∀ z ∈ logGrRedSub x Y e N nY nE, fY.IsIntegralElem (π z) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact logCompareSplit_isIntegralElem _ (Ideal.Quotient.mk Q') fY hSG
          (logCompareSplit_integral g hS hpos ht₀ hmem i)
      · have : π (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))) =
            fY (MvPolynomial.X j) := hf2 j
        rw [this]
        exact fY.isIntegralElem_map
    | algebraMap r =>
      have : π (algebraMap D (logGrRed x Y e N nY nE) r) =
          fY (MvPolynomial.C (Ideal.Quotient.mk _ r)) := hf1 r
      rw [this]
      exact fY.isIntegralElem_map
    | add z₁ z₂ _ _ h₁ h₂ => rw [RingHom.map_add]; exact RingHom.IsIntegralElem.add _ h₁ h₂
    | mul z₁ z₂ _ _ h₁ h₂ => rw [RingHom.map_mul]; exact RingHom.IsIntegralElem.mul _ h₁ h₂
  let σκ : Fin s → {j : Fin s // 0 < nE j} := fun j => ⟨j, hpos j⟩
  have hσκ : Function.Injective σκ := fun j₁ j₂ h => congrArg Subtype.val h
  have hP' : MvPolynomial.eval₂ (π.comp (logGrRedSub x Y e N nY nE).val.toRingHom)
      (fun k => Φ (MvPolynomial.X (Sum.inr k))) (MvPolynomial.rename σκ P) = 0 := by
    rw [MvPolynomial.eval₂_rename]
    have : ((fun k => Φ (MvPolynomial.X (Sum.inr k))) ∘ σκ) = π ∘ logGrRedE x Y e N nY nE := by
      funext j
      simp only [Function.comp_apply, Φ, RingHom.comp_apply, logConeMap,
        MvPolynomial.eval₂Hom_X']
      rfl
    rw [this, ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.coe_eval₂Hom, hP, map_zero]
  have key := logCompareSplit_core Φ hinj (π.comp (logGrRedSub x Y e N nY nE).val.toRingHom)
    (fun t => hall t t.2) (MvPolynomial.rename σκ P) hP' (d.mapDomain σκ)
  rw [MvPolynomial.coeff_rename_mapDomain σκ hσκ, RingHom.comp_apply] at key
  change π ((MvPolynomial.coeff d P : logGrRedSub x Y e N nY nE) : logGrRed x Y e N nY nE) = 0
    at key
  rw [← hct] at key
  exact Ideal.Quotient.eq_zero_iff_mem.1 key

private theorem logCompareSplit_main (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hpos : ∀ j, 0 < nE j) {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hmem : (fun j => (nE j : ℝ) / N / t₀) ∈ logOmega (e := e) x Y w) :
    Function.Bijective (MvPolynomial.eval₂Hom (logGrRedSub x Y e N nY nE).val.toRingHom
        (logGrRedE x Y e N nY nE)) ∧
      Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
        (logGrRedSub x Y e N nY nE).val.toRingHom) := by
  classical
  have hinj := logCompareSplit_injective g hS hpos ht₀ hmem
  have hsurj := logCompareSplit_surjective x Y e N nY nE
  refine ⟨⟨hinj, hsurj⟩, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_range_iff_exists_fun] at hc
    obtain ⟨gs, hgs⟩ := hc
    choose Ps hPs using fun j => hsurj (gs j)
    have h1 : MvPolynomial.eval₂Hom (logGrRedSub x Y e N nY nE).val.toRingHom
          (logGrRedE x Y e N nY nE) (∑ j, Ps j * MvPolynomial.X j) =
        MvPolynomial.eval₂Hom (logGrRedSub x Y e N nY nE).val.toRingHom
          (logGrRedE x Y e N nY nE) (MvPolynomial.C c) := by
      rw [map_sum]
      simp only [map_mul, hPs, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
      exact hgs
    have h2 := congrArg MvPolynomial.constantCoeff (hinj h1)
    simp only [map_sum, map_mul, MvPolynomial.constantCoeff_X, mul_zero, Finset.sum_const_zero,
      MvPolynomial.constantCoeff_C] at h2
    exact h2.symm
  · intro z
    obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨P, rfl⟩ := hsurj z'
    refine ⟨MvPolynomial.constantCoeff P, ?_⟩
    have : (Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
        (MvPolynomial.eval₂Hom (logGrRedSub x Y e N nY nE).val.toRingHom
          (logGrRedE x Y e N nY nE)) =
        ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
          (logGrRedSub x Y e N nY nE).val.toRingHom).comp MvPolynomial.constantCoeff := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.constantCoeff_C]
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_X,
          map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)
    exact (RingHom.congr_fun this P).symm

theorem logCompare_split (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hpos : ∀ j, 0 < nE j) {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hmem : (fun j => (nE j : ℝ) / N / t₀) ∈ logOmega (e := e) x Y w) :
    Function.Bijective (MvPolynomial.eval₂Hom (logGrRedSub x Y e N nY nE).val.toRingHom
        (logGrRedE x Y e N nY nE)) ∧
      Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
        (logGrRedSub x Y e N nY nE).val.toRingHom) := by
  exact logCompareSplit_main g hS hpos ht₀ hmem

def logTermSpan (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (w : Fin a → ℚ) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) (ε' : Fin s → ℝ) (l : ℕ) :
    Submodule (logConeBase x Y e N nY nE)
      (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :=
  Submodule.span _ {P | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ),
    ∑ j, (b j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) = l ∧
    (l : ℝ) ≤ ∑ j, (b j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ε' j ∧
    P = MvPolynomial.C (∏ j ∈ Finset.univ.filter (fun j => nE j = 0),
        Ideal.Quotient.mk _ (e j) ^ γ j) *
      (∏ j, MvPolynomial.X (Sum.inl j) ^ b j) *
      ∏ j : {j : Fin s // 0 < nE j}, MvPolynomial.X (Sum.inr j) ^ γ j.1}

private theorem logCompareMove_level_of_nonpos {n : ℕ} (z : Fin n → D) (ω : Fin n → ℝ) {a : ℝ}
    (ha : a ≤ 0) (g : D) : g ∈ valuativeLevel z ω a := by
  intro v _ h0 r hr _
  exact le_trans (WithTop.coe_le_coe.2 (mul_nonpos_of_nonpos_of_nonneg ha hr))
    (by simpa using h0 g)

private theorem logCompareMove_level_mul {n : ℕ} (z : Fin n → D) (ω : Fin n → ℝ) {a b : ℝ}
    {g h : D} (hg : g ∈ valuativeLevel z ω a) (hh : h ∈ valuativeLevel z ω b) :
    g * h ∈ valuativeLevel z ω (a + b) := by
  intro v hv h0 r hr hz
  rw [AddValuation.map_mul, add_mul, WithTop.coe_add]
  exact add_le_add (hg v hv h0 r hr hz) (hh v hv h0 r hr hz)

private theorem logCompareMove_single_mem {n : ℕ} (z : Fin n → D) (ω : Fin n → ℝ)
    (d₀ d : Fin 1 → ℤ) {c : D} (hc : c ∈ valuativeLevel z ω (-(d₀ 0 : ℝ))) :
    (AddMonoidAlgebra.single d₀ c : Laurent D 1).coeff d ∈ valuativeLevel z ω (-(d 0 : ℝ)) := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact hc
  · exact zero_mem _

private theorem logCompareMove_coeff_mem {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hx : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    (b : logVertexAlgebra x Y e N nY nE) (d : Fin 1 → ℤ) :
    (b : Laurent D 1).coeff d ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) (-(d 0 : ℝ)) := by
  obtain ⟨b, hb⟩ := b
  simp only
  induction hb using Algebra.adjoin_induction generalizing d with
  | mem p hp =>
    rcases hp with ((hT | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hT
      subst hT
      refine logCompareMove_single_mem _ _ _ d (logCompareMove_level_of_nonpos _ _ ?_ _)
      simp
    · refine logCompareMove_single_mem _ _ _ d ?_
      simpa using hx i
    · refine logCompareMove_single_mem _ _ _ d ?_
      intro v _ _ r _ hz
      have := hz (Fin.castAdd s j)
      simpa [Fin.append_left] using this
    · refine logCompareMove_single_mem _ _ _ d ?_
      intro v _ _ r _ hz
      have := hz (Fin.natAdd a j)
      simpa [Fin.append_right] using this
  | algebraMap r =>
    have h : algebraMap D (Laurent D 1) r = AddMonoidAlgebra.single 0 r := rfl
    rw [h]
    exact logCompareMove_single_mem _ _ _ d (logCompareMove_level_of_nonpos _ _ (by simp) _)
  | add p q _ _ hp hq =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hp d) (hq d)
  | mul p q _ _ hp hq =>
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Ideal.sum_mem _ (fun d₁ _ => Ideal.sum_mem _ (fun d₂ _ => ?_))
    split_ifs with hd
    · have := logCompareMove_level_mul _ _ (hp d₁) (hq d₂)
      convert this using 2
      rw [← hd]
      simp only [Pi.add_apply, Int.cast_add]
      ring
    · exact zero_mem _

private theorem logCompareMove_tau : (Laurent.tau (0 : Fin 1) : Laurent D 1) =
    AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 := by
  have : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = fun _ => (1 : ℤ) := by
    funext t; fin_cases t; rfl
  simp only [Laurent.tau, Laurent.monomial, this]

private theorem logCompareMove_mem_of_mk_eq_zero {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hx : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    (k : ℕ) (h : D) (b : logVertexAlgebra x Y e N nY nE)
    (hb : (b : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) h)
    (h0 : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b = 0) :
    h ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) ((k : ℝ) + 1) := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h0
  obtain ⟨c, hc⟩ := h0
  have h1 : (c : Laurent D 1) * AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 =
      AddMonoidAlgebra.single (fun _ => -(k : ℤ)) h := by
    rw [← logCompareMove_tau]
    have : ((c * logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
        (c : Laurent D 1) * Laurent.tau 0 := rfl
    rw [← this, hc, hb]
    rfl
  have hcoe : (c : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((k : ℤ) + 1)) h := by
    have h2 : (AddMonoidAlgebra.single (fun _ => (1 : ℤ)) (1 : D) : Laurent D 1) *
        AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1 = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
      congr 1
      simp
    calc (c : Laurent D 1) = (c : Laurent D 1) * (AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 *
          AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1) := by rw [h2, mul_one]
      _ = ((c : Laurent D 1) * AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1) *
          AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1 := by ring
      _ = _ := by
        rw [h1, AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1
        funext t
        simp only [Pi.add_apply]
        ring
  have := logCompareMove_coeff_mem x Y e N nY nE hx c (fun _ => -((k : ℤ) + 1))
  rw [hcoe, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  convert this using 2
  push_cast
  ring

private theorem logCompareMove_prod_pow_le (v : RealValuation D) {ι : Type*} (S : Finset ι)
    (z : ι → D) (k : ι → ℕ) (c : ι → ℝ) (h : ∀ j ∈ S, (c j : WithTop ℝ) ≤ v (z j)) :
    ((∑ j ∈ S, (k j : ℝ) * c j : ℝ) : WithTop ℝ) ≤ v (∏ j ∈ S, z j ^ k j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [AddValuation.map_one]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, AddValuation.map_mul, WithTop.coe_add]
    refine add_le_add ?_ (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    rw [AddValuation.map_pow, ← nsmul_eq_mul, WithTop.coe_nsmul]
    exact nsmul_le_nsmul_right (h j (Finset.mem_insert_self j S)) _

private theorem logCompareMove_sum_split {s : ℕ} (nE : Fin s → ℕ) {M : Type*} [AddCommMonoid M]
    (f : Fin s → M) :
    (∑ j ∈ Finset.univ.filter (fun j => nE j = 0), f j) + ∑ j : {j : Fin s // 0 < nE j}, f j.1 =
      ∑ j, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => nE j = 0) f]
  congr 1
  exact (Finset.sum_subtype (Finset.univ.filter fun j => ¬ nE j = 0)
    (p := fun j => 0 < nE j) (fun j => by simp [Nat.pos_iff_ne_zero]) f).symm

private theorem logCompareMove_prod_split {s : ℕ} (nE : Fin s → ℕ) {M : Type*} [CommMonoid M]
    (f : Fin s → M) :
    (∏ j ∈ Finset.univ.filter (fun j => nE j = 0), f j) * ∏ j : {j : Fin s // 0 < nE j}, f j.1 =
      ∏ j, f j := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => nE j = 0) f]
  congr 1
  exact (Finset.prod_subtype (Finset.univ.filter fun j => ¬ nE j = 0)
    (p := fun j => 0 < nE j) (fun j => by simp [Nat.pos_iff_ne_zero]) f).symm

private theorem logCompareMove_lift {m a s : ℕ} {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D}
    {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {w : Fin a → ℚ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (ε' : Fin s → ℝ) (l : ℕ)
    {c : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)}
    (hc : c ∈ logTermSpan x Y e w N nY nE ε' l) :
    ∃ (g : D) (b : logVertexAlgebra x Y e N nY nE),
      (∀ v : RealValuation D, (∀ y, 0 ≤ v y) → ∀ ρ : ℝ, 0 ≤ ρ →
        (∀ j, (((w j : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v (Y j)) →
        (∀ j, ((ε' j * ρ : ℝ) : WithTop ℝ) ≤ v (e j)) →
        (((l : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v g) ∧
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((l * N : ℕ) : ℤ)) g ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b =
        logConeMap x Y e N nY nE c := by
  induction hc using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨β, γ, h1, h2, rfl⟩ := hP
    refine ⟨(∏ j ∈ Finset.univ.filter (fun j => nE j = 0), e j ^ γ j) * (∏ j, Y j ^ β j) *
        ∏ j : {j : Fin s // 0 < nE j}, e j.1 ^ γ j.1,
      algebraMap D _ (∏ j ∈ Finset.univ.filter (fun j => nE j = 0), e j ^ γ j) *
        (∏ j, logVertexY x Y e N nY nE j ^ β j) *
        ∏ j : {j : Fin s // 0 < nE j}, logVertexE x Y e N nY nE j.1 ^ γ j.1, ?_, ?_, ?_⟩
    · intro v h0 ρ hρ hY hE
      rw [AddValuation.map_mul, AddValuation.map_mul]
      have b1 := logCompareMove_prod_pow_le v (Finset.univ.filter (fun j => nE j = 0)) e γ
        (fun j => ε' j * ρ) (fun j _ => hE j)
      have b2 := logCompareMove_prod_pow_le v Finset.univ Y β (fun j => (w j : ℝ) * ρ)
        (fun j _ => hY j)
      have b3 := logCompareMove_prod_pow_le v Finset.univ
        (fun j : {j : Fin s // 0 < nE j} => e j.1) (fun j => γ j.1)
        (fun j => ε' j.1 * ρ) (fun j _ => hE j.1)
      refine le_trans ?_ (add_le_add (add_le_add b1 b2) b3)
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      have hs := logCompareMove_sum_split nE (fun j => (γ j : ℝ) * (ε' j * ρ))
      have e1 : ∑ j, (β j : ℝ) * ((w j : ℝ) * ρ) = (∑ j, (β j : ℝ) * (w j : ℝ)) * ρ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have e2 : ∑ j, (γ j : ℝ) * (ε' j * ρ) = (∑ j, (γ j : ℝ) * ε' j) * ρ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have h3 := mul_le_mul_of_nonneg_right h2 hρ
      rw [add_mul] at h3
      linarith
    · have hw' : ∀ j, (w j : ℝ) = nY j / N := fun j => by rw [hw j]; push_cast; ring
      have hN' : (N : ℝ) ≠ 0 := by positivity
      have hreal : (∑ j, (β j : ℝ) * (nY j : ℝ)) + ∑ j, (γ j : ℝ) * (nE j : ℝ) = l * N := by
        have e1 : ∑ j, (β j : ℝ) * (w j : ℝ) = (∑ j, (β j : ℝ) * (nY j : ℝ)) / N := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun j _ => by rw [hw' j]; ring)
        have e2 : ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N) = (∑ j, (γ j : ℝ) * (nE j : ℝ)) / N := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [e1, e2, ← add_div, div_eq_iff hN'] at h1
        exact h1
      have hs := logCompareMove_sum_split nE (fun j => (γ j : ℝ) * (nE j : ℝ))
      have hz : ∑ j ∈ Finset.univ.filter (fun j => nE j = 0), (γ j : ℝ) * (nE j : ℝ) = 0 :=
        Finset.sum_eq_zero (fun j hj => by simp [(Finset.mem_filter.1 hj).2])
      have hkey : ∑ j, β j * nY j + ∑ j : {j : Fin s // 0 < nE j}, γ j.1 * nE j.1 = l * N := by
        have : (∑ j, (β j : ℝ) * (nY j : ℝ)) +
            ∑ j : {j : Fin s // 0 < nE j}, (γ j.1 : ℝ) * (nE j.1 : ℝ) = l * N := by linarith
        exact_mod_cast this
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow,
        Subalgebra.coe_algebraMap, logVertexY, logVertexE, Laurent.monomial,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single]
      have halg : ∀ r : D, algebraMap D (Laurent D 1) r = AddMonoidAlgebra.single 0 r :=
        fun r => rfl
      rw [halg, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      congr 1
      funext t
      have hkz : ((∑ j, β j * nY j + ∑ j : {j : Fin s // 0 < nE j}, γ j.1 * nE j.1 : ℕ) : ℤ) =
          ((l * N : ℕ) : ℤ) := by rw [hkey]
      push_cast at hkz
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, mul_neg, Finset.sum_neg_distrib, zero_add, Pi.zero_apply]
      push_cast
      linarith
    · simp only [map_mul, map_prod, map_pow, logConeMap, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', Ideal.Quotient.mk_algebraMap, RingHom.kerLift_mk, logConeGen]
  | zero =>
    refine ⟨0, 0, fun v _ ρ _ _ _ => by simp, by simp, by simp⟩
  | add c₁ c₂ _ _ ih₁ ih₂ =>
    obtain ⟨g₁, b₁, v₁, hb₁, hm₁⟩ := ih₁
    obtain ⟨g₂, b₂, v₂, hb₂, hm₂⟩ := ih₂
    refine ⟨g₁ + g₂, b₁ + b₂, fun v h0 ρ hρ hY hE => ?_, ?_, ?_⟩
    · exact le_trans (le_min (v₁ v h0 ρ hρ hY hE) (v₂ v h0 ρ hρ hY hE)) (v.map_add _ _)
    · rw [Subalgebra.coe_add, hb₁, hb₂, AddMonoidAlgebra.single_add]
    · rw [RingHom.map_add, RingHom.map_add, hm₁, hm₂]
  | smul q c _ ih =>
    obtain ⟨g₁, b₁, v₁, hb₁, hm₁⟩ := ih
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨d * g₁, algebraMap D _ d * b₁, fun v h0 ρ hρ hY hE => ?_, ?_, ?_⟩
    · rw [AddValuation.map_mul]
      calc (((l : ℝ) * ρ : ℝ) : WithTop ℝ) = 0 + (((l : ℝ) * ρ : ℝ) : WithTop ℝ) := by simp
        _ ≤ v d + v g₁ := add_le_add (h0 d) (v₁ v h0 ρ hρ hY hE)
    · have halg : ∀ r : D, algebraMap D (Laurent D 1) r = AddMonoidAlgebra.single 0 r :=
        fun r => rfl
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, hb₁, halg,
        AddMonoidAlgebra.single_mul_single, zero_add]
    · rw [MvPolynomial.smul_eq_C_mul, map_mul, map_mul, hm₁, Ideal.Quotient.mk_algebraMap]
      simp only [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]

private theorem logCompareMove_single_sum {ι : Type*} (S : Finset ι) (f : ι → D)
    (d : Fin 1 → ℤ) : (AddMonoidAlgebra.single d (∑ k ∈ S, f k) : Laurent D 1) =
      ∑ k ∈ S, AddMonoidAlgebra.single d (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, AddMonoidAlgebra.single_add, ih]

private theorem logCompareMove_eval {m a s : ℕ} {x : Fin m → D} {Y : Fin a → D} {e : Fin s → D}
    {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {w : Fin a → ℚ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (ε' : Fin s → ℝ)
    (P : Polynomial (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))) (μ : ℕ)
    (hP : P.Monic) (hdeg : P.natDegree = μ)
    (hc : ∀ k < μ, P.coeff k ∈ logTermSpan x Y e w N nY nE ε' (μ - k)) (i : Fin m) :
    ∃ (g : D) (b : logVertexAlgebra x Y e N nY nE),
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((μ * N : ℕ) : ℤ)) g ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b =
        P.eval₂ (logConeMap x Y e N nY nE) (logConeX x Y e N nY nE i) ∧
      ∀ v : RealValuation D, (∀ y, 0 ≤ v y) → ∀ ρ ξ : ℝ, 0 ≤ ρ → ξ < ρ →
        (∀ j, (((w j : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v (Y j)) →
        (∀ j, ((ε' j * ρ : ℝ) : WithTop ℝ) ≤ v (e j)) → v (x i) = (ξ : WithTop ℝ) →
        v g ≤ (((μ : ℝ) * ξ : ℝ) : WithTop ℝ) := by
  classical
  have hex : ∀ k, ∃ (g : D) (b : logVertexAlgebra x Y e N nY nE), k < μ →
      ((∀ v : RealValuation D, (∀ y, 0 ≤ v y) → ∀ ρ : ℝ, 0 ≤ ρ →
        (∀ j, (((w j : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v (Y j)) →
        (∀ j, ((ε' j * ρ : ℝ) : WithTop ℝ) ≤ v (e j)) →
        ((((μ - k : ℕ) : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v g) ∧
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(((μ - k) * N : ℕ) : ℤ)) g ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b =
        logConeMap x Y e N nY nE (P.coeff k)) := by
    intro k
    by_cases hk : k < μ
    · obtain ⟨g, b, h1, h2, h3⟩ := logCompareMove_lift hN hw ε' (μ - k) (hc k hk)
      exact ⟨g, b, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose A B hAB using hex
  refine ⟨x i ^ μ + ∑ k ∈ Finset.range μ, A k * x i ^ k,
    logVertexX x Y e N nY nE i ^ μ + ∑ k ∈ Finset.range μ, B k * logVertexX x Y e N nY nE i ^ k,
    ?_, ?_, ?_⟩
  · simp only [Subalgebra.coe_add, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul]
    rw [AddMonoidAlgebra.single_add, logCompareMove_single_sum]
    have hX : (logVertexX x Y e N nY nE i : Laurent D 1) =
        AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) := rfl
    congr 1
    · rw [hX, AddMonoidAlgebra.single_pow]
      congr 1
      funext t
      simp
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' := Finset.mem_range.1 hk
      rw [(hAB k hk').2.1, hX, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      congr 1
      funext t
      simp only [Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast [Nat.cast_sub hk'.le]
      ring
  · have h1 : P.coeff μ = 1 := by rw [← hdeg]; exact hP.coeff_natDegree
    rw [Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ, h1, map_one, one_mul,
      add_comm, map_add, map_pow, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [map_mul, map_pow, (hAB k (Finset.mem_range.1 hk)).2.2]
    rfl
  · intro v h0 ρ ξ hρ hξ hY hE hx
    have hrest : (((μ : ℝ) * ξ + (ρ - ξ) : ℝ) : WithTop ℝ) ≤
        v (∑ k ∈ Finset.range μ, A k * x i ^ k) := by
      refine AddValuation.map_le_sum v (fun k hk => ?_)
      have hk' := Finset.mem_range.1 hk
      rw [AddValuation.map_mul, AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
      refine le_trans ?_ (add_le_add ((hAB k hk').1 v h0 ρ hρ hY hE) le_rfl)
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      have hkμ : (k : ℝ) + 1 ≤ μ := by exact_mod_cast hk'
      push_cast [Nat.cast_sub hk'.le]
      nlinarith
    by_contra hlt
    rw [not_le] at hlt
    have hxμ : v (x i ^ μ) = (((μ : ℝ) * ξ : ℝ) : WithTop ℝ) := by
      rw [AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
    have hsub : x i ^ μ = (x i ^ μ + ∑ k ∈ Finset.range μ, A k * x i ^ k) -
        ∑ k ∈ Finset.range μ, A k * x i ^ k := by ring
    have hm := AddValuation.map_sub v (x i ^ μ + ∑ k ∈ Finset.range μ, A k * x i ^ k)
      (∑ k ∈ Finset.range μ, A k * x i ^ k)
    rw [← hsub, hxμ] at hm
    have h2 : (((μ : ℝ) * ξ : ℝ) : WithTop ℝ) < (((μ : ℝ) * ξ + (ρ - ξ) : ℝ) : WithTop ℝ) :=
      WithTop.coe_lt_coe.2 (by linarith)
    exact absurd hm (not_le.2 (lt_min hlt (lt_of_lt_of_le h2 hrest)))

theorem logCompare_move (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] :
    ∃ h : ℝ, 0 < h ∧ ∀ (ε' : Fin s → ℝ), (∀ j, 0 ≤ ε' j) →
      (∀ j, (1 - h) * ((nE j : ℝ) / N) ≤ ε' j) → (∀ j, 0 < nE j → 0 < ε' j) →
      ∀ F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m),
        IsLogConeSystem x Y e N nY nE F →
        (∀ i l, 1 ≤ l → l ≤ F.deg →
          (F.f i).coeff (F.deg - l) ∈ logTermSpan x Y e w N nY nE ε' l) →
        ε' ∈ logOmega (e := e) x Y w := by
  classical
  obtain ⟨F₀, hF₀, hnil, -, -⟩ := logCone_exists_system hS.toIsLogConeData
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i,
      ((F₀.f i).eval₂ (logConeMap x Y e N nY nE) (logConeX x Y e N nY nE i)) ^ n = 0 := by
    choose n hn using hnil
    exact ⟨∑ i, n i, fun i => pow_eq_zero_of_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hn i)⟩
  have hNpos : 0 < N := hS.N_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set μ := F₀.deg with hμ
  set K : ℝ := ((μ * n * N : ℕ) : ℝ) + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have := Nat.cast_nonneg (α := ℝ) (μ * n * N); linarith
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  intro ε' hε'0 hε'h _ F hF hcoef
  have hdeg : F.deg = μ := hF.deg_eq.trans hF₀.deg_eq.symm
  have hfi : ∀ i, F.f i = F₀.f i := fun i =>
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
      ((hF.map_eq i).trans (hF₀.map_eq i).symm)
  refine ⟨hε'0, fun i => ?_⟩
  have hμpos : 0 < μ := F₀.deg_pos
  have hc : ∀ k < μ, (F₀.f i).coeff k ∈ logTermSpan x Y e w N nY nE ε' (μ - k) := by
    intro k hk
    have := hcoef i (μ - k) (by omega) (by omega)
    rwa [hfi, hdeg, Nat.sub_sub_self hk.le] at this
  obtain ⟨gi, b, hb, hmk, hval⟩ := logCompareMove_eval hNpos hS.w_eq ε' (F₀.f i) μ
    (F₀.monic i) (F₀.natDegree_eq i) hc i
  have hmkn : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (b ^ n) = 0 := by
    rw [map_pow, hmk, hn i]
  have hbn : ((b ^ n : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      Laurent.monomial (fun _ => -((μ * n * N : ℕ) : ℤ)) (gi ^ n) := by
    rw [SubmonoidClass.coe_pow, hb, AddMonoidAlgebra.single_pow, Laurent.monomial]
    congr 1
    funext t
    simp only [Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hlev := logCompareMove_mem_of_mk_eq_zero x Y e N nY nE hS.mem (μ * n * N) (gi ^ n)
    (b ^ n) hbn hmkn
  intro v hv h0 ρ hρ hz
  have hY : ∀ j, (((w j : ℝ) * ρ : ℝ) : WithTop ℝ) ≤ v (Y j) := fun j => by
    simpa [Fin.append_left] using hz (Fin.castAdd s j)
  have hE : ∀ j, ((ε' j * ρ : ℝ) : WithTop ℝ) ≤ v (e j) := fun j => by
    simpa [Fin.append_right] using hz (Fin.natAdd a j)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ξ, hξ⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hξ, one_mul, WithTop.coe_lt_coe] at hlt
  have hξ0 : 0 ≤ ξ := by
    have := h0 (x i)
    rw [← hξ] at this
    exact_mod_cast this
  have hg := hval v h0 ρ ξ hρ hlt hY hE hξ.symm
  have hw' : ∀ j, (w j : ℝ) = nY j / N := fun j => by rw [hS.w_eq j]; push_cast; ring
  have hh1 : 0 ≤ 1 - 1 / (2 * K) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hlow := hlev v hv h0 ((1 - 1 / (2 * K)) * ρ / N) (by positivity) (fun k => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left, Fin.append_left]
      refine le_trans (WithTop.coe_le_coe.2 ?_) (hY j)
      rw [hw' j]
      have : 0 ≤ (nY j : ℝ) / N * ρ := by positivity
      have e1 : (nY j : ℝ) * ((1 - 1 / (2 * K)) * ρ / N) = (1 - 1 / (2 * K)) * ((nY j : ℝ) / N * ρ) := by
        field_simp
      rw [e1]
      have h2 : 0 ≤ 1 / (2 * K) := by positivity
      nlinarith
    · rw [Fin.append_right, Fin.append_right]
      refine le_trans (WithTop.coe_le_coe.2 ?_) (hE j)
      have e1 : (nE j : ℝ) * ((1 - 1 / (2 * K)) * ρ / N) = (1 - 1 / (2 * K)) * ((nE j : ℝ) / N) * ρ := by
        field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_right (hε'h j) hρ)
  rw [AddValuation.map_pow] at hlow
  have hgn : (n • v gi : WithTop ℝ) ≤ ((n * ((μ : ℝ) * ξ) : ℝ) : WithTop ℝ) := by
    rw [← nsmul_eq_mul, WithTop.coe_nsmul]
    exact nsmul_le_nsmul_right hg n
  have hfin := WithTop.coe_le_coe.1 (le_trans hlow hgn)
  have hKdef : K * (1 - 1 / (2 * K)) = ((μ * n * N : ℕ) : ℝ) + 1 / 2 := by
    rw [hK]; field_simp; ring
  have e2 : (((μ * n * N : ℕ) : ℝ) + 1) * ((1 - 1 / (2 * K)) * ρ / N) =
      (((μ * n * N : ℕ) : ℝ) + 1 / 2) * ρ / N := by
    rw [← hKdef, hK]; ring
  rw [e2] at hfin
  push_cast at hfin
  have e3 : ((μ : ℝ) * n * N + 1 / 2) * ρ / N = (μ : ℝ) * n * ρ + ρ / (2 * N) := by
    field_simp
  rw [e3] at hfin
  have : 0 < ρ / (2 * N) := by
    have : 0 < ρ := lt_of_le_of_lt hξ0 hlt
    positivity
  have hμn : (0 : ℝ) ≤ (μ : ℝ) * n := by positivity
  nlinarith

private theorem logCompareSeg_tau : (Laurent.tau (0 : Fin 1) : Laurent D 1) =
    AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 := by
  have : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = fun _ => (1 : ℤ) := by
    funext t; fin_cases t; rfl
  simp only [Laurent.tau, Laurent.monomial, this]

private theorem logCompareSeg_laurent_isReduced [IsReduced D] : IsReduced (Laurent D 1) := by
  have e : Laurent D 1 ≃+* LaurentPolynomial D :=
    AddMonoidAlgebra.mapDomainRingEquiv D (AddEquiv.funUnique (Fin 1) ℤ)
  have hP : IsReduced (Polynomial D) :=
    isReduced_of_injective (MvPolynomial.uniqueAlgEquiv D Unit).symm.toRingHom
      (MvPolynomial.uniqueAlgEquiv D Unit).symm.injective
  have : IsReduced (LaurentPolynomial D) :=
    isReduced_localizationPreserves (Submonoid.powers (Polynomial.X : Polynomial D))
      (LaurentPolynomial D) hP
  exact isReduced_of_injective e e.injective

private theorem logCompareSeg_vertex_isReduced [IsReduced D] {m a s : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    IsReduced (logVertexAlgebra x Y e N nY nE) := by
  have := logCompareSeg_laurent_isReduced (D := D)
  exact isReduced_of_injective (logVertexAlgebra x Y e N nY nE).val Subtype.val_injective

private theorem logCompareSeg_vertex_isNoetherian [IsNoetherianRing D] {m a s : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    IsNoetherianRing (logVertexAlgebra x Y e N nY nE) := by
  have hfg : (logVertexAlgebra x Y e N nY nE).FG := by
    refine Subalgebra.fg_def.2 ⟨_, ?_, rfl⟩
    exact (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  exact isNoetherianRing_of_fg hfg

private theorem logCompareSeg_single_coeff_mem {I : Ideal D} (d₀ d : Fin 1 → ℤ) {c : D}
    (hc : c ∈ I) : (AddMonoidAlgebra.single d₀ c : Laurent D 1).coeff d ∈ I := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hc
  · exact zero_mem _

private theorem logCompareSeg_neg_coeff_mem {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (b : logVertexAlgebra x Y e N nY nE) (d : Fin 1 → ℤ) (hd : d 0 < 0) :
    (b : Laurent D 1).coeff d ∈ Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range e) := by
  obtain ⟨b, hb⟩ := b
  simp only
  induction hb using Algebra.adjoin_induction generalizing d with
  | mem p hp =>
    rcases hp with ((hT | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hT
      subst hT
      rw [logCompareSeg_tau, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      · exact zero_mem _
      · intro h
        have h' : (1 : ℤ) = d 0 := congrFun h 0
        omega
    · exact logCompareSeg_single_coeff_mem _ _ (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
    · exact logCompareSeg_single_coeff_mem _ _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact logCompareSeg_single_coeff_mem _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  | algebraMap r =>
    have h : algebraMap D (Laurent D 1) r = AddMonoidAlgebra.single 0 r := rfl
    rw [h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    · exact zero_mem _
    · intro h0
      have h' : (0 : ℤ) = d 0 := congrFun h0 0
      omega
  | add p q _ _ hp hq =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hp d hd) (hq d hd)
  | mul p q _ _ hp hq =>
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Ideal.sum_mem _ (fun d₁ _ => Ideal.sum_mem _ (fun d₂ _ => ?_))
    split_ifs with h
    · have h0 := congrFun h 0
      simp only [Pi.add_apply] at h0
      rcases lt_or_ge (d₁ 0) 0 with h1 | h1
      · exact Ideal.mul_mem_right _ _ (hp d₁ h1)
      · exact Ideal.mul_mem_left _ _ (hq d₂ (by omega))
    · exact zero_mem _

private theorem logCompareSeg_T_mem_nonZeroDivisors {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    logVertexT x Y e N nY nE ∈ nonZeroDivisors (logVertexAlgebra x Y e N nY nE) := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;>
  · apply Subtype.ext
    have h := congrArg Subtype.val hz
    simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero] at h ⊢
    have hinv : (Laurent.tau (0 : Fin 1) : Laurent D 1) *
        AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1 = 1 := by
      rw [logCompareSeg_tau, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
      congr 1
      simp
    have hT : ((logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
        Laurent.tau 0 := rfl
    rw [hT] at h
    linear_combination AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) (1 : D) * h -
      (z : Laurent D 1) * hinv

private theorem logCompareSeg_comap_minimal {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    {Q : Ideal (logVertexAlgebra x Y e N nY nE)}
    (hQ : Q ∈ minimalPrimes (logVertexAlgebra x Y e N nY nE)) :
    Q.comap (algebraMap D (logVertexAlgebra x Y e N nY nE)) ∈ minimalPrimes D := by
  classical
  have hQp : Q.IsPrime := hQ.1.1
  have hTQ : logVertexT x Y e N nY nE ∉ Q := fun h =>
    Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ) h
      (logCompareSeg_T_mem_nonZeroDivisors x Y e N nY nE)
  refine ⟨⟨Ideal.IsPrime.comap _, bot_le⟩, fun P' hP' hle => ?_⟩
  have : P'.IsPrime := hP'.1
  let φ : logVertexAlgebra x Y e N nY nE →+* Laurent (D ⧸ P') 1 :=
    (AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (Ideal.Quotient.mk P')).comp
      (logVertexAlgebra x Y e N nY nE).val.toRingHom
  have hφc : ∀ b d, (φ b).coeff d = Ideal.Quotient.mk P' ((b : Laurent D 1).coeff d) := by
    intro b d
    simp only [φ, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
    rfl
  have hQ'p : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hQ'le : RingHom.ker φ ≤ Q := by
    intro b hb
    have hcoeff : ∀ d, (b : Laurent D 1).coeff d ∈ P' := fun d => by
      have h0 := congrArg (fun z => AddMonoidAlgebra.coeff z d) (show φ b = 0 from hb)
      simp only [hφc, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.1 h0
    set S := (b : Laurent D 1).coeff.support with hS
    set M : ℕ := ∑ d ∈ S, (d 0).natAbs with hM
    have hMd : ∀ d ∈ S, 0 ≤ d 0 + M := by
      intro d hd
      have : (d 0).natAbs ≤ M := Finset.single_le_sum (f := fun d : Fin 1 → ℤ => (d 0).natAbs)
        (fun _ _ => Nat.zero_le _) hd
      omega
    have hsum : logVertexT x Y e N nY nE ^ M * b = ∑ d ∈ S,
        algebraMap D (logVertexAlgebra x Y e N nY nE) ((b : Laurent D 1).coeff d) *
          logVertexT x Y e N nY nE ^ (d 0 + M).toNat := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
        Subalgebra.coe_algebraMap]
      have hT : ((logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
          AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 := logCompareSeg_tau
      have halg : ∀ r : D, algebraMap D (Laurent D 1) r = AddMonoidAlgebra.single 0 r :=
        fun r => rfl
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (b : Laurent D 1)]
      rw [Finsupp.sum, Finset.mul_sum, hT]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [halg, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_pow, one_mul,
        one_pow, mul_one]
      congr 1
      funext t
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zero_add]
      simp only [nsmul_eq_mul, mul_one]
      rw [Int.toNat_of_nonneg (hMd d hd)]
      ring
    have hmem : logVertexT x Y e N nY nE ^ M * b ∈ Q := by
      rw [hsum]
      exact Ideal.sum_mem _ (fun d _ => Ideal.mul_mem_right _ _ (hle (hcoeff d)))
    exact (hQp.mem_or_mem hmem).resolve_left (fun h => hTQ (hQp.mem_of_pow_mem _ h))
  have hQle := hQ.2 ⟨hQ'p, bot_le⟩ hQ'le
  intro d hd
  have h1 : φ (algebraMap D _ d) = 0 := hQle hd
  have h2 := congrArg (fun z => AddMonoidAlgebra.coeff z 0) h1
  simp only [hφc, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  have h3 : ((algebraMap D (logVertexAlgebra x Y e N nY nE) d : logVertexAlgebra x Y e N nY nE) :
      Laurent D 1).coeff 0 = d := by
    show (AddMonoidAlgebra.single 0 d : Laurent D 1).coeff 0 = d
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  rw [h3] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

private theorem logCompareSeg_level_vertex {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N₂ : ℕ) (nY₂ : Fin a → ℕ) (nE₂ nE' : Fin s → ℕ) (i : Fin m)
    (hseg : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY₂ j : ℝ)) fun j => (1 - lam) * nE₂ j + lam * nE' j) N₂) :
    logVertexX x Y e N₂ nY₂ nE' i ∈ valuativeLevel
      (Fin.append (logVertexY x Y e N₂ nY₂ nE') (logVertexE x Y e N₂ nY₂ nE'))
      (Fin.append (fun j => (nY₂ j : ℝ)) fun j => (nE₂ j : ℝ)) N₂ := by
  intro v hv h0 r hr hz
  have hT : v (logVertexT x Y e N₂ nY₂ nE') ≠ ⊤ := by
    intro h
    exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hv)
      ((AddValuation.mem_supp_iff _ _).2 h) (logCompareSeg_T_mem_nonZeroDivisors x Y e N₂ nY₂ nE')
  obtain ⟨σ, hσ⟩ := WithTop.ne_top_iff_exists.1 hT
  have hσ0 : 0 ≤ σ := by
    have := h0 (logVertexT x Y e N₂ nY₂ nE')
    rw [← hσ] at this
    exact_mod_cast this
  let u := v.comap (algebraMap D (logVertexAlgebra x Y e N₂ nY₂ nE'))
  have hu : u.supp ∈ minimalPrimes D := by
    rw [AddValuation.comap_supp]
    exact logCompareSeg_comap_minimal x Y e N₂ nY₂ nE' hv
  have halg : ∀ r : D, algebraMap D (Laurent D 1) r = AddMonoidAlgebra.single 0 r := fun r => rfl
  have hTc : ((logVertexT x Y e N₂ nY₂ nE' : logVertexAlgebra x Y e N₂ nY₂ nE') : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 := logCompareSeg_tau
  have hsplit : ∀ (k : ℕ) (c : D) (w : logVertexAlgebra x Y e N₂ nY₂ nE'),
      (w : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) c →
      u c = v w + ((k * σ : ℝ) : WithTop ℝ) := by
    intro k c w hw
    have : algebraMap D (logVertexAlgebra x Y e N₂ nY₂ nE') c =
        w * logVertexT x Y e N₂ nY₂ nE' ^ k := by
      apply Subtype.ext
      rw [Subalgebra.coe_algebraMap, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hw, hTc, halg,
        AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
      simp only [nsmul_eq_mul, mul_one]
      ring
    show v (algebraMap D _ c) = _
    rw [this, AddValuation.map_mul, AddValuation.map_pow, ← hσ, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hY : ∀ j, ((nY₂ j * r + nY₂ j * σ : ℝ) : WithTop ℝ) ≤ u (Y j) := by
    intro j
    rw [hsplit (nY₂ j) (Y j) (logVertexY x Y e N₂ nY₂ nE' j) rfl, WithTop.coe_add]
    refine add_le_add ?_ le_rfl
    have := hz (Fin.castAdd s j)
    simpa [Fin.append_left] using this
  have hE : ∀ j, ((nE₂ j * r + nE' j * σ : ℝ) : WithTop ℝ) ≤ u (e j) := by
    intro j
    rw [hsplit (nE' j) (e j) (logVertexE x Y e N₂ nY₂ nE' j) rfl, WithTop.coe_add]
    refine add_le_add ?_ le_rfl
    have := hz (Fin.natAdd a j)
    simpa [Fin.append_right] using this
  have hxs := hsplit N₂ (x i) (logVertexX x Y e N₂ nY₂ nE' i) rfl
  rcases (add_nonneg hr hσ0).lt_or_eq with hpos | hzero
  · set lam := σ / (r + σ) with hlam
    have hl0 : 0 ≤ lam := div_nonneg hσ0 hpos.le
    have hl1 : lam ≤ 1 := (div_le_one hpos).2 (by linarith)
    have key := hseg lam hl0 hl1 u hu (fun y => h0 _) (r + σ) hpos.le (fun k => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · rw [Fin.append_left, Fin.append_left]
        refine le_trans (le_of_eq ?_) (hY j)
        congr 1
        ring
      · rw [Fin.append_right, Fin.append_right]
        refine le_trans (le_of_eq ?_) (hE j)
        congr 1
        rw [hlam]
        field_simp
        ring)
    rw [hxs] at key
    induction hvx : v (logVertexX x Y e N₂ nY₂ nE' i) using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      rw [hvx] at key
      rw [← WithTop.coe_add, WithTop.coe_le_coe] at key
      rw [WithTop.coe_le_coe]
      nlinarith
  · have hr0 : r = 0 := by linarith
    subst hr0
    simpa using h0 (logVertexX x Y e N₂ nY₂ nE' i)

private theorem logCompareSeg_mkT_eq_zero {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) {k : ℕ} (hk : 0 < k)
    (w : logVertexAlgebra x Y e N nY nE) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (w * logVertexT x Y e N nY nE ^ k) = 0 := by
  have hT : Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
      (logVertexT x Y e N nY nE) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  rw [map_mul, map_pow, hT, zero_pow hk.ne', mul_zero]

private theorem logCompareSeg_monomial_coe {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ) :
    (((∏ j, logVertexY x Y e N nY nE j ^ β j) * ∏ j, logVertexE x Y e N nY nE j ^ γ j :
      logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single
        (fun _ => -((∑ j, nY j * β j + ∑ j, nE j * γ j : ℕ) : ℤ))
        ((∏ j, Y j ^ β j) * ∏ j, e j ^ γ j) := by
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow,
    logVertexY, logVertexE, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single]
  congr 1
  funext t
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  push_cast
  have e1 : ∑ x, (β x : ℤ) * (nY x : ℤ) = ∑ x, (nY x : ℤ) * (β x : ℤ) :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have e2 : ∑ x, (γ x : ℤ) * (nE x : ℤ) = ∑ x, (nE x : ℤ) * (γ x : ℤ) :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [e1, e2]
  ring

private theorem logCompareSeg_term_zero {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (hN : 0 < N)
    (hnY : ∀ j, 0 < nY j) (hpos : ∀ j, 0 < nE j) (l : ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ)
    (hβ : l * N ≤ ∑ j, nY j * β j + ∑ j, nE j * γ j) {t : D}
    (ht : t ∈ Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range e)) :
    ∃ b : logVertexAlgebra x Y e N nY nE,
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((l * N : ℕ) : ℤ))
        (t * ((∏ j, Y j ^ β j) * ∏ j, e j ^ γ j)) ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b = 0 := by
  have halg : ∀ r : D, algebraMap D (Laurent D 1) r = AddMonoidAlgebra.single 0 r := fun r => rfl
  have hTc : ((logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 := logCompareSeg_tau
  set mono := (∏ j, logVertexY x Y e N nY nE j ^ β j) * ∏ j, logVertexE x Y e N nY nE j ^ γ j
  have hmono := logCompareSeg_monomial_coe x Y e N nY nE β γ
  have hgen : ∀ (g : D) (k : ℕ) (G' : logVertexAlgebra x Y e N nY nE), 0 < k →
      (G' : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -(k : ℤ)) g →
      ∃ b : logVertexAlgebra x Y e N nY nE,
        (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((l * N : ℕ) : ℤ))
          (g * ((∏ j, Y j ^ β j) * ∏ j, e j ^ γ j)) ∧
        Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b = 0 := by
    intro g k G' hk hG'
    refine ⟨G' * mono * logVertexT x Y e N nY nE ^
      (k + (∑ j, nY j * β j + ∑ j, nE j * γ j) - l * N), ?_,
      logCompareSeg_mkT_eq_zero x Y e N nY nE (by omega) _⟩
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hG', hmono, hTc,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
    congr 1
    funext t
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, mul_one]
    push_cast [Nat.cast_sub (show l * N ≤ k + (∑ j, nY j * β j + ∑ j, nE j * γ j) by omega)]
    ring
  induction ht using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact hgen _ N (logVertexX x Y e N nY nE i) hN rfl
    · exact hgen _ (nY j) (logVertexY x Y e N nY nE j) (hnY j) rfl
    · exact hgen _ (nE j) (logVertexE x Y e N nY nE j) (hpos j) rfl
  | zero => exact ⟨0, by simp, by simp⟩
  | add t₁ t₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, hm₁⟩ := h₁
    obtain ⟨b₂, hb₂, hm₂⟩ := h₂
    exact ⟨b₁ + b₂, by rw [Subalgebra.coe_add, hb₁, hb₂, ← AddMonoidAlgebra.single_add, add_mul],
      by rw [map_add, hm₁, hm₂, add_zero]⟩
  | smul r t _ h =>
    obtain ⟨b₁, hb₁, hm₁⟩ := h
    refine ⟨algebraMap D _ r * b₁, ?_, by rw [map_mul, hm₁, mul_zero]⟩
    rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, hb₁, halg,
      AddMonoidAlgebra.single_mul_single, zero_add, smul_eq_mul, mul_assoc]

private def logCompareSeg_monoVal {σ A : Type*} [CommRing A] (wt : σ → ℝ)
    (p : MvPolynomial σ A) : WithTop ℝ :=
  p.support.inf fun m => ((Finsupp.weight wt m : ℝ) : WithTop ℝ)

private theorem logCompareSeg_monoVal_le {σ A : Type*} [CommRing A] (wt : σ → ℝ)
    {p : MvPolynomial σ A} {m : σ →₀ ℕ} (hm : m ∈ p.support) :
    logCompareSeg_monoVal wt p ≤ ((Finsupp.weight wt m : ℝ) : WithTop ℝ) :=
  Finset.inf_le hm

private theorem logCompareSeg_le_monoVal {σ A : Type*} [CommRing A] (wt : σ → ℝ)
    {p : MvPolynomial σ A} {c : WithTop ℝ}
    (h : ∀ m ∈ p.support, c ≤ ((Finsupp.weight wt m : ℝ) : WithTop ℝ)) :
    c ≤ logCompareSeg_monoVal wt p :=
  Finset.le_inf h

private theorem logCompareSeg_monoVal_mul {σ A : Type*} [CommRing A] [IsDomain A] (wt : σ → ℝ)
    (p q : MvPolynomial σ A) :
    logCompareSeg_monoVal wt (p * q) = logCompareSeg_monoVal wt p + logCompareSeg_monoVal wt q := by
  classical
  by_cases hp : p = 0
  · simp [hp, logCompareSeg_monoVal]
  by_cases hq : q = 0
  · simp [hq, logCompareSeg_monoVal]
  obtain ⟨mp, hmp, hminp⟩ := Finset.exists_min_image p.support (fun m => Finsupp.weight wt m)
    (MvPolynomial.support_nonempty.2 hp)
  obtain ⟨mq, hmq, hminq⟩ := Finset.exists_min_image q.support (fun m => Finsupp.weight wt m)
    (MvPolynomial.support_nonempty.2 hq)
  have hvp : logCompareSeg_monoVal wt p = ((Finsupp.weight wt mp : ℝ) : WithTop ℝ) :=
    le_antisymm (logCompareSeg_monoVal_le wt hmp)
      (logCompareSeg_le_monoVal wt fun m hm => WithTop.coe_le_coe.2 (hminp m hm))
  have hvq : logCompareSeg_monoVal wt q = ((Finsupp.weight wt mq : ℝ) : WithTop ℝ) :=
    le_antisymm (logCompareSeg_monoVal_le wt hmq)
      (logCompareSeg_le_monoVal wt fun m hm => WithTop.coe_le_coe.2 (hminq m hm))
  rw [hvp, hvq, ← WithTop.coe_add]
  set a := Finsupp.weight wt mp
  set b := Finsupp.weight wt mq
  refine le_antisymm ?_ ?_
  ·
    set pa := MvPolynomial.weightedHomogeneousComponent wt a p
    set qb := MvPolynomial.weightedHomogeneousComponent wt b q
    have hpa : pa ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.coeff mp) h
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl,
        MvPolynomial.coeff_zero_apply] at this
      exact (MvPolynomial.mem_support_iff.1 hmp) this
    have hqb : qb ≠ 0 := by
      intro h
      have := congrArg (MvPolynomial.coeff mq) h
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl,
        MvPolynomial.coeff_zero_apply] at this
      exact (MvPolynomial.mem_support_iff.1 hmq) this
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.2 (mul_ne_zero hpa hqb)
    have hw0 : Finsupp.weight wt m0 = a + b := by
      have := (MvPolynomial.IsWeightedHomogeneous.mul
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous a p)
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous b q))
        (MvPolynomial.mem_support_iff.1 hm0)
      exact this
    have hcoeff : MvPolynomial.coeff m0 (p * q) = MvPolynomial.coeff m0 (pa * qb) := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [MvPolynomial.coeff_weightedHomogeneousComponent,
        MvPolynomial.coeff_weightedHomogeneousComponent]
      have hx' : x.1 + x.2 = m0 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      by_cases h1 : MvPolynomial.coeff x.1 p = 0
      · simp [h1]
      by_cases h2 : MvPolynomial.coeff x.2 q = 0
      · simp [h2]
      have e1 := hminp x.1 (MvPolynomial.mem_support_iff.2 h1)
      have e2 := hminq x.2 (MvPolynomial.mem_support_iff.2 h2)
      have hsum : Finsupp.weight wt x.1 + Finsupp.weight wt x.2 = a + b := by
        rw [← map_add, hx', hw0]
      rw [if_pos (by linarith), if_pos (by linarith)]
    have hm0' : m0 ∈ (p * q).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact MvPolynomial.mem_support_iff.1 hm0
    exact (logCompareSeg_monoVal_le wt hm0').trans (by rw [hw0])
  · refine logCompareSeg_le_monoVal wt fun m hm => ?_
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hm)
    rw [map_add, WithTop.coe_le_coe]
    exact add_le_add (hminp m1 hm1) (hminq m2 hm2)

private def logCompareSeg_monoValuation {σ A : Type*} [CommRing A] [IsDomain A] (wt : σ → ℝ) :
    RealValuation (MvPolynomial σ A) :=
  AddValuation.of (logCompareSeg_monoVal wt) (by simp [logCompareSeg_monoVal])
    (by
      classical
      rw [logCompareSeg_monoVal, MvPolynomial.support_one]
      simp)
    (fun p q => by
      classical
      refine logCompareSeg_le_monoVal wt fun m hm => ?_
      rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
      · exact (min_le_left _ _).trans (logCompareSeg_monoVal_le wt h)
      · exact (min_le_right _ _).trans (logCompareSeg_monoVal_le wt h))
    (logCompareSeg_monoVal_mul wt)

private theorem logCompareSeg_monoValuation_apply {σ A : Type*} [CommRing A] [IsDomain A]
    (wt : σ → ℝ) (p : MvPolynomial σ A) :
    logCompareSeg_monoValuation wt p = logCompareSeg_monoVal wt p := rfl

private theorem logCompareSeg_monoVal_X {σ A : Type*} [CommRing A] [IsDomain A] (wt : σ → ℝ)
    (v : σ) : logCompareSeg_monoValuation (A := A) wt (MvPolynomial.X v) = (wt v : WithTop ℝ) := by
  classical
  rw [logCompareSeg_monoValuation_apply, logCompareSeg_monoVal, MvPolynomial.support_X,
    Finset.inf_singleton, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul]

private theorem logCompareSeg_monoVal_C_nonneg {σ A : Type*} [CommRing A] [IsDomain A]
    (wt : σ → ℝ) (r : A) : 0 ≤ logCompareSeg_monoValuation (σ := σ) wt (MvPolynomial.C r) := by
  classical
  rw [logCompareSeg_monoValuation_apply]
  refine logCompareSeg_le_monoVal wt (fun mo hmo => ?_)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hmo
  split_ifs at hmo with h
  · subst h; simp
  · exact absurd rfl hmo

private theorem logCompareSeg_val_prod_pow_ge {R : Type*} [CommRing R] (v : RealValuation R)
    {ι : Type*} (S : Finset ι) (z : ι → R) (k : ι → ℕ) (c : ι → ℝ)
    (h : ∀ j ∈ S, (c j : WithTop ℝ) ≤ v (z j)) :
    ((∑ j ∈ S, (k j : ℝ) * c j : ℝ) : WithTop ℝ) ≤ v (∏ j ∈ S, z j ^ k j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [AddValuation.map_one]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, AddValuation.map_mul, WithTop.coe_add]
    refine add_le_add ?_ (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    rw [AddValuation.map_pow, ← nsmul_eq_mul, WithTop.coe_nsmul]
    exact nsmul_le_nsmul_right (h j (Finset.mem_insert_self j S)) _

private theorem logCompareSeg_newton {R E : Type*} [CommRing R] [IsDomain R] [CommRing E]
    [Algebra R E] [Module.Finite R E] (ν : RealValuation R) (hν : ∀ r, ν r = ⊤ → r = 0) (z : E)
    (P : Polynomial R) (hP : P.Monic) (hP0 : ∀ k, 0 ≤ ν (P.coeff k))
    (hz : Polynomial.aeval z P = 0) (p : Polynomial R)
    (hp : p.map (algebraMap R (FractionRing R)) = genericCharpoly R E z) (k : ℕ) :
    0 ≤ ν (p.coeff k) := by
  classical
  let ν' : Valuation R (Multiplicative (WithTop ℝ)ᵒᵈ) := ν
  have hS : nonZeroDivisors R ≤ ν'.supp.primeCompl := by
    intro r hr hsupp
    exact nonZeroDivisors.ne_zero hr (hν r ((AddValuation.mem_supp_iff ν r).1 hsupp))
  let νK0 := Valuation.extendToLocalization (v := ν') hS (FractionRing R)
  let νK : RealValuation (FractionRing R) := νK0
  have hνK : ∀ r, νK (algebraMap R (FractionRing R) r) = ν r := fun r =>
    Valuation.extendToLocalization_apply_map_apply ν' hS (FractionRing R) r
  obtain ⟨W, hW⟩ := RealValuation.exists_extension
    (L := FractionRing R) (E := AlgebraicClosure (FractionRing R)) νK

  have hPK : (P.map (algebraMap R (FractionRing R))).Monic := hP.map _
  have hPnn := (weakNewton_roots_ge_iff νK W hW hPK (IsAlgClosed.splits _) 0).2 (fun l _ => by
    rw [Polynomial.coeff_map, hνK]
    simpa using hP0 _)
  have hroot : ∀ g : GeometricPoint R E, 0 ≤ W (g z) := by
    intro g
    have h1 : Polynomial.aeval (g z) P = 0 := by
      rw [Polynomial.aeval_algHom_apply, hz, map_zero]
    have hmem : g z ∈ ((P.map (algebraMap R (FractionRing R))).map
        (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))).roots := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.mem_roots
        ((hP.map _).ne_zero), Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact h1
    simpa using hPnn _ hmem
  obtain ⟨S, m, hS_all, -, -, hprod⟩ := genericCharpoly_eq_prod_geometricPoint (R := R) (E := E)
  have hχ := (weakNewton_roots_ge_iff νK W hW (genericCharpoly_monic z)
    (IsAlgClosed.splits _) 0).1 (fun θ hθ => by
      rw [hprod z] at hθ
      have hr := Polynomial.isRoot_of_mem_roots hθ
      rw [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hr
      obtain ⟨g, -, hg⟩ := hr
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hg
      have := IsNilpotent.eq_zero ⟨_, hg⟩
      rw [sub_eq_zero] at this
      simpa [this] using hroot g)
  by_cases hk : k ≤ (genericCharpoly R E z).natDegree
  · have := hχ ((genericCharpoly R E z).natDegree - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk, ← hp, Polynomial.coeff_map, hνK] at this
    simpa using this
  · have hk' : p.natDegree < k := by
      have : p.natDegree = (genericCharpoly R E z).natDegree := by
        rw [← hp, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R _)]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk', AddValuation.map_zero]
    exact le_top

private theorem logCompareSeg_span_induction {B : Type*} [CommRing B] {S : Set B} (P : B → Prop)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) (hgen : ∀ g ∈ S, ∀ d : B, P (d * g))
    {c : B} (hc : c ∈ Ideal.span S) : P c := by
  have H : ∀ d : B, P (d * c) := by
    induction hc using Submodule.span_induction with
    | mem g hg => exact hgen g hg
    | zero => intro d; simpa using h0
    | add a b _ _ ha hb => intro d; rw [mul_add]; exact hadd _ _ (ha d) (hb d)
    | smul r a _ ha => intro d; rw [smul_eq_mul, ← mul_assoc]; exact ha (d * r)
  simpa using H 1

set_option maxHeartbeats 1000000 in
private theorem logCompareSeg_good {m a s : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)]
    (q : ℕ) (hq : 0 < q) (nE' : Fin s → ℕ) (l : ℕ)
    {c : logVertexAlgebra x Y e (N * q) (fun j => nY j * q) nE'}
    (hc : c ∈ valuativeMonomialIdeal
      (Fin.append (logVertexY x Y e (N * q) (fun j => nY j * q) nE')
        (logVertexE x Y e (N * q) (fun j => nY j * q) nE'))
      (Fin.append (fun j => nY j * q) (fun j => nE j * q)) (l * (N * q))) :
    ∃ (b : logVertexAlgebra x Y e N nY nE)
      (Qc : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)),
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((l * N : ℕ) : ℤ))
        ((c : Laurent D 1).coeff (fun _ => -((l * (N * q) : ℕ) : ℤ))) ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b = logConeMap x Y e N nY nE Qc ∧
      0 ≤ logCompareSeg_monoValuation
        (Sum.elim (fun _ => (0 : ℝ)) (fun j : {j // 0 < nE j} => (nE' j.1 : ℝ) - nE j.1 * q)) Qc := by
  classical
  set wt : LogConeVar a nE → ℝ :=
    Sum.elim (fun _ => (0 : ℝ)) (fun j : {j // 0 < nE j} => (nE' j.1 : ℝ) - nE j.1 * q)

  have halg : ∀ r : D, algebraMap D (Laurent D 1) r = AddMonoidAlgebra.single 0 r := fun r => rfl
  have hTc : ((logVertexT x Y e N nY nE : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ => (1 : ℤ)) 1 := logCompareSeg_tau
  unfold valuativeMonomialIdeal at hc
  refine logCompareSeg_span_induction (P := fun c : logVertexAlgebra x Y e (N * q)
      (fun j => nY j * q) nE' => ∃ (b : logVertexAlgebra x Y e N nY nE)
      (Qc : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)),
      (b : Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((l * N : ℕ) : ℤ))
        ((c : Laurent D 1).coeff (fun _ => -((l * (N * q) : ℕ) : ℤ))) ∧
      Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b = logConeMap x Y e N nY nE Qc ∧
      0 ≤ logCompareSeg_monoValuation wt Qc) ?_ ?_ ?_ hc
  · exact ⟨0, 0, by simp, by simp, by rw [AddValuation.map_zero]; exact le_top⟩
  · rintro c₁ c₂ ⟨b₁, Q₁, hb₁, hm₁, hv₁⟩ ⟨b₂, Q₂, hb₂, hm₂, hv₂⟩
    refine ⟨b₁ + b₂, Q₁ + Q₂, ?_, by rw [RingHom.map_add, RingHom.map_add, hm₁, hm₂], ?_⟩
    · rw [Subalgebra.coe_add, Subalgebra.coe_add, hb₁, hb₂, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, AddMonoidAlgebra.single_add]
    · exact le_trans (le_min hv₁ hv₂) (AddValuation.map_add _ _ _)
  rintro g ⟨β, hβ, rfl⟩ d
  set βY : Fin a → ℕ := fun j => β (Fin.castAdd s j) with hβY
  set βE : Fin s → ℕ := fun j => β (Fin.natAdd a j) with hβE
  have hprod : (∏ k, (Fin.append (logVertexY x Y e (N * q) (fun j => nY j * q) nE')
      (logVertexE x Y e (N * q) (fun j => nY j * q) nE')) k ^ β k) =
      (∏ j, logVertexY x Y e (N * q) (fun j => nY j * q) nE' j ^ βY j) *
        ∏ j, logVertexE x Y e (N * q) (fun j => nY j * q) nE' j ^ βE j := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, βY, βE]
  have hcoe := logCompareSeg_monomial_coe x Y e (N * q) (fun j => nY j * q) nE' βY βE
  set SY := ∑ j, nY j * βY j with hSY
  set SE := ∑ j, nE j * βE j with hSE
  set SEp := ∑ j, nE' j * βE j with hSEp
  have hSYq : ∑ j, nY j * q * βY j = q * SY := by
    rw [hSY, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hβ' : l * (N * q) ≤ q * SY + q * SE := by
    rw [Fin.sum_univ_add] at hβ
    simp only [Fin.append_left, Fin.append_right] at hβ
    have e2 : ∑ j, nE j * q * β (Fin.natAdd a j) = q * SE := by
      rw [hSE, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    have e1 : ∑ j, nY j * q * β (Fin.castAdd s j) = q * SY := hSYq
    omega
  have hle : l * N ≤ SY + SE := by
    have : q * (l * N) ≤ q * (SY + SE) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hq
  rw [hSYq] at hcoe

  have hcoeff : (((d * ((∏ j, logVertexY x Y e (N * q) (fun j => nY j * q) nE' j ^ βY j) *
      ∏ j, logVertexE x Y e (N * q) (fun j => nY j * q) nE' j ^ βE j) :
      logVertexAlgebra x Y e (N * q) (fun j => nY j * q) nE') : Laurent D 1).coeff
        (fun _ => -((l * (N * q) : ℕ) : ℤ))) =
      (d : Laurent D 1).coeff (fun _ => -((l * (N * q) : ℕ) : ℤ) + ((q * SY + SEp : ℕ) : ℤ)) *
        ((∏ j, Y j ^ βY j) * ∏ j, e j ^ βE j) := by
    rw [MulMemClass.coe_mul, hcoe, AddMonoidAlgebra.coeff_mul_single_apply]
    congr 2
    funext t
    simp
  rw [hprod, hcoeff]
  by_cases hj : -((l * (N * q) : ℕ) : ℤ) + ((q * SY + SEp : ℕ) : ℤ) < 0
  · obtain ⟨b, hb, hm⟩ := logCompareSeg_term_zero x Y e N nY nE hN hnY hpos l βY βE hle
      (logCompareSeg_neg_coeff_mem x Y e (N * q) (fun j => nY j * q) nE' d
        (fun _ => -((l * (N * q) : ℕ) : ℤ) + ((q * SY + SEp : ℕ) : ℤ)) hj)
    exact ⟨b, 0, hb, by rw [hm, map_zero], by rw [AddValuation.map_zero]; exact le_top⟩
  · push Not at hj
    have hj' : l * (N * q) ≤ q * SY + SEp := by
      have : ((l * (N * q) : ℕ) : ℤ) ≤ ((q * SY + SEp : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    set c₀ := (d : Laurent D 1).coeff
      (fun _ => -((l * (N * q) : ℕ) : ℤ) + ((q * SY + SEp : ℕ) : ℤ))
    have hmonoBB := logCompareSeg_monomial_coe x Y e N nY nE βY βE
    have hb : (((algebraMap D (logVertexAlgebra x Y e N nY nE) c₀ *
        ((∏ j, logVertexY x Y e N nY nE j ^ βY j) * ∏ j, logVertexE x Y e N nY nE j ^ βE j) *
        logVertexT x Y e N nY nE ^ (SY + SE - l * N)) : logVertexAlgebra x Y e N nY nE) :
        Laurent D 1) = AddMonoidAlgebra.single (fun _ => -((l * N : ℕ) : ℤ))
          (c₀ * ((∏ j, Y j ^ βY j) * ∏ j, e j ^ βE j)) := by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, Subalgebra.coe_algebraMap,
        SubmonoidClass.coe_pow, hmonoBB, hTc, halg, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_pow, mul_one,
        zero_add]
      congr 1
      funext t
      simp only [Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, mul_one]
      push_cast [Nat.cast_sub hle]
      rw [hSY, hSE]
      push_cast
      ring
    by_cases hex : SY + SE = l * N
    · refine ⟨_, MvPolynomial.C (Ideal.Quotient.mk _ c₀) *
        (∏ j, MvPolynomial.X (Sum.inl j) ^ βY j) *
        ∏ j : {j : Fin s // 0 < nE j}, MvPolynomial.X (Sum.inr j) ^ βE j.1, hb, ?_, ?_⟩
      · rw [hex, Nat.sub_self, pow_zero, mul_one, map_mul, map_mul, map_prod, map_prod]
        simp only [map_pow, map_mul, map_prod, Ideal.Quotient.mk_algebraMap, logConeMap,
          MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.kerLift_mk, logConeGen]
        rw [mul_assoc]
        congr 2
        exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv hpos)
          (fun j : {j : Fin s // 0 < nE j} => Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
            (logVertexE x Y e N nY nE j.1) ^ βE j.1)
          (fun j => Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})
            (logVertexE x Y e N nY nE j) ^ βE j) (fun j => rfl)).symm
      · rw [AddValuation.map_mul, AddValuation.map_mul]
        have hC := logCompareSeg_monoVal_C_nonneg (A := logConeBase x Y e N nY nE) wt
          (Ideal.Quotient.mk _ c₀)
        have hinl := logCompareSeg_val_prod_pow_ge (logCompareSeg_monoValuation wt) Finset.univ
          (fun j : Fin a => (MvPolynomial.X (Sum.inl j) :
            MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))) βY (fun _ => 0)
          (fun j _ => by rw [logCompareSeg_monoVal_X]; simp [wt])
        have hinr := logCompareSeg_val_prod_pow_ge (logCompareSeg_monoValuation wt) Finset.univ
          (fun j : {j : Fin s // 0 < nE j} => (MvPolynomial.X (Sum.inr j) :
            MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))) (fun j => βE j.1)
          (fun j => (nE' j.1 : ℝ) - nE j.1 * q)
          (fun j _ => by rw [logCompareSeg_monoVal_X]; exact le_rfl)
        have hsum : 0 ≤ ∑ j : {j : Fin s // 0 < nE j}, (βE j.1 : ℝ) * ((nE' j.1 : ℝ) - nE j.1 * q) := by
          rw [show (∑ j : {j : Fin s // 0 < nE j}, (βE j.1 : ℝ) * ((nE' j.1 : ℝ) - nE j.1 * q)) =
              ∑ j : Fin s, (βE j : ℝ) * ((nE' j : ℝ) - nE j * q) from
            Fintype.sum_equiv (Equiv.subtypeUnivEquiv hpos) _ _ (fun j => rfl)]
          have h1 : q * SE ≤ SEp := by nlinarith
          have h2 : ((q * SE : ℕ) : ℝ) ≤ (SEp : ℝ) := by exact_mod_cast h1
          have e1 : ∑ j, (βE j : ℝ) * ((nE' j : ℝ) - nE j * q) = (SEp : ℝ) - ((q * SE : ℕ) : ℝ) := by
            rw [hSEp, hSE]
            push_cast
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
          linarith
        simp only [mul_zero, Finset.sum_const_zero] at hinl
        calc (0 : WithTop ℝ) ≤ 0 + ((0 : ℝ) : WithTop ℝ) +
              ((∑ j : {j : Fin s // 0 < nE j}, (βE j.1 : ℝ) * ((nE' j.1 : ℝ) - nE j.1 * q) : ℝ) :
                WithTop ℝ) := by
              rw [WithTop.coe_zero, add_zero, zero_add]
              exact_mod_cast hsum
          _ ≤ _ := add_le_add (add_le_add hC hinl) hinr
    · refine ⟨_, 0, hb, ?_, by rw [AddValuation.map_zero]; exact le_top⟩
      rw [map_zero]
      exact logCompareSeg_mkT_eq_zero x Y e N nY nE (by omega) _

private theorem logCompareSeg_monoVal_ne_top {σ A : Type*} [CommRing A] [IsDomain A] (wt : σ → ℝ)
    (r : MvPolynomial σ A) (h : logCompareSeg_monoValuation wt r = ⊤) : r = 0 := by
  by_contra hr
  obtain ⟨mo, hmo⟩ := MvPolynomial.support_nonempty.2 hr
  have := logCompareSeg_monoVal_le wt hmo
  rw [← logCompareSeg_monoValuation_apply, h] at this
  exact WithTop.coe_ne_top (top_le_iff.1 this)

private theorem logCompareSeg_weight_apply {a s : ℕ} {nE : Fin s → ℕ} (f : Fin s → ℝ)
    (b : LogConeVar a nE →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ => (0 : ℝ)) (fun j : {j // 0 < nE j} => f j.1)) b =
      ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * f j.1 := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [nsmul_eq_mul]

private theorem logCompareSeg_append_cast {a s : ℕ} (f : Fin a → ℕ) (g : Fin s → ℕ) :
    (fun k => ((Fin.append f g k : ℕ) : ℝ)) =
      Fin.append (fun j => (f j : ℝ)) (fun j => (g j : ℝ)) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

private theorem logCompareSeg_level_mono {n : ℕ} (z : Fin n → D) {ω ω' : Fin n → ℝ}
    (h : ∀ k, ω k ≤ ω' k) (a : ℝ) {g : D} (hg : g ∈ valuativeLevel z ω a) :
    g ∈ valuativeLevel z ω' a := by
  intro v hv h0 r hr hz
  exact hg v hv h0 r hr
    (fun k => le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right (h k) hr)) (hz k))

private theorem logCompareSeg_single_sum {ι : Type*} (S : Finset ι) (f : ι → D)
    (d : Fin 1 → ℤ) : (AddMonoidAlgebra.single d (∑ k ∈ S, f k) : Laurent D 1) =
      ∑ k ∈ S, AddMonoidAlgebra.single d (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, AddMonoidAlgebra.single_add, ih]

private theorem logCompareSeg_fixed (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)] (δ : Fin s → ℝ) {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → (fun j => (nE j : ℝ) / N + t * δ j) ∈ logOmega (e := e) x Y w)
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) (i : Fin m) (K : ℕ) (hK : 0 < K) (k : ℕ)
    (b : LogConeVar a nE →₀ ℕ) (hb : b ∈ ((F.f i).coeff k).support) :
    0 ≤ ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * (⌈(K : ℝ) * δ j.1⌉ : ℝ) := by
  classical
  have := hS.germ.isReduced
  have := hS.germ.isNoetherianRing
  have hN : 0 < N := hS.N_pos
  have hnY : ∀ j, 0 < nY j := hS.nY_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨K', hK'⟩ := exists_nat_one_div_lt ht₀
  set Kp : ℕ := K' + 1 with hKp
  have hKpr : (0 : ℝ) < Kp := by positivity
  set t₁ : ℝ := 1 / (Kp : ℝ) with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  have ht₁le : t₁ ≤ t₀ := by
    rw [ht₁, hKp]; push_cast; exact hK'.le
  set q : ℕ := K * Kp with hqdef
  have hq : 0 < q := Nat.mul_pos hK (by omega)
  set cδ : Fin s → ℤ := fun j => ⌈(K : ℝ) * δ j⌉ with hcδ
  have hε1 : ∀ j, 0 ≤ (nE j : ℝ) / N + t₁ * δ j := (hseg t₁ ht₁0.le ht₁le).1
  have hqt : (N : ℝ) * q * t₁ = N * K := by
    rw [hqdef, ht₁]; push_cast; field_simp
  have hnn : ∀ j, 0 ≤ ((nE j * q : ℕ) : ℤ) + N * cδ j := by
    intro j
    have h1 : ((K : ℝ) * δ j) ≤ (cδ j : ℝ) := Int.le_ceil _
    have h2 : (0 : ℝ) ≤ (N * q : ℝ) * ((nE j : ℝ) / N + t₁ * δ j) :=
      mul_nonneg (by positivity) (hε1 j)
    have h3 : (N * q : ℝ) * ((nE j : ℝ) / N + t₁ * δ j) = (nE j * q : ℝ) + N * K * δ j := by
      calc (N * q : ℝ) * ((nE j : ℝ) / N + t₁ * δ j) =
            (nE j * q : ℝ) * (N / N) + (N * q * t₁) * δ j := by ring
        _ = (nE j * q : ℝ) + N * K * δ j := by rw [div_self hNr.ne', mul_one, hqt]
    have : (0 : ℝ) ≤ ((nE j * q : ℕ) : ℝ) + N * (cδ j : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast this
  set nE' : Fin s → ℕ := fun j => (((nE j * q : ℕ) : ℤ) + N * cδ j).toNat with hnE'
  have hnE'z : ∀ j, ((nE' j : ℕ) : ℤ) = ((nE j * q : ℕ) : ℤ) + N * cδ j := fun j =>
    Int.toNat_of_nonneg (hnn j)
  have hnE'r : ∀ j, ((nE' j : ℕ) : ℝ) = ((nE j * q : ℕ) : ℝ) + N * (cδ j : ℝ) := fun j => by
    exact_mod_cast hnE'z j
  have hw' : ∀ j, (w j : ℝ) = nY j / N := fun j => by rw [hS.w_eq j]; push_cast; ring
  have hseg' : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => ((nY j * q : ℕ) : ℝ))
        fun j => (1 - lam) * ((nE j * q : ℕ) : ℝ) + lam * (nE' j : ℝ)) ((N * q : ℕ) : ℝ) := by
    intro lam hl0 hl1
    have hx := (hseg (lam * t₁) (by positivity) (by nlinarith)).2 i
    have hc : (0 : ℝ) < ((N * q : ℕ) : ℝ) := by positivity
    have hx2 : x i ∈ valuativeLevel (Fin.append Y e) (((N * q : ℕ) : ℝ) •
        Fin.append (fun j => (w j : ℝ)) (fun j => (nE j : ℝ) / N + lam * t₁ * δ j))
        ((N * q : ℕ) : ℝ) := by
      rw [valuativeLevel_smul_weights _ _ _ hc, div_self hc.ne']
      exact hx
    refine logCompareSeg_level_mono _ (fun k => ?_) _ hx2
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.append_left]
      rw [hw' j]
      push_cast
      refine le_of_eq ?_
      field_simp
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.append_right]
      rw [hnE'r j]
      have h1 : ((K : ℝ) * δ j) ≤ (cδ j : ℝ) := Int.le_ceil _
      have h4 : ((N * q : ℕ) : ℝ) * ((nE j : ℝ) / N + lam * t₁ * δ j) =
          ((nE j * q : ℕ) : ℝ) + lam * (N * K * δ j) := by
        push_cast
        calc (N * q : ℝ) * ((nE j : ℝ) / N + lam * t₁ * δ j) =
              (nE j * q : ℝ) * (N / N) + lam * ((N * q * t₁) * δ j) := by ring
          _ = _ := by rw [div_self hNr.ne', mul_one, hqt]
      rw [h4]
      have : lam * (N * K * δ j) ≤ lam * (N * (cδ j : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hl0
        nlinarith
      nlinarith
  have hlev := logCompareSeg_level_vertex x Y e (N * q) (fun j => nY j * q)
    (fun j => nE j * q) nE' i hseg'
  rw [← logCompareSeg_append_cast] at hlev
  have := logCompareSeg_vertex_isReduced x Y e (N * q) (fun j => nY j * q) nE'
  have := logCompareSeg_vertex_isNoetherian x Y e (N * q) (fun j => nY j * q) nE'
  obtain ⟨mm, c, hm1, hc, heq⟩ := (valuativeLevel_iff_equation _
    (Fin.append (fun j => nY j * q) (fun j => nE j * q)) (N * q) _).1 hlev
  have hgood := fun l => logCompareSeg_good x Y e N nY nE hN hnY hpos q hq nE' l (hc l)
  choose Bl Ql hBl hMl hVl using hgood

  have hX'' : ((logVertexX x Y e (N * q) (fun j => nY j * q) nE' i :
      logVertexAlgebra x Y e (N * q) (fun j => nY j * q) nE') : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ => -((N * q : ℕ) : ℤ)) (x i) := by
    show AddMonoidAlgebra.single _ _ = _
    rfl
  have hterm : ∀ l ∈ Finset.Icc 1 mm, ((c l * logVertexX x Y e (N * q) (fun j => nY j * q) nE' i ^
      (mm - l) : logVertexAlgebra x Y e (N * q) (fun j => nY j * q) nE') : Laurent D 1).coeff
        (fun _ => -((mm * (N * q) : ℕ) : ℤ)) =
      ((c l : logVertexAlgebra x Y e (N * q) (fun j => nY j * q) nE') : Laurent D 1).coeff
        (fun _ => -((l * (N * q) : ℕ) : ℤ)) * x i ^ (mm - l) := by
    intro l hl
    have hl' := Finset.mem_Icc.1 hl
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hX'', AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.coeff_mul_single_apply]
    have hd : ((fun _ => -((mm * (N * q) : ℕ) : ℤ)) +
        -((mm - l) • fun _ : Fin 1 => -((N * q : ℕ) : ℤ))) = fun _ => -((l * (N * q) : ℕ) : ℤ) := by
      funext t
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast [Nat.cast_sub hl'.2]
      ring
    rw [hd]
  have hmain : ((logVertexX x Y e (N * q) (fun j => nY j * q) nE' i ^ mm :
      logVertexAlgebra x Y e (N * q) (fun j => nY j * q) nE') : Laurent D 1).coeff
        (fun _ => -((mm * (N * q) : ℕ) : ℤ)) = x i ^ mm := by
    rw [SubmonoidClass.coe_pow, hX'', AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single]
    have : (mm • fun _ : Fin 1 => -((N * q : ℕ) : ℤ)) = fun _ => -((mm * (N * q) : ℕ) : ℤ) := by
      funext t
      simp only [Pi.smul_apply, nsmul_eq_mul]
      push_cast
      ring
    rw [this, Finsupp.single_eq_same]
  have hDeq : x i ^ mm + ∑ l ∈ Finset.Icc 1 mm,
      ((c l : logVertexAlgebra x Y e (N * q) (fun j => nY j * q) nE') : Laurent D 1).coeff
        (fun _ => -((l * (N * q) : ℕ) : ℤ)) * x i ^ (mm - l) = 0 := by
    have h := congrArg (fun z : logVertexAlgebra x Y e (N * q) (fun j => nY j * q) nE' =>
      (z : Laurent D 1).coeff (fun _ => -((mm * (N * q) : ℕ) : ℤ))) heq
    simp only [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [hmain, Finset.sum_congr rfl hterm] at h
    exact h

  have hXc : ((logVertexX x Y e N nY nE i : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) := rfl
  have hzero : logVertexX x Y e N nY nE i ^ mm +
      ∑ l ∈ Finset.Icc 1 mm, Bl l * logVertexX x Y e N nY nE i ^ (mm - l) = 0 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul, ZeroMemClass.coe_zero]
    rw [hXc, AddMonoidAlgebra.single_pow]
    have hterm2 : ∀ l ∈ Finset.Icc 1 mm, (Bl l : Laurent D 1) *
        AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) ^ (mm - l) =
        AddMonoidAlgebra.single (fun _ => -((mm * N : ℕ) : ℤ))
          (((c l : logVertexAlgebra x Y e (N * q) (fun j => nY j * q) nE') : Laurent D 1).coeff
            (fun _ => -((l * (N * q) : ℕ) : ℤ)) * x i ^ (mm - l)) := by
      intro l hl
      have hl' := Finset.mem_Icc.1 hl
      rw [hBl l, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      congr 1
      funext t
      simp only [Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast [Nat.cast_sub hl'.2]
      ring
    have hdeg : (mm • fun _ : Fin 1 => -(N : ℤ)) = fun _ => -((mm * N : ℕ) : ℤ) := by
      funext t
      simp only [Pi.smul_apply, nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm2, ← logCompareSeg_single_sum, hdeg,
      ← AddMonoidAlgebra.single_add, hDeq, AddMonoidAlgebra.single_zero]
  have hmk := congrArg (Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE})) hzero
  rw [map_add, map_pow, map_sum, map_zero] at hmk
  simp only [map_mul, map_pow, hMl] at hmk

  set P : Polynomial (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :=
    Polynomial.X ^ mm + ∑ l ∈ Finset.Icc 1 mm, Polynomial.C (Ql l) * Polynomial.X ^ (mm - l)
    with hPdef
  have hPm : P.Monic := by
    apply Polynomial.monic_X_pow_add
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k' hk'
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero (fun l hl => ?_)
    have hl' := Finset.mem_Icc.1 hl
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  have hPz : P.eval₂ (logConeMap x Y e N nY nE) (logConeX x Y e N nY nE i) = 0 := by
    simp only [hPdef, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    exact hmk
  set wt : LogConeVar a nE → ℝ :=
    Sum.elim (fun _ => (0 : ℝ)) (fun j : {j // 0 < nE j} => (nE' j.1 : ℝ) - nE j.1 * q) with hwt
  have hP0 : ∀ k', 0 ≤ logCompareSeg_monoValuation wt (P.coeff k') := by
    intro k'
    rw [hPdef, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    refine AddValuation.map_le_add _ ?_ (AddValuation.map_le_sum _ (fun l _ => ?_))
    · rw [Polynomial.coeff_X_pow]
      split_ifs
      · rw [AddValuation.map_one]
      · rw [AddValuation.map_zero]; exact le_top
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · exact hVl l
      · rw [AddValuation.map_zero]; exact le_top

  letI : Algebra (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (logGr x Y e N nY nE) := (logConeMap x Y e N nY nE).toAlgebra
  have hfin : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGr x Y e N nY nE) := logConeMap_finite hS.toIsLogConeData
  have hp : (F.f i).map (algebraMap _ (FractionRing _)) =
      genericCharpoly (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE) (logConeX x Y e N nY nE i) := by
    rw [hF.map_eq i, logConeCharpoly, dif_pos hfin]
  have hz : Polynomial.aeval (logConeX x Y e N nY nE i) P = 0 := by
    rw [Polynomial.aeval_def]
    exact hPz
  have hnew := logCompareSeg_newton (logCompareSeg_monoValuation wt)
    (logCompareSeg_monoVal_ne_top wt) (logConeX x Y e N nY nE i) P hPm hP0 hz (F.f i) hp k
  have h1 := logCompareSeg_monoVal_le wt hb
  rw [← logCompareSeg_monoValuation_apply] at h1
  have h2 : (0 : ℝ) ≤ Finsupp.weight wt b := by exact_mod_cast hnew.trans h1
  rw [hwt, logCompareSeg_weight_apply (fun j => (nE' j : ℝ) - nE j * q)] at h2
  have h3 : ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * ((nE' j.1 : ℝ) - nE j.1 * q) =
      N * ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * (⌈(K : ℝ) * δ j.1⌉ : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hnE'r j.1]
    push_cast
    ring
  rw [h3] at h2
  exact nonneg_of_mul_nonneg_right (by linarith) hNr

private theorem logCompareSeg_main (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)] (δ : Fin s → ℝ) {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → (fun j => (nE j : ℝ) / N + t * δ j) ∈ logOmega (e := e) x Y w)
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) (i : Fin m) (l : ℕ) (hl : 1 ≤ l) (hlμ : l ≤ F.deg)
    (b : LogConeVar a nE →₀ ℕ) (hb : b ∈ ((F.f i).coeff (F.deg - l)).support) :
    (l : ℝ) ≤ ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) +
      ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * ((nE j.1 : ℝ) / N + t₀ * δ j.1) := by
  classical
  obtain ⟨F₀, hF₀, -, hhom, -⟩ := logCone_exists_system hS.toIsLogConeData
  have hdeg : F.deg = F₀.deg := hF.deg_eq.trans hF₀.deg_eq.symm
  have hfi : F.f i = F₀.f i := Polynomial.map_injective _ (IsFractionRing.injective _ _)
    ((hF.map_eq i).trans (hF₀.map_eq i).symm)
  have hh := hhom i l b (by rw [← hdeg]; exact hlμ) (by rw [← hfi, ← hdeg]; exact hb)
  have hN : 0 < N := hS.N_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hw' : ∀ j, (w j : ℝ) = nY j / N := fun j => by rw [hS.w_eq j]; push_cast; ring
  have hδ : 0 ≤ ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * δ j.1 := by
    by_contra hneg
    push Not at hneg
    set Sb := ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) with hSb
    set c := -∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * δ j.1 with hc
    have hc0 : 0 < c := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (Sb / c)
    have hSb0 : 0 ≤ Sb := Finset.sum_nonneg (fun _ _ => by positivity)
    have hK0 : 0 < K := by
      have : (0 : ℝ) < K := lt_of_le_of_lt (div_nonneg hSb0 hc0.le) hK
      exact_mod_cast this
    have key := logCompareSeg_fixed g hS hpos δ ht₀ hseg F hF i K hK0 (F.deg - l) b hb
    have hle : ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * (⌈(K : ℝ) * δ j.1⌉ : ℝ) ≤
        K * ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * δ j.1 + Sb := by
      rw [hSb, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have h1 : (⌈(K : ℝ) * δ j.1⌉ : ℝ) ≤ K * δ j.1 + 1 := (Int.ceil_lt_add_one _).le
      have h2 : (0 : ℝ) ≤ b (Sum.inr j) := by positivity
      nlinarith
    have hKc : Sb < K * c := by
      rw [div_lt_iff₀ hc0] at hK
      linarith
    linarith
  have hhr : (∑ j, (b (Sum.inl j) : ℝ) * nY j) +
      ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * nE j.1 = l * N := by
    exact_mod_cast hh
  have e1 : ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) = (∑ j, (b (Sum.inl j) : ℝ) * nY j) / N := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => by rw [hw' j]; ring)
  have e2 : ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * ((nE j.1 : ℝ) / N + t₀ * δ j.1) =
      (∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * nE j.1) / N +
        t₀ * ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * δ j.1 := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [e1, e2]
  have e3 : (∑ j, (b (Sum.inl j) : ℝ) * nY j) / N +
      (∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * nE j.1) / N = l := by
    rw [← add_div, hhr]
    field_simp
  nlinarith

theorem logCompare_segment (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)] (δ : Fin s → ℝ) {t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → (fun j => (nE j : ℝ) / N + t * δ j) ∈ logOmega (e := e) x Y w)
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) (i : Fin m) (l : ℕ) (hl : 1 ≤ l) (hlμ : l ≤ F.deg)
    (b : LogConeVar a nE →₀ ℕ) (hb : b ∈ ((F.f i).coeff (F.deg - l)).support) :
    (l : ℝ) ≤ ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) +
      ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * ((nE j.1 : ℝ) / N + t₀ * δ j.1) := by
  exact logCompareSeg_main g hS hpos δ ht₀ hseg F hF i l hl hlμ b hb

end Compare

end LargeCharacteristic.Mixed

end
