import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries

variable {k : Type*} [Field k]

section GeneralPosition

private lemma powerSeriesRing_hasSubst_monomial {σ : Type*} [Finite σ] (w : σ → ℕ) (hw : ∀ s, 1 ≤ w s)
    (r : σ → k) :
    HasSubst (fun s => (monomial (Finsupp.single () (w s)) (r s) : MvPowerSeries Unit k)) := by
  apply hasSubst_of_constantCoeff_zero
  intro s
  have h1 : (0 : Unit →₀ ℕ) ≠ Finsupp.single () (w s) := by
    intro h
    have h2 := congrArg (fun f : Unit →₀ ℕ => f ()) h
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at h2
    have := hw s
    omega
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg h1]

private lemma powerSeriesRing_prod_monomial_pow {σ : Type*} (w : σ → ℕ) (r : σ → k) (d : σ →₀ ℕ) :
    (d.prod fun s e => (monomial (Finsupp.single () (w s)) (r s) : MvPowerSeries Unit k) ^ e) =
      monomial (Finsupp.single () (Finsupp.weight w d)) (d.prod fun s e => r s ^ e) := by
  simp only [Finsupp.prod, monomial_pow, prod_monomial]
  have e : (∑ s ∈ d.support, d s • Finsupp.single () (w s)) =
      Finsupp.single () (Finsupp.weight w d) := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_finsetSum]
    exact Finset.sum_congr rfl fun s _ => by rw [Finsupp.smul_single, smul_eq_mul]
  rw [e]

private lemma powerSeriesRing_coeff_subst_monomial {σ : Type*} [Finite σ] (w : σ → ℕ) (hw : ∀ s, 1 ≤ w s)
    (r : σ → k) (f : MvPowerSeries σ k) (m : ℕ) :
    coeff (Finsupp.single () m)
      (subst (fun s => (monomial (Finsupp.single () (w s)) (r s) : MvPowerSeries Unit k)) f) =
      ∑ᶠ d, coeff d f * (if Finsupp.weight w d = m then d.prod (fun s e => r s ^ e) else 0) := by
  rw [coeff_subst (powerSeriesRing_hasSubst_monomial w hw r)]
  refine finsum_congr fun d => ?_
  rw [powerSeriesRing_prod_monomial_pow, coeff_monomial, smul_eq_mul]
  congr 1
  by_cases h : Finsupp.weight w d = m
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg, if_neg h]
    intro h'
    exact h (Finsupp.single_injective () h').symm

private def powerSeriesRingRed (n : ℕ) : Fin (n + 1) → MvPowerSeries Unit k :=
  fun t => monomial (Finsupp.single () 1) (if t = Fin.last n then 1 else 0)

private lemma powerSeriesRing_hasSubst_red (n : ℕ) : HasSubst (powerSeriesRingRed (k := k) n) :=
  powerSeriesRing_hasSubst_monomial (fun _ => 1) (fun _ => le_rfl) _

private lemma powerSeriesRing_coeff_single_last {n : ℕ} (h : MvPowerSeries (Fin (n + 1)) k) (m : ℕ) :
    coeff (Finsupp.single (Fin.last n) m) h =
      coeff (Finsupp.single () m) (subst (powerSeriesRingRed (k := k) n) h) := by
  unfold powerSeriesRingRed
  rw [powerSeriesRing_coeff_subst_monomial (fun _ => 1) (fun _ => le_rfl)]
  rw [finsum_eq_single _ (Finsupp.single (Fin.last n) m)]
  · rw [Finsupp.weight_single, if_pos (by simp), Finsupp.prod_single_index (by simp)]
    simp
  · intro d hd
    split_ifs with h1
    · have hex : ∃ s, s ≠ Fin.last n ∧ d s ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hd
        have hd' : d = Finsupp.single (Fin.last n) (d (Fin.last n)) := by
          ext t
          by_cases ht : t = Fin.last n
          · subst ht; simp
          · rw [Finsupp.single_eq_of_ne ht, hcon t ht]
        rw [hd', Finsupp.weight_single, smul_eq_mul, mul_one] at h1
        rw [hd', h1]
      obtain ⟨s, hs, hds⟩ := hex
      rw [Finsupp.prod, Finset.prod_eq_zero (i := s) (Finsupp.mem_support_iff.mpr hds)]
      · simp
      · rw [if_neg hs, zero_pow hds]
    · simp

private lemma powerSeriesRing_subst_red_X {n : ℕ} (s : Fin (n + 1)) :
    subst (powerSeriesRingRed (k := k) n) (X s : MvPowerSeries (Fin (n + 1)) k) =
      if s = Fin.last n then monomial (Finsupp.single () 1) 1 else 0 := by
  rw [subst_X (powerSeriesRing_hasSubst_red n)]
  unfold powerSeriesRingRed
  split_ifs <;> simp

private lemma powerSeriesRing_subst_neg {σ τ : Type*} {a : σ → MvPowerSeries τ k} (ha : HasSubst a)
    (f : MvPowerSeries σ k) : subst a (-f) = -subst a f := by
  rw [← coe_substAlgHom ha, map_neg]

private lemma powerSeriesRing_hasSubst_shear {n : ℕ} (u : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k)
    (hu : ∀ i, constantCoeff (u i) = 0) :
    HasSubst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
      else X i + u i) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  split_ifs <;> simp [hu i]

private lemma powerSeriesRing_subst_shear_inv {n : ℕ} (u v : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k)
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0)
    (hfix : ∀ i, i ≠ Fin.last n → subst (fun i => if i = Fin.last n then
      (X i : MvPowerSeries (Fin (n + 1)) k) else X i + v i) (u i) = - v i)
    (f : MvPowerSeries (Fin (n + 1)) k) :
    subst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k) else X i + v i)
      (subst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
        else X i + u i) f) = f := by
  have hU := powerSeriesRing_hasSubst_shear u hu
  have hV := powerSeriesRing_hasSubst_shear v hv
  rw [subst_comp_subst_apply hU hV]
  have hfun : (fun s => subst (fun i => if i = Fin.last n then
      (X i : MvPowerSeries (Fin (n + 1)) k) else X i + v i)
      ((fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
        else X i + u i) s)) = X := by
    funext s
    by_cases hs : s = Fin.last n
    · subst hs
      simp only [if_true]
      rw [subst_X hV, if_pos rfl]
    · simp only [if_neg hs]
      rw [subst_add hV, subst_X hV, hfix s hs, if_neg hs]
      ring
  rw [hfun, subst_self]
  rfl

private lemma powerSeriesRing_subst_shear_bijective {n : ℕ}
    (u : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k)
    (hu : ∀ i, constantCoeff (u i) = 0)
    (hfix : ∀ i, i ≠ Fin.last n → ∀ v : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k,
      (∀ i, constantCoeff (v i) = 0) →
      subst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
        else X i + v i) (u i) = u i) :
    Function.Bijective (subst (R := k) (fun i => if i = Fin.last n then
      (X i : MvPowerSeries (Fin (n + 1)) k) else X i + u i)) := by
  have hu' : ∀ i, constantCoeff (-u i) = 0 := fun i => by rw [map_neg, hu i, neg_zero]
  rw [Function.bijective_iff_has_inverse]
  refine ⟨subst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
    else X i + -u i), fun f => ?_, fun f => ?_⟩
  · refine powerSeriesRing_subst_shear_inv u (fun i => -u i) hu hu' (fun i hi => ?_) f
    rw [hfix i hi (fun i => -u i) hu', neg_neg]
  · refine powerSeriesRing_subst_shear_inv (fun i => -u i) u hu' hu (fun i hi => ?_) f
    rw [powerSeriesRing_subst_neg (powerSeriesRing_hasSubst_shear u hu), hfix i hi u hu]

private theorem powerSeriesRing_hasSubst_pow {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 1 ≤ a i) :
    HasSubst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
      else X i + X (Fin.last n) ^ a i) :=
  powerSeriesRing_hasSubst_shear (fun i => X (Fin.last n) ^ a i) fun i => by
    rw [map_pow, constantCoeff_X, zero_pow (by have := ha i; omega)]

private theorem powerSeriesRing_subst_pow_bijective {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : ∀ i, 1 ≤ a i) :
    Function.Bijective (subst (R := k) (fun i => if i = Fin.last n then
      (X i : MvPowerSeries (Fin (n + 1)) k) else X i + X (Fin.last n) ^ a i)) := by
  refine powerSeriesRing_subst_shear_bijective (fun i => X (Fin.last n) ^ a i) (fun i => ?_) ?_
  · rw [map_pow, constantCoeff_X, zero_pow (by have := ha i; omega)]
  · intro i _ v hv
    rw [subst_pow (powerSeriesRing_hasSubst_shear v hv), subst_X (powerSeriesRing_hasSubst_shear v hv), if_pos rfl]

private theorem powerSeriesRing_hasSubst_linear {n : ℕ} (c : Fin (n + 1) → k) :
    HasSubst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
      else X i + C (c i) * X (Fin.last n)) :=
  powerSeriesRing_hasSubst_shear (fun i => C (c i) * X (Fin.last n)) fun i => by simp

private theorem powerSeriesRing_subst_linear_bijective {n : ℕ} (c : Fin (n + 1) → k) :
    Function.Bijective (subst (R := k) (fun i => if i = Fin.last n then
      (X i : MvPowerSeries (Fin (n + 1)) k) else X i + C (c i) * X (Fin.last n))) := by
  refine powerSeriesRing_subst_shear_bijective (fun i => C (c i) * X (Fin.last n)) (fun i => by simp) ?_
  intro i _ v hv
  rw [subst_mul (powerSeriesRing_hasSubst_shear v hv), subst_X (powerSeriesRing_hasSubst_shear v hv), if_pos rfl,
    subst_C]

private lemma powerSeriesRing_tail_lt (M : ℕ) (f : ℕ → ℕ) (hf : ∀ t, f t < M) (n : ℕ) :
    ∀ e, e ≤ n → ∑ t ∈ Finset.Ioc (n - e) n, f t * M ^ (n - t) < M ^ e := by
  intro e
  induction e with
  | zero => intro _; simp
  | succ e ih =>
    intro he
    have hI : Finset.Ioc (n - (e + 1)) n =
        Finset.cons (n - e) (Finset.Ioc (n - e) n) (by simp) := by
      ext t
      simp only [Finset.mem_Ioc, Finset.mem_cons]
      omega
    rw [hI, Finset.sum_cons, show n - (n - e) = e by omega, pow_succ]
    have h1 := ih (by omega)
    have h2 : f (n - e) + 1 ≤ M := hf (n - e)
    calc f (n - e) * M ^ e + ∑ t ∈ Finset.Ioc (n - e) n, f t * M ^ (n - t)
        < f (n - e) * M ^ e + M ^ e := Nat.add_lt_add_left h1 _
      _ = (f (n - e) + 1) * M ^ e := by ring
      _ ≤ M * M ^ e := Nat.mul_le_mul_right _ h2
      _ = M ^ e * M := by ring

private lemma powerSeriesRing_tail_fin {n : ℕ} (M : ℕ) (f0 : Fin (n + 1) →₀ ℕ) (hM : ∀ i, f0 i < M)
    (j : Fin (n + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i => j < i), f0 i * M ^ (n - (i : ℕ)) <
      M ^ (n - (j : ℕ)) := by
  set f : ℕ → ℕ := fun t => if h : t < n + 1 then f0 ⟨t, h⟩ else 0 with hf_def
  have hf : ∀ t, f t < M := by
    intro t
    simp only [hf_def]
    split_ifs with h
    · exact hM _
    · exact lt_of_le_of_lt (Nat.zero_le _) (hM j)
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => j < i), f0 i * M ^ (n - (i : ℕ)) =
      ∑ t ∈ Finset.Ioc (j : ℕ) n, f t * M ^ (n - t) := by
    rw [Finset.sum_filter]
    have h1 : ∀ i : Fin (n + 1), (if j < i then f0 i * M ^ (n - (i : ℕ)) else 0) =
        (fun t : ℕ => if (j : ℕ) < t then f t * M ^ (n - t) else 0) (i : ℕ) := by
      intro i
      show _ = if (j : ℕ) < (i : ℕ) then f i * M ^ (n - (i : ℕ)) else 0
      have hfi : f i = f0 i := by
        simp only [hf_def]
        rw [dif_pos i.isLt]
      rw [hfi]
      by_cases hji : j < i
      · rw [if_pos hji, if_pos (Fin.lt_def.mp hji)]
      · rw [if_neg hji, if_neg (fun h => hji (Fin.lt_def.mpr h))]
    rw [Finset.sum_congr rfl (fun i _ => h1 i),
      Fin.sum_univ_eq_sum_range (fun t => if (j : ℕ) < t then f t * M ^ (n - t) else 0) (n + 1),
      ← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [hsum]
  have := powerSeriesRing_tail_lt M f hf n (n - (j : ℕ)) (Nat.sub_le _ _)
  rwa [show n - (n - (j : ℕ)) = j by have := j.isLt; omega] at this

private lemma powerSeriesRing_sum_split {n : ℕ} (F : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    ∑ i, F i = ∑ i ∈ Finset.univ.filter (fun i => i < j), F i + F j +
      ∑ i ∈ Finset.univ.filter (fun i => j < i), F i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i < j), add_assoc]
  congr 1
  have h : Finset.univ.filter (fun i => ¬ i < j) =
      insert j (Finset.univ.filter (fun i => j < i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    constructor
    · intro hi
      rcases eq_or_lt_of_le hi with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
  rw [h, Finset.sum_insert (by simp)]

private lemma powerSeriesRing_weight_lt {n : ℕ} (M : ℕ) (f0 b : Fin (n + 1) →₀ ℕ) (hM : ∀ i, f0 i < M)
    (h : toLex f0 < toLex b) :
    Finsupp.weight (fun i : Fin (n + 1) => M ^ (n - (i : ℕ))) f0 <
      Finsupp.weight (fun i : Fin (n + 1) => M ^ (n - (i : ℕ))) b := by
  obtain ⟨j, hj1, hj2⟩ := Finsupp.Lex.lt_iff.mp h
  have hj1' : ∀ i, i < j → f0 i = b i := hj1
  have hj2' : f0 j < b j := hj2
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]
  simp only [smul_eq_mul]
  rw [powerSeriesRing_sum_split (fun i => f0 i * M ^ (n - (i : ℕ))) j,
    powerSeriesRing_sum_split (fun i => b i * M ^ (n - (i : ℕ))) j]
  have e1 : ∑ i ∈ Finset.univ.filter (fun i => i < j), f0 i * M ^ (n - (i : ℕ)) =
      ∑ i ∈ Finset.univ.filter (fun i => i < j), b i * M ^ (n - (i : ℕ)) :=
    Finset.sum_congr rfl fun i hi => by rw [hj1' i (Finset.mem_filter.mp hi).2]
  have e2 := powerSeriesRing_tail_fin M f0 hM j
  have e3 : f0 j * M ^ (n - (j : ℕ)) + M ^ (n - (j : ℕ)) ≤ b j * M ^ (n - (j : ℕ)) := by
    have := Nat.mul_le_mul_right (M ^ (n - (j : ℕ))) (Nat.succ_le_of_lt hj2')
    rw [Nat.succ_eq_add_one, add_mul, one_mul] at this
    exact this
  rw [e1]
  have e4 := Nat.zero_le (∑ i ∈ Finset.univ.filter (fun i => j < i), b i * M ^ (n - (i : ℕ)))
  linarith

theorem powerSeries_exists_subst_pow_ne_zero {n : ℕ} (g : MvPowerSeries (Fin (n + 1)) k)
    (hg : g ≠ 0) :
    ∃ a : Fin (n + 1) → ℕ, (∀ i, 1 ≤ a i) ∧ ∃ m : ℕ,
      coeff (Finsupp.single (Fin.last n) m)
        (subst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
          else X i + X (Fin.last n) ^ a i) g) ≠ 0 := by
  obtain ⟨f0, hf0⟩ := exists_finsupp_eq_lexOrder_of_ne_zero hg
  have hcf0 : coeff f0 g ≠ 0 := coeff_ne_zero_of_lexOrder hf0.symm
  set M := (Finset.univ.sup fun i => f0 i) + 2 with hM_def
  have hfM : ∀ i, f0 i < M := fun i => by
    have : f0 i ≤ Finset.univ.sup (fun i => f0 i) :=
      Finset.le_sup (f := fun i => f0 i) (Finset.mem_univ i)
    omega
  set a : Fin (n + 1) → ℕ := fun i => M ^ (n - (i : ℕ)) with ha_def
  have ha1 : ∀ i, 1 ≤ a i := fun i => Nat.one_le_pow _ _ (by omega)
  have halast : a (Fin.last n) = 1 := by simp [ha_def]
  refine ⟨a, ha1, Finsupp.weight a f0, ?_⟩
  have hφ := powerSeriesRing_hasSubst_pow (k := k) a ha1
  have hψ := powerSeriesRing_hasSubst_red (k := k) n
  rw [powerSeriesRing_coeff_single_last, subst_comp_subst_apply hφ hψ]
  have hcomp : ∀ s, subst (powerSeriesRingRed (k := k) n)
      (if s = Fin.last n then (X s : MvPowerSeries (Fin (n + 1)) k)
        else X s + X (Fin.last n) ^ a s) = monomial (Finsupp.single () (a s)) 1 := by
    intro s
    by_cases hs : s = Fin.last n
    · subst hs
      rw [if_pos rfl, powerSeriesRing_subst_red_X, if_pos rfl, halast]
    · rw [if_neg hs, subst_add hψ, subst_pow hψ, powerSeriesRing_subst_red_X, powerSeriesRing_subst_red_X, if_neg hs,
        if_pos rfl, monomial_pow, zero_add, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [hcomp]
  rw [powerSeriesRing_coeff_subst_monomial a ha1 (fun _ => 1)]
  rw [finsum_eq_single _ f0]
  · rw [if_pos rfl, Finsupp.prod, Finset.prod_congr rfl (fun _ _ => one_pow _),
      Finset.prod_const_one, mul_one]
    exact hcf0
  · intro d hd
    by_cases hc : coeff d g = 0
    · rw [hc, zero_mul]
    · rw [if_neg, mul_zero]
      have hle : toLex f0 ≤ toLex d := by
        have := lexOrder_le_of_coeff_ne_zero hc
        rw [hf0] at this
        exact WithTop.coe_le_coe.mp this
      have hlt : toLex f0 < toLex d := lt_of_le_of_ne hle (fun h => hd (toLex.injective h).symm)
      exact (powerSeriesRing_weight_lt M f0 d hfM hlt).ne'

private theorem powerSeriesRing_exists_ringEquiv_coeff_ne_zero {n : ℕ} (g : MvPowerSeries (Fin (n + 1)) k)
    (hg : g ≠ 0) :
    ∃ θ : MvPowerSeries (Fin (n + 1)) k ≃+* MvPowerSeries (Fin (n + 1)) k, ∃ m : ℕ,
      coeff (Finsupp.single (Fin.last n) m) (θ g) ≠ 0 := by
  obtain ⟨a, ha, m, hm⟩ := powerSeries_exists_subst_pow_ne_zero g hg
  have hS := powerSeriesRing_hasSubst_pow (k := k) a ha
  have hbij := powerSeriesRing_subst_pow_bijective (k := k) a ha
  rw [← coe_substAlgHom (R := k) hS] at hbij
  refine ⟨RingEquiv.ofBijective (substAlgHom (R := k) hS) hbij, m, ?_⟩
  rw [RingEquiv.ofBijective_apply, substAlgHom_apply]
  exact hm

private def powerSeriesRingLowForm {n : ℕ} (g : MvPowerSeries (Fin (n + 1)) k) :
    MvPolynomial (Fin (n + 1)) k :=
  ∑ d ∈ (Finsupp.finite_of_degree_le (σ := Fin (n + 1)) g.order.toNat).toFinset.filter
      (fun d => d.degree = g.order.toNat),
    MvPolynomial.monomial (d.erase (Fin.last n)) (coeff d g)

private lemma powerSeriesRing_erase_inj {n : ℕ} {d d' : Fin (n + 1) →₀ ℕ} (h : d.degree = d'.degree)
    (he : d.erase (Fin.last n) = d'.erase (Fin.last n)) : d = d' := by
  have h1 := Finsupp.single_add_erase (Fin.last n) d
  have h2 := Finsupp.single_add_erase (Fin.last n) d'
  have hl : d (Fin.last n) = d' (Fin.last n) := by
    have e1 := congrArg Finsupp.degree h1
    have e2 := congrArg Finsupp.degree h2
    rw [map_add, Finsupp.degree_single] at e1 e2
    rw [he] at e1
    omega
  rw [← h1, ← h2, hl, he]

private lemma powerSeriesRing_lowForm_ne_zero {n : ℕ} {g : MvPowerSeries (Fin (n + 1)) k} (hg : g ≠ 0) :
    powerSeriesRingLowForm g ≠ 0 := by
  have hfin := ne_zero_iff_order_finite.mp hg
  obtain ⟨d0, hd0, hdeg⟩ := exists_coeff_ne_zero_and_order hfin
  have hdeg' : d0.degree = g.order.toNat := by
    rw [← hfin] at hdeg
    exact_mod_cast hdeg
  intro h0
  have := congrArg (MvPolynomial.coeff (d0.erase (Fin.last n))) h0
  rw [MvPolynomial.coeff_zero_apply, powerSeriesRingLowForm, MvPolynomial.coeff_sum] at this
  rw [Finset.sum_eq_single d0] at this
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at this
    exact hd0 this
  · intro d hd hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he
    have hdd : d.degree = g.order.toNat := (Finset.mem_filter.mp hd).2
    exact hne (powerSeriesRing_erase_inj (hdd.trans hdeg'.symm) he)
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨le_of_eq hdeg', hdeg'⟩

private lemma powerSeriesRing_eval_lowForm {n : ℕ} (g : MvPowerSeries (Fin (n + 1)) k)
    (c : Fin (n + 1) → k) :
    MvPolynomial.eval c (powerSeriesRingLowForm g) =
      ∑ d ∈ (Finsupp.finite_of_degree_le (σ := Fin (n + 1)) g.order.toNat).toFinset.filter
        (fun d => d.degree = g.order.toNat),
      coeff d g * d.prod (fun s e => (if s = Fin.last n then 1 else c s) ^ e) := by
  rw [powerSeriesRingLowForm, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases hs : s = Fin.last n
  · subst hs
    simp
  · rw [if_neg hs, Finsupp.erase_ne hs]

theorem powerSeries_exists_subst_linear_ne_zero [Infinite k] {n : ℕ}
    (G : Finset (MvPowerSeries (Fin (n + 1)) k)) (hG : ∀ g ∈ G, g ≠ 0) :
    ∃ c : Fin (n + 1) → k, ∀ g ∈ G, ∃ d : ℕ, (d : ℕ∞) = g.order ∧
      (∀ m < d, coeff (Finsupp.single (Fin.last n) m)
        (subst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
          else X i + C (c i) * X (Fin.last n)) g) = 0) ∧
      coeff (Finsupp.single (Fin.last n) d)
        (subst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
          else X i + C (c i) * X (Fin.last n)) g) ≠ 0 := by
  have hQ : (∏ g ∈ G, powerSeriesRingLowForm g) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g hg => powerSeriesRing_lowForm_ne_zero (hG g hg)
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1) → k, MvPolynomial.eval c (∏ g ∈ G, powerSeriesRingLowForm g) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  refine ⟨c, fun g hg => ⟨g.order.toNat, ne_zero_iff_order_finite.mp (hG g hg), ?_⟩⟩
  have hcg : MvPolynomial.eval c (powerSeriesRingLowForm g) ≠ 0 := by
    rw [map_prod] at hc
    exact Finset.prod_ne_zero_iff.mp hc g hg
  have hφ := powerSeriesRing_hasSubst_linear (k := k) c
  have hψ := powerSeriesRing_hasSubst_red (k := k) n
  have hcomp : ∀ s, subst (powerSeriesRingRed (k := k) n)
      (if s = Fin.last n then (X s : MvPowerSeries (Fin (n + 1)) k)
        else X s + C (c s) * X (Fin.last n)) =
        monomial (Finsupp.single () 1) (if s = Fin.last n then 1 else c s) := by
    intro s
    by_cases hs : s = Fin.last n
    · subst hs
      rw [if_pos rfl, powerSeriesRing_subst_red_X, if_pos rfl, if_pos rfl]
    · rw [if_neg hs, if_neg hs, subst_add hψ, subst_mul hψ, powerSeriesRing_subst_red_X, powerSeriesRing_subst_red_X,
        if_neg hs, if_pos rfl, subst_C, zero_add, ← monomial_zero_eq_C_apply,
        monomial_mul_monomial, zero_add, mul_one]
  have hw : ∀ d : Fin (n + 1) →₀ ℕ, Finsupp.weight (fun _ => 1) d = d.degree := fun d => by
    rw [Finsupp.degree_eq_weight_one]
  have key : ∀ m, coeff (Finsupp.single (Fin.last n) m)
      (subst (fun i => if i = Fin.last n then (X i : MvPowerSeries (Fin (n + 1)) k)
        else X i + C (c i) * X (Fin.last n)) g) =
      ∑ᶠ d, coeff d g * (if d.degree = m then
        d.prod (fun s e => (if s = Fin.last n then 1 else c s) ^ e) else 0) := by
    intro m
    rw [powerSeriesRing_coeff_single_last, subst_comp_subst_apply hφ hψ]
    simp only [hcomp]
    rw [powerSeriesRing_coeff_subst_monomial (fun _ => 1) (fun _ => le_rfl)]
    simp only [hw]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [key]
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    split_ifs with h
    · rw [coeff_of_lt_order, zero_mul]
      rw [h, ← ne_zero_iff_order_finite.mp (hG g hg)]
      exact_mod_cast hm
    · rw [mul_zero]
  · rw [key, finsum_eq_sum_of_support_subset (s := (Finsupp.finite_of_degree_le
      (σ := Fin (n + 1)) g.order.toNat).toFinset.filter (fun d => d.degree = g.order.toNat))]
    · rw [powerSeriesRing_eval_lowForm] at hcg
      have e : ∀ d ∈ (Finsupp.finite_of_degree_le (σ := Fin (n + 1))
          g.order.toNat).toFinset.filter (fun d => d.degree = g.order.toNat),
          coeff d g * (if d.degree = g.order.toNat then
            d.prod (fun s e => (if s = Fin.last n then 1 else c s) ^ e) else 0) =
          coeff d g * d.prod (fun s e => (if s = Fin.last n then 1 else c s) ^ e) :=
        fun d hd => by rw [if_pos (Finset.mem_filter.mp hd).2]
      rw [Finset.sum_congr rfl e]
      exact hcg
    · intro d hd
      rw [Function.mem_support] at hd
      have h1 : d.degree = g.order.toNat := by
        by_contra h
        exact hd (by rw [if_neg h, mul_zero])
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (le_of_eq h1), h1⟩)

end GeneralPosition

private theorem powerSeriesRing_eq_sum_X_mul {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (f : MvPowerSeries σ R) (hf : constantCoeff f = 0) :
    ∃ F : σ → MvPowerSeries σ R, f = ∑ i, X i * F i := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · refine ⟨0, ?_⟩
    ext e
    have he : e = 0 := Subsingleton.elim _ _
    subst he
    simp [coeff_zero_eq_constantCoeff_apply, hf]
  have hex : ∀ e : σ →₀ ℕ, e ≠ 0 → ∃ i, e i ≠ 0 := fun e he => by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    exact he (Finsupp.ext h)
  choose! ch hch using hex
  let F : σ → MvPowerSeries σ R := fun i d =>
    if ch (d + Finsupp.single i 1) = i then coeff (d + Finsupp.single i 1) f else 0
  have hF : ∀ i d, coeff d (F i) =
      if ch (d + Finsupp.single i 1) = i then coeff (d + Finsupp.single i 1) f else 0 :=
    fun i d => rfl
  refine ⟨F, ?_⟩
  ext e
  rw [map_sum]
  by_cases he : e = 0
  · subst he
    simp [coeff_zero_eq_constantCoeff_apply, hf]
  · have key : ∀ i, coeff e (X i * F i) = if ch e = i then coeff e f else 0 := by
      intro i
      rw [X_def, coeff_monomial_mul, one_mul]
      by_cases hi : Finsupp.single i 1 ≤ e
      · rw [if_pos hi, hF, tsub_add_cancel_of_le hi]
      · rw [if_neg hi]
        have : ch e ≠ i := by
          intro h
          apply hi
          rw [Finsupp.single_le_iff]
          have := hch e he
          rw [h] at this
          omega
        rw [if_neg this]
    simp_rw [key]
    rw [Finset.sum_ite_eq]
    simp

private theorem powerSeriesRing_mem_maximalIdeal_iff {σ : Type*} (f : MvPowerSeries σ k) :
    f ∈ maximalIdeal (MvPowerSeries σ k) ↔ constantCoeff f = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

private theorem powerSeriesRing_maximalIdeal_eq_span {σ : Type*} [Fintype σ] :
    maximalIdeal (MvPowerSeries σ k) = Ideal.span (Set.range X) := by
  apply le_antisymm
  · intro f hf
    rw [powerSeriesRing_mem_maximalIdeal_iff] at hf
    obtain ⟨F, rfl⟩ := powerSeriesRing_eq_sum_X_mul f hf
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, powerSeriesRing_mem_maximalIdeal_iff, constantCoeff_X]

private instance powerSeriesRing_isAdicComplete {σ : Type*} [Fintype σ] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ k)) (MvPowerSeries σ k) := by
  rw [powerSeriesRing_maximalIdeal_eq_span]
  infer_instance

private def powerSeriesRingLastEquiv (n : ℕ) :
    MvPowerSeries (Fin (n + 1)) k ≃ₐ[k] PowerSeries (MvPowerSeries (Fin n) k) :=
  (renameEquiv k (finSuccEquivLast (n := n))).trans (optionEquivLeft (Fin n) k)

private theorem powerSeriesRingLastEquiv_constantCoeff_coeff (n m : ℕ) (p : MvPowerSeries (Fin (n + 1)) k) :
    constantCoeff (PowerSeries.coeff m (powerSeriesRingLastEquiv n p)) =
      coeff (Finsupp.single (Fin.last n) m) p := by
  rw [← coeff_zero_eq_constantCoeff_apply, powerSeriesRingLastEquiv, AlgEquiv.trans_apply,
    coeff_coeff_optionEquivLeft, Finsupp.optionElim_zero]
  have h1 : (Finsupp.single none m : Option (Fin n) →₀ ℕ) =
      Finsupp.embDomain (finSuccEquivLast (n := n)).toEmbedding
        (Finsupp.single (Fin.last n) m) := by
    rw [Finsupp.embDomain_single, Equiv.coe_toEmbedding, finSuccEquivLast_last]
  rw [h1]
  exact coeff_embDomain_rename _ p _

private theorem powerSeriesRing_exists_weierstrass {n : ℕ} (g : MvPowerSeries (Fin (n + 1)) k) (m : ℕ)
    (hm : coeff (Finsupp.single (Fin.last n) m) g ≠ 0) :
    ∃ W h, (powerSeriesRingLastEquiv n g).IsWeierstrassFactorization W h := by
  apply PowerSeries.exists_isWeierstrassFactorization
  intro h0
  apply hm
  have := congrArg (PowerSeries.coeff m) h0
  rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, powerSeriesRing_mem_maximalIdeal_iff,
    powerSeriesRingLastEquiv_constantCoeff_coeff] at this
  exact this

private theorem powerSeriesRing_exists_prime_mem_of_distinguished {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [UniqueFactorizationMonoid A] [IsAdicComplete (maximalIdeal A) A]
    (W : Polynomial A) (hW : W.IsDistinguishedAt (maximalIdeal A))
    (Q : Ideal (PowerSeries A)) [hQ : Q.IsPrime] (hWQ : (W : PowerSeries A) ∈ Q) :
    ∃ x ∈ Q, Prime x := by
  classical
  have hW0 : W ≠ 0 := hW.monic.ne_zero
  obtain ⟨p, hpW, hpQ, hp⟩ : ∃ p : Polynomial A, p ∣ W ∧ (p : PowerSeries A) ∈ Q ∧ Prime p := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW0
    have hmem : Polynomial.coeToPowerSeries.ringHom
        ((UniqueFactorizationMonoid.factors W).prod) ∈ Q := by
      have h1 : Polynomial.coeToPowerSeries.ringHom
          ((UniqueFactorizationMonoid.factors W).prod * (u : Polynomial A)) ∈ Q := by
        rw [hu, Polynomial.coeToPowerSeries.ringHom_apply]; exact hWQ
      rw [map_mul] at h1
      rcases hQ.mem_or_mem h1 with h | h
      · exact h
      · exfalso
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h ((u.isUnit).map _))
    rw [map_multiset_prod] at hmem
    obtain ⟨x, hx, hxQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).mp hmem
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    exact ⟨p, UniqueFactorizationMonoid.dvd_of_mem_factors hp, hxQ,
      UniqueFactorizationMonoid.prime_of_factor p hp⟩
  obtain ⟨r, hr⟩ := hpW
  have hlc : p.leadingCoeff * r.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hr, hW.monic.leadingCoeff]
  have hu : IsUnit p.leadingCoeff := ⟨⟨_, _, hlc, by rw [mul_comm]; exact hlc⟩, rfl⟩
  set q : Polynomial A := Polynomial.C (hu.unit⁻¹ : Aˣ).1 * p with hq_def
  have hqmon : q.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by simp)
  have hCu : IsUnit (Polynomial.C (hu.unit⁻¹ : Aˣ).1) := (Units.isUnit _).map _
  have hqp : Associated p q := by
    rw [hq_def, mul_comm]; exact associated_mul_unit_right _ _ hCu
  have hqprime : Prime q := hqp.prime hp
  have hqW : q ∣ W := hqp.symm.dvd.trans ⟨r, hr⟩
  have hqQ : (q : PowerSeries A) ∈ Q := by
    rw [hq_def, Polynomial.coe_mul]; exact Ideal.mul_mem_left _ _ hpQ
  have hqd : q.IsDistinguishedAt (maximalIdeal A) := by
    have hdvd : q.map (Ideal.Quotient.mk (maximalIdeal A)) ∣
        Polynomial.X ^ W.natDegree := by
      rw [← hW.map_eq_X_pow]; exact Polynomial.map_dvd _ hqW
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X _).mp hdvd
    have hmapq : q.map (Ideal.Quotient.mk (maximalIdeal A)) = Polynomial.X ^ i :=
      Polynomial.eq_of_monic_of_associated (hqmon.map _) (Polynomial.monic_X_pow i) hi
    have hdeg : q.natDegree = i := by
      rw [← hqmon.natDegree_map (Ideal.Quotient.mk (maximalIdeal A)), hmapq,
        Polynomial.natDegree_X_pow]
    refine ⟨⟨fun {j} hj => ?_⟩, hqmon⟩
    have := congrArg (fun f => Polynomial.coeff f j) hmapq
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow] at this
    rw [if_neg (by omega), Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have hq0 : q ≠ 0 := hqprime.ne_zero
  have hspan : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq0).mpr hqprime
  have : IsDomain (Polynomial A ⧸ Ideal.span {q}) := Ideal.Quotient.isDomain _
  have hdom : IsDomain (PowerSeries A ⧸ Ideal.span {(q : PowerSeries A)}) :=
    MulEquiv.isDomain _ hqd.algEquivQuotient.symm.toMulEquiv
  have hq0' : (q : PowerSeries A) ≠ 0 := by
    rwa [Ne, Polynomial.coe_eq_zero_iff]
  refine ⟨q, hqQ, (Ideal.span_singleton_prime hq0').mp ?_⟩
  exact (Ideal.Quotient.isDomain_iff_prime _).mp hdom

private instance powerSeriesRing_isDomain {σ : Type*} : IsDomain (MvPowerSeries σ k) :=
  NoZeroDivisors.to_isDomain _

private theorem powerSeriesRing_exists_equiv_distinguished {n : ℕ} (g : MvPowerSeries (Fin (n + 1)) k)
    (hg : g ≠ 0) :
    ∃ e : MvPowerSeries (Fin (n + 1)) k ≃+* PowerSeries (MvPowerSeries (Fin n) k),
      ∃ W : Polynomial (MvPowerSeries (Fin n) k), ∃ h : PowerSeries (MvPowerSeries (Fin n) k),
      (e g).IsWeierstrassFactorization W h := by
  obtain ⟨θ, m, hm⟩ := powerSeriesRing_exists_ringEquiv_coeff_ne_zero g hg
  obtain ⟨W, h, hWh⟩ := powerSeriesRing_exists_weierstrass (θ g) m hm
  exact ⟨θ.trans (powerSeriesRingLastEquiv n).toRingEquiv, W, h, hWh⟩

private theorem powerSeriesRing_mem_map_of_factorization {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (P : Ideal R) {g : R} (hg : g ∈ P) {W h : S} (heq : e g = W * h) (hh : IsUnit h) :
    W ∈ P.map e := by
  have h1 : e g ∈ P.map e := Ideal.mem_map_of_mem _ hg
  obtain ⟨u, rfl⟩ := hh
  rw [heq] at h1
  have := Ideal.mul_mem_right (↑u⁻¹ : S) _ h1
  simpa [mul_assoc] using this

private theorem powerSeriesRing_ufd_fin (n : ℕ) : UniqueFactorizationMonoid (MvPowerSeries (Fin n) k) := by
  induction n with
  | zero =>
    exact (isEmptyEquiv (Fin 0) k).toMulEquiv.symm.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    rw [UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime]
    intro P hP hPp
    obtain ⟨g, hgP, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    obtain ⟨e, W, h, hWh⟩ := powerSeriesRing_exists_equiv_distinguished g hg0
    have hQ : (P.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have hWQ : (W : PowerSeries _) ∈ P.map e :=
      powerSeriesRing_mem_map_of_factorization e P hgP hWh.eq_mul hWh.isUnit
    obtain ⟨x, hx, hxp⟩ :=
      powerSeriesRing_exists_prime_mem_of_distinguished W hWh.isDistinguishedAt (P.map e) hWQ
    refine ⟨e.symm x, ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective e e.surjective).mp hx
      simpa using hy
    · exact (MulEquiv.prime_iff e.symm.toMulEquiv).mpr hxp

private theorem powerSeriesRing_ufd (σ : Type*) [Fintype σ] : UniqueFactorizationMonoid (MvPowerSeries σ k) :=
  (renameEquiv k (Fintype.equivFin σ)).toMulEquiv.symm.uniqueFactorizationMonoid (powerSeriesRing_ufd_fin _)

theorem mvPowerSeries_isIntegrallyClosed (σ : Type*) [Fintype σ] :
    IsIntegrallyClosed (MvPowerSeries σ k) := by
  have := powerSeriesRing_ufd (k := k) σ
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

private theorem powerSeriesRing_quotientMap_bijective {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (w : A) (hsurj : ∀ b : B, ∃ a : A, b - φ a ∈ Ideal.span {φ w})
    (hinj : ∀ a : A, φ a ∈ Ideal.span {φ w} → a ∈ Ideal.span {w}) :
    Function.Bijective (Ideal.quotientMap (Ideal.span {φ w}) φ
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton])) := by
  refine ⟨Ideal.quotientMap_injective' (fun a ha => hinj a ha), fun b => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨a, ha⟩ := hsurj b
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
  have : φ a - b = -(b - φ a) := by ring
  rw [this]
  exact Submodule.neg_mem _ ha

private theorem powerSeriesRing_dim_eq_and_regular {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] (φ : A →+* B) [IsLocalHom φ] (w : A)
    (hwA : w ∈ maximalIdeal A) (hw0 : w ∈ nonZeroDivisors A) (hφw0 : φ w ∈ nonZeroDivisors B)
    (hsurj : ∀ b : B, ∃ a : A, b - φ a ∈ Ideal.span {φ w})
    (hinj : ∀ a : A, φ a ∈ Ideal.span {φ w} → a ∈ Ideal.span {w}) :
    ringKrullDim A = ringKrullDim B ∧ (IsRegularLocalRing A → IsRegularLocalRing B) := by
  have hφwB : φ w ∈ maximalIdeal B := map_nonunit φ w hwA
  let e := RingEquiv.ofBijective _ (powerSeriesRing_quotientMap_bijective φ w hsurj hinj)
  have hdim : ringKrullDim A = ringKrullDim B := by
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hw0 hwA,
      ← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hφw0 hφwB,
      ringKrullDim_eq_of_ringEquiv e]
  refine ⟨hdim, fun hA => ?_⟩
  have hmax : maximalIdeal B = (maximalIdeal A).map φ := by
    refine le_antisymm (fun b hb => ?_) (Ideal.map_le_iff_le_comap.mpr fun a ha => map_nonunit φ a ha)
    obtain ⟨a, ha⟩ := hsurj b
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp ha
    have hb' : b = φ a + t * φ w := by rw [ht]; ring
    have ha' : a ∈ maximalIdeal A := by
      by_contra hna
      have hu : IsUnit a := by
        by_contra hnu
        exact hna ((mem_maximalIdeal a).mpr hnu)
      have h1 : φ a ∈ maximalIdeal B := by
        have : φ a = b - t * φ w := by rw [hb']; ring
        rw [this]
        exact Ideal.sub_mem _ hb (Ideal.mul_mem_left _ t hφwB)
      exact (mem_maximalIdeal _).mp h1 (hu.map φ)
    rw [hb']
    exact Ideal.add_mem _ (Ideal.mem_map_of_mem φ ha')
      (Ideal.mul_mem_left _ t (Ideal.mem_map_of_mem φ hwA))
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le B ?_
  rw [hmax, ← hdim, ← hA.spanFinrank_maximalIdeal]
  exact_mod_cast Ideal.spanFinrank_map_le_of_fg φ (IsNoetherian.noetherian _)

section Distinguished

variable {R' : Type*} [CommRing R'] [IsDomain R'] [IsLocalRing R'] [IsNoetherianRing R']
  [IsAdicComplete (maximalIdeal R') R']

private theorem powerSeriesRing_exists_poly (W : Polynomial R') (hW : W.Monic)
    (hWd : ∀ i < W.natDegree, W.coeff i ∈ maximalIdeal R') (f : PowerSeries R') :
    ∃ p : Polynomial R', ∃ t : PowerSeries R', f = (p : PowerSeries R') + t * (W : PowerSeries R') := by
  have H : W.IsDistinguishedAt (maximalIdeal R') := ⟨⟨fun {n} hn => hWd n hn⟩, hW⟩
  obtain ⟨q, hq⟩ := H.algEquivQuotient.surjective (Ideal.Quotient.mk _ f)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [Polynomial.IsDistinguishedAt.algEquivQuotient_apply] at hq
  rw [Ideal.quotient_map_mkₐ] at hq
  simp only [Ideal.Quotient.mkₐ_eq_mk, Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at hq
  rw [Ideal.Quotient.eq] at hq
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hq
  refine ⟨p, -t, ?_⟩
  linear_combination ht

private theorem powerSeriesRing_mem_span (W : Polynomial R') (hW : W.Monic)
    (hWd : ∀ i < W.natDegree, W.coeff i ∈ maximalIdeal R') (p : Polynomial R')
    (hp : (p : PowerSeries R') ∈ Ideal.span {(W : PowerSeries R')}) : p ∈ Ideal.span {W} := by
  have H : W.IsDistinguishedAt (maximalIdeal R') := ⟨⟨fun {n} hn => hWd n hn⟩, hW⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply H.algEquivQuotient.injective
  rw [map_zero]
  simp only [Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
  rw [Ideal.quotient_map_mkₐ]
  simp only [Ideal.Quotient.mkₐ_eq_mk, Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
  rw [Ideal.Quotient.eq_zero_iff_mem]
  simpa using hp

end Distinguished

section Localisation

variable {R' : Type*} [CommRing R'] [IsDomain R'] [IsLocalRing R'] [IsNoetherianRing R']
  [IsAdicComplete (maximalIdeal R') R']

private theorem powerSeriesRing_localization (W : Polynomial R') (hW : W.Monic)
    (hWd : ∀ i < W.natDegree, W.coeff i ∈ maximalIdeal R')
    (y : Ideal (PowerSeries R')) [y.IsPrime] (hy : (W : PowerSeries R') ∈ y) :
    ringKrullDim (Localization.AtPrime (y.comap Polynomial.coeToPowerSeries.ringHom)) =
        ringKrullDim (Localization.AtPrime y) ∧
      (IsRegularLocalRing (Localization.AtPrime (y.comap Polynomial.coeToPowerSeries.ringHom)) →
        IsRegularLocalRing (Localization.AtPrime y)) := by
  set c : Polynomial R' →+* PowerSeries R' := Polynomial.coeToPowerSeries.ringHom with hc
  have hcapp : ∀ p : Polynomial R', c p = (p : PowerSeries R') := fun p => rfl
  set y0 := y.comap c with hy0
  set A := Localization.AtPrime y0
  set B := Localization.AtPrime y
  have : IsDomain A := IsLocalization.isDomain_localization y0.primeCompl_le_nonZeroDivisors
  have : IsDomain B := IsLocalization.isDomain_localization y.primeCompl_le_nonZeroDivisors
  let φ : A →+* B := Localization.localRingHom y0 y c rfl
  have hinjA : Function.Injective (algebraMap (Polynomial R') A) :=
    IsLocalization.injective A y0.primeCompl_le_nonZeroDivisors
  have hinjB : Function.Injective (algebraMap (PowerSeries R') B) :=
    IsLocalization.injective B y.primeCompl_le_nonZeroDivisors
  have hWy0 : W ∈ y0 := by rw [Ideal.mem_comap, hcapp]; exact hy
  have hφ : ∀ p : Polynomial R', φ (algebraMap _ A p) = algebraMap _ B (p : PowerSeries R') :=
    fun p => Localization.localRingHom_to_map y0 y c rfl p

  have hcompl : ∀ (s : PowerSeries R') (q : Polynomial R') (u : PowerSeries R'), s ∉ y →
      s = (q : PowerSeries R') + u * (W : PowerSeries R') → q ∈ y0.primeCompl := by
    intro s q u hs hsq hq
    apply hs
    rw [hsq]
    exact y.add_mem hq (y.mul_mem_left _ hy)
  set w := algebraMap (Polynomial R') A W with hw
  refine powerSeriesRing_dim_eq_and_regular φ w ?_ ?_ ?_ ?_ ?_
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A y0 W).mpr hWy0
  · refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [hw, Ne, ← map_zero (algebraMap (Polynomial R') A), hinjA.eq_iff]
    exact hW.ne_zero
  · refine mem_nonZeroDivisors_of_ne_zero ?_
    rw [hw, hφ, Ne, ← map_zero (algebraMap (PowerSeries R') B), hinjB.eq_iff]
    exact fun h => hW.ne_zero (by simpa using h)
  · intro b
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl b
    dsimp only
    obtain ⟨p, t, hf⟩ := powerSeriesRing_exists_poly W hW hWd f
    obtain ⟨q, u, hs⟩ := powerSeriesRing_exists_poly W hW hWd (s : PowerSeries R')
    have hq : q ∈ y0.primeCompl := hcompl s q u s.2 hs
    have hq' : (q : PowerSeries R') ∈ y.primeCompl := hq
    refine ⟨IsLocalization.mk' A p ⟨q, hq⟩, ?_⟩
    have hφa : φ (IsLocalization.mk' A p ⟨q, hq⟩) = algebraMap _ B (p : PowerSeries R') *
        IsLocalization.mk' B (1 : PowerSeries R') (⟨q, hq'⟩ : y.primeCompl) := by
      rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_mul_mk'_one]
      rfl
    rw [hw, hφ, hφa, Ideal.mem_span_singleton', IsLocalization.mk'_eq_mul_mk'_one (S := B) f s]
    refine ⟨algebraMap _ B (t * (q : PowerSeries R') - (p : PowerSeries R') * u) *
      IsLocalization.mk' B (1 : PowerSeries R') s *
      IsLocalization.mk' B (1 : PowerSeries R') (⟨q, hq'⟩ : y.primeCompl), ?_⟩
    have e1 := IsLocalization.mk'_spec B (1 : PowerSeries R') s
    have e2 := IsLocalization.mk'_spec B (1 : PowerSeries R') (⟨q, hq'⟩ : y.primeCompl)
    have hf' := congrArg (algebraMap (PowerSeries R') B) hf
    have hs' := congrArg (algebraMap (PowerSeries R') B) hs
    simp only [map_add, map_mul, map_sub, map_one] at hf' hs' e1 e2 ⊢
    linear_combination (-(IsLocalization.mk' B (1 : PowerSeries R') s)) * hf' +
      (algebraMap _ B (W : PowerSeries R') * algebraMap _ B t *
          IsLocalization.mk' B (1 : PowerSeries R') s +
        algebraMap _ B (p : PowerSeries R') * IsLocalization.mk' B (1 : PowerSeries R') s) * e2 +
      algebraMap _ B (p : PowerSeries R') *
          IsLocalization.mk' B (1 : PowerSeries R') (⟨q, hq'⟩ : y.primeCompl) *
          IsLocalization.mk' B (1 : PowerSeries R') s * hs' -
      algebraMap _ B (p : PowerSeries R') *
          IsLocalization.mk' B (1 : PowerSeries R') (⟨q, hq'⟩ : y.primeCompl) * e1
  · intro a ha
    obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective y0.primeCompl a
    dsimp only at ha ⊢
    have hq' : ((q : Polynomial R') : PowerSeries R') ∈ y.primeCompl := q.2
    have hφa : φ (IsLocalization.mk' A p q) = algebraMap _ B (p : PowerSeries R') *
        IsLocalization.mk' B (1 : PowerSeries R') (⟨_, hq'⟩ : y.primeCompl) := by
      rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_mul_mk'_one]
      rfl
    rw [hw, hφ, hφa, Ideal.mem_span_singleton'] at ha
    obtain ⟨z, hz⟩ := ha
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl z
    dsimp only at hz
    rw [IsLocalization.mk'_eq_mul_mk'_one (S := B) f s] at hz
    have e1 := IsLocalization.mk'_spec B (1 : PowerSeries R') s
    have e2 := IsLocalization.mk'_spec B (1 : PowerSeries R') (⟨_, hq'⟩ : y.primeCompl)
    simp only [map_one] at e1 e2
    have key : (p : PowerSeries R') * s = (W : PowerSeries R') * f * ((q : Polynomial R') : PowerSeries R') := by
      apply hinjB
      simp only [map_mul]
      linear_combination (-(algebraMap _ B (s : PowerSeries R') *
          algebraMap _ B ((q : Polynomial R') : PowerSeries R'))) * hz -
        algebraMap _ B (p : PowerSeries R') * algebraMap _ B (s : PowerSeries R') * e2 +
        algebraMap _ B (W : PowerSeries R') * algebraMap _ B f *
          algebraMap _ B ((q : Polynomial R') : PowerSeries R') * e1
    obtain ⟨q'', u, hs⟩ := powerSeriesRing_exists_poly W hW hWd (s : PowerSeries R')
    have hq'' : q'' ∈ y0.primeCompl := hcompl s q'' u s.2 hs
    have hmem : ((p * q'' : Polynomial R') : PowerSeries R') ∈ Ideal.span {(W : PowerSeries R')} := by
      rw [Ideal.mem_span_singleton']
      refine ⟨f * ((q : Polynomial R') : PowerSeries R') - (p : PowerSeries R') * u, ?_⟩
      rw [Polynomial.coe_mul]
      linear_combination -key + (p : PowerSeries R') * hs
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (powerSeriesRing_mem_span W hW hWd _ hmem)
    rw [hw, Ideal.mem_span_singleton']
    refine ⟨algebraMap _ A r * IsLocalization.mk' A (1 : Polynomial R') q *
      IsLocalization.mk' A (1 : Polynomial R') (⟨q'', hq''⟩ : y0.primeCompl), ?_⟩
    rw [IsLocalization.mk'_eq_mul_mk'_one (S := A) p q]
    have e3 := IsLocalization.mk'_spec A (1 : Polynomial R') (⟨q'', hq''⟩ : y0.primeCompl)
    have hr' := congrArg (algebraMap _ A) hr
    simp only [map_mul, map_one] at e3 hr'
    linear_combination IsLocalization.mk' A (1 : Polynomial R') q *
        IsLocalization.mk' A (1 : Polynomial R') (⟨q'', hq''⟩ : y0.primeCompl) * hr' +
      algebraMap _ A p * IsLocalization.mk' A (1 : Polynomial R') q * e3

end Localisation

theorem powerSeries_height_eq_of_distinguished {R' : Type*} [CommRing R'] [IsDomain R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsAdicComplete (maximalIdeal R') R']
    (W : Polynomial R') (hW : W.Monic) (hWd : ∀ i < W.natDegree, W.coeff i ∈ maximalIdeal R')
    (y : Ideal (PowerSeries R')) [y.IsPrime] (hy : (W : PowerSeries R') ∈ y) :
    y.height = (y.comap Polynomial.coeToPowerSeries.ringHom).height := by
  have h := (powerSeriesRing_localization W hW hWd y hy).1
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (y.comap Polynomial.coeToPowerSeries.ringHom)
      (Localization.AtPrime (y.comap Polynomial.coeToPowerSeries.ringHom)),
    IsLocalization.AtPrime.ringKrullDim_eq_height y (Localization.AtPrime y)] at h
  exact_mod_cast h.symm

theorem powerSeries_isRegularLocalRing_of_distinguished {R' : Type*} [CommRing R'] [IsDomain R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsAdicComplete (maximalIdeal R') R']
    (W : Polynomial R') (hW : W.Monic) (hWd : ∀ i < W.natDegree, W.coeff i ∈ maximalIdeal R')
    (y : Ideal (PowerSeries R')) [y.IsPrime] (hy : (W : PowerSeries R') ∈ y)
    (hreg : IsRegularLocalRing
      (Localization.AtPrime (y.comap Polynomial.coeToPowerSeries.ringHom))) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  exact (powerSeriesRing_localization W hW hWd y hy).2 hreg

private theorem powerSeriesRing_isRegularLocalRing_of_equiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (y : Ideal S) [y.IsPrime] (z : Ideal R) [z.IsPrime] (hz : ∀ r, r ∈ z ↔ e r ∈ y)
    (h : IsRegularLocalRing (Localization.AtPrime z)) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  have H : z.primeCompl.map (e : R →* S) = y.primeCompl := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact fun hy => hr ((hz r).mpr hy)
    · intro hs
      refine ⟨e.symm s, fun hc => hs ?_, by simp⟩
      simpa using (hz _).mp hc
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (S := Localization.AtPrime z)
      (Q := Localization.AtPrime y) e H)

private theorem powerSeriesRing_isRegularLocalRing_bot {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] :
    IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal R)) := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot, Submodule.spanFinrank_bot]
  exact ringKrullDim_nonneg_of_nontrivial

private theorem powerSeriesRing_isRegularRing_fin (n : ℕ) : IsRegularRing (MvPowerSeries (Fin n) k) := by
  induction n with
  | zero =>
    exact IsRegularRing.of_ringEquiv (isEmptyEquiv (Fin 0) k).toRingEquiv.symm
  | succ n ih =>
    rw [isRegularRing_iff]
    intro y hy
    by_cases hy0 : y = ⊥
    · subst hy0
      exact powerSeriesRing_isRegularLocalRing_bot
    obtain ⟨g, hgy, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy0
    obtain ⟨e, W, h, hWh⟩ := powerSeriesRing_exists_equiv_distinguished g hg0
    have : (y.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have hWy : (W : PowerSeries _) ∈ y.map e :=
      powerSeriesRing_mem_map_of_factorization e y hgy hWh.eq_mul hWh.isUnit
    have hreg : IsRegularLocalRing (Localization.AtPrime (y.map e)) :=
      powerSeries_isRegularLocalRing_of_distinguished W hWh.isDistinguishedAt.monic
        (fun i hi => hWh.isDistinguishedAt.mem hi) (y.map e) hWy inferInstance
    refine powerSeriesRing_isRegularLocalRing_of_equiv e.symm y (y.map e) (fun r => ?_) hreg
    rw [Ideal.mem_map_iff_of_surjective e e.surjective]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hr
      exact ⟨e.symm r, hr, by simp⟩

theorem mvPowerSeries_isRegularRing (σ : Type*) [Fintype σ] :
    IsRegularRing (MvPowerSeries σ k) := by
  have := powerSeriesRing_isRegularRing_fin (k := k) (Fintype.card σ)
  exact IsRegularRing.of_ringEquiv (renameEquiv k (Fintype.equivFin σ)).toRingEquiv.symm

private theorem powerSeriesRing_ringKrullDim_eq_of_isIntegral {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B)) :
    ringKrullDim A = ringKrullDim B := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun l => ?_
    have hker : RingHom.ker (algebraMap A B) ≤ l.head.asIdeal := by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le
    obtain ⟨P, -, hP, hPl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B)
      l.head.asIdeal (⊥ : Ideal B) (by
        change Ideal.comap (algebraMap A B) ⊥ ≤ l.head.asIdeal
        rwa [← RingHom.ker_eq_comap_bot])
    have : P.LiesOver l.head.asIdeal := ⟨hPl.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B)) ?_
    intro P Q hPQ
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hPQ ⊢
    exact Ideal.IsIntegral.comap_lt_comap hPQ

private theorem powerSeriesRing_isIntegral_quotient_of_monic {A : Type*} [CommRing A] (W : Polynomial A)
    (hW : W.Monic) (P : Ideal (Polynomial A)) (hWP : W ∈ P) :
    Algebra.IsIntegral A (Polynomial A ⧸ P) := by
  have : Module.Finite A (AdjoinRoot W) := (AdjoinRoot.powerBasis' hW).finite
  have : Algebra.IsIntegral A (AdjoinRoot W) := Algebra.IsIntegral.of_finite A _
  have hle : Ideal.span {W} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hWP
  let f : AdjoinRoot W →ₐ[A] Polynomial A ⧸ P := Ideal.Quotient.factorₐ A hle
  exact Algebra.IsIntegral.of_surjective f (Ideal.Quotient.factor_surjective hle)

private theorem powerSeriesRing_height_polynomial {A : Type*} [CommRing A] [IsNoetherianRing A]
    (P : Ideal (Polynomial A)) [P.IsPrime] (W : Polynomial A) (hW : W.Monic) (hWP : W ∈ P) :
    P.height = (P.comap (algebraMap A (Polynomial A))).height + 1 := by
  set p := P.comap (algebraMap A (Polynomial A)) with hp
  have : P.LiesOver p := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
  congr 1
  set I := p.map (algebraMap A (Polynomial A)) with hI
  have hIP : I ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hpprime : p.IsPrime := by rw [hp]; infer_instance
  have hIprime : I.IsPrime := by
    rw [hI, Polynomial.algebraMap_eq]; exact Ideal.isPrime_map_C_of_isPrime
  have : IsDomain (Polynomial A ⧸ I) := Ideal.Quotient.isDomain I
  set T := Polynomial A ⧸ I
  set Pb := P.map (Ideal.Quotient.mk I) with hPb
  have hPbprime : Pb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  have hWI : W ∉ I := by
    intro h
    have := (Ideal.mem_map_C_iff.mp h) W.natDegree
    rw [hW.coeff_natDegree] at this
    exact hpprime.ne_top ((Ideal.eq_top_iff_one _).mpr this)

  have hmin : Pb ∈ (Ideal.span {Ideal.Quotient.mk I W}).minimalPrimes := by
    refine ⟨⟨hPbprime, (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hWP)⟩,
      fun Q ⟨hQ, hWQ⟩ hQP => ?_⟩
    set Qt := Q.comap (Ideal.Quotient.mk I)
    have hQt : Qt.IsPrime := Ideal.comap_isPrime _ _
    have hWQt : W ∈ Qt := Ideal.mem_comap.mpr ((Ideal.span_singleton_le_iff_mem _).mp hWQ)
    have hQtP : Qt ≤ P := by
      intro x hx
      have : Ideal.Quotient.mk I x ∈ Pb := hQP hx
      rw [hPb, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at this
      obtain ⟨x1, hx1, hxx⟩ := this
      have h1 : x1 - x ∈ P := hIP (Ideal.Quotient.eq.mp hxx)
      have h2 := P.sub_mem hx1 h1
      simpa using h2
    have hQtc : Qt.comap (algebraMap A (Polynomial A)) = p := by
      apply le_antisymm (Ideal.comap_mono hQtP)
      intro a ha
      show Ideal.Quotient.mk I (algebraMap A _ a) ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)]
      exact Q.zero_mem
    set J0 : Ideal (Polynomial A) := Ideal.span {W} with hJ0
    have : Module.Finite A (AdjoinRoot W) := (AdjoinRoot.powerBasis' hW).finite
    have hint : Algebra.IsIntegral A (Polynomial A ⧸ J0) := by
      have h := Algebra.IsIntegral.of_finite A (AdjoinRoot W)
      exact h
    have hcm : ∀ J : Ideal (Polynomial A), W ∈ J →
        (J.map (Ideal.Quotient.mk J0)).comap (Ideal.Quotient.mk J0) = J := by
      intro J hJ
      apply le_antisymm _ Ideal.le_comap_map
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      obtain ⟨j, hj, hjx⟩ := hx
      have h1 : j - x ∈ J := (Ideal.span_singleton_le_iff_mem _).mpr hJ (Ideal.Quotient.eq.mp hjx)
      have h2 := J.sub_mem hj h1
      simpa using h2
    have hQtP' : Qt = P := by
      by_contra hne
      have hlt : Qt < P := lt_of_le_of_ne hQtP hne
      have hQm : (Qt.map (Ideal.Quotient.mk J0)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem _).mpr hWQt)
      have hlt' : Qt.map (Ideal.Quotient.mk J0) < P.map (Ideal.Quotient.mk J0) := by
        refine lt_of_le_of_ne (Ideal.map_mono hQtP) fun heq => hne ?_
        rw [← hcm Qt hWQt, ← hcm P hWP, heq]
      have := Ideal.IsIntegral.under_lt_under (R := A) hlt'
      change Ideal.comap (algebraMap A (Polynomial A ⧸ J0)) (Qt.map (Ideal.Quotient.mk J0)) <
        Ideal.comap (algebraMap A (Polynomial A ⧸ J0)) (P.map (Ideal.Quotient.mk J0)) at this
      rw [IsScalarTower.algebraMap_eq A (Polynomial A) (Polynomial A ⧸ J0),
        Ideal.Quotient.algebraMap_eq, ← Ideal.comap_comap, ← Ideal.comap_comap, hcm Qt hWQt,
        hcm P hWP, hQtc] at this
      exact lt_irrefl _ this
    have hQeq : Q = Pb := by
      rw [hPb, ← hQtP', Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact hQeq.ge
  have h1 : Pb.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Pb hmin
  have h2 : Pb ≠ ⊥ := by
    intro h
    have : Ideal.Quotient.mk I W ∈ Pb := Ideal.mem_map_of_mem _ hWP
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hWI this
  have h3 : Pb.height ≠ 0 := fun h => h2 (Ideal.height_eq_zero_iff_eq_bot.mp h)
  exact le_antisymm h1 (Order.one_le_iff_ne_zero.mpr h3)

private theorem powerSeriesRing_height_add_dim_of_ne_bot {n : ℕ}
    (ih : ∀ (y : Ideal (MvPowerSeries (Fin n) k)) [y.IsPrime],
      (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) k ⧸ y) = n)
    (y : Ideal (MvPowerSeries (Fin (n + 1)) k)) [y.IsPrime] (hy0 : y ≠ ⊥) :
    (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin (n + 1)) k ⧸ y) =
      ((n + 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨g, hgy, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy0
  obtain ⟨e, W, h, hWh⟩ := powerSeriesRing_exists_equiv_distinguished g hg0
  have hyp : (y.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have hWy : (W : PowerSeries (MvPowerSeries (Fin n) k)) ∈ y.map e :=
    powerSeriesRing_mem_map_of_factorization e y hgy hWh.eq_mul hWh.isUnit
  have hWm : W.Monic := hWh.isDistinguishedAt.monic
  have hWd : ∀ i < W.natDegree, W.coeff i ∈ maximalIdeal (MvPowerSeries (Fin n) k) :=
    fun i hi => hWh.isDistinguishedAt.mem hi
  have hWy0 : W ∈ (y.map e).comap Polynomial.coeToPowerSeries.ringHom := hWy
  have hht : y.height = (((y.map e).comap Polynomial.coeToPowerSeries.ringHom).comap
      (algebraMap (MvPowerSeries (Fin n) k) (Polynomial (MvPowerSeries (Fin n) k)))).height + 1 := by
    rw [← RingEquiv.height_map e y, powerSeries_height_eq_of_distinguished W hWm hWd (y.map e) hWy,
      powerSeriesRing_height_polynomial _ W hWm hWy0]
  have hdim1 : ringKrullDim (MvPowerSeries (Fin (n + 1)) k ⧸ y) =
      ringKrullDim (PowerSeries (MvPowerSeries (Fin n) k) ⧸ y.map e) :=
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv y (y.map e) e rfl)
  have hdim2 : ringKrullDim (PowerSeries (MvPowerSeries (Fin n) k) ⧸ y.map e) =
      ringKrullDim (Polynomial (MvPowerSeries (Fin n) k) ⧸
        (y.map e).comap Polynomial.coeToPowerSeries.ringHom) := by
    let φ : Polynomial (MvPowerSeries (Fin n) k) →+* PowerSeries (MvPowerSeries (Fin n) k) ⧸ y.map e :=
      (Ideal.Quotient.mk (y.map e)).comp Polynomial.coeToPowerSeries.ringHom
    have hφ : Function.Surjective φ := by
      intro f
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
      obtain ⟨p, t, hf⟩ := powerSeriesRing_exists_poly W hWm hWd f
      refine ⟨p, ?_⟩
      show Ideal.Quotient.mk (y.map e) (p : PowerSeries (MvPowerSeries (Fin n) k)) =
        Ideal.Quotient.mk (y.map e) f
      rw [Ideal.Quotient.eq, hf]
      have : (p : PowerSeries (MvPowerSeries (Fin n) k)) - (p + t * W) = -(t * W) := by ring
      rw [this]
      exact (y.map e).neg_mem ((y.map e).mul_mem_left _ hWy)
    have hker : RingHom.ker φ = (y.map e).comap Polynomial.coeToPowerSeries.ringHom := by
      rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact (ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hφ))).symm
  have hdim3 : ringKrullDim (Polynomial (MvPowerSeries (Fin n) k) ⧸
        (y.map e).comap Polynomial.coeToPowerSeries.ringHom) =
      ringKrullDim (MvPowerSeries (Fin n) k ⧸ (((y.map e).comap
        Polynomial.coeToPowerSeries.ringHom).comap
          (algebraMap (MvPowerSeries (Fin n) k) (Polynomial (MvPowerSeries (Fin n) k))))) := by
    have : Algebra.IsIntegral (MvPowerSeries (Fin n) k) (Polynomial (MvPowerSeries (Fin n) k) ⧸
        (y.map e).comap Polynomial.coeToPowerSeries.ringHom) :=
      powerSeriesRing_isIntegral_quotient_of_monic W hWm _ hWy0
    have : Algebra.IsIntegral (MvPowerSeries (Fin n) k ⧸ (((y.map e).comap
        Polynomial.coeToPowerSeries.ringHom).comap
          (algebraMap (MvPowerSeries (Fin n) k) (Polynomial (MvPowerSeries (Fin n) k)))))
        (Polynomial (MvPowerSeries (Fin n) k) ⧸
          (y.map e).comap Polynomial.coeToPowerSeries.ringHom) :=
      Algebra.IsIntegral.tower_top (MvPowerSeries (Fin n) k)
    exact (powerSeriesRing_ringKrullDim_eq_of_isIntegral Ideal.algebraMap_quotient_injective).symm
  rw [hht, hdim1, hdim2, hdim3, WithBot.coe_add, WithBot.coe_one, add_right_comm, ih,
    Nat.cast_succ]

private theorem powerSeriesRing_height_add_dim_fin (n : ℕ) : ∀ (y : Ideal (MvPowerSeries (Fin n) k)) [y.IsPrime],
    (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) k ⧸ y) = n := by
  induction n with
  | zero =>
    intro y hy
    have hyb : y = ⊥ := by
      have h1 : y ≤ maximalIdeal _ := le_maximalIdeal hy.ne_top
      rw [powerSeriesRing_maximalIdeal_eq_span, Set.range_eq_empty, Ideal.span_empty] at h1
      exact le_bot_iff.mp h1
    subst hyb
    rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      ringKrullDim_eq_of_ringEquiv (isEmptyEquiv (Fin 0) k).toRingEquiv,
      ringKrullDim_eq_zero_of_field]
    simp
  | succ n ih =>
    intro y hy
    by_cases hy0 : y = ⊥
    · subst hy0
      have hm : maximalIdeal (MvPowerSeries (Fin (n + 1)) k) ≠ ⊥ := by
        intro h
        have hX : (X 0 : MvPowerSeries (Fin (n + 1)) k) ∈ maximalIdeal _ := by
          rw [powerSeriesRing_mem_maximalIdeal_iff, constantCoeff_X]
        rw [h, Ideal.mem_bot] at hX
        have := congrArg (coeff (Finsupp.single (0 : Fin (n + 1)) 1)) hX
        rw [coeff_X, if_pos rfl, map_zero] at this
        exact one_ne_zero this
      have key := powerSeriesRing_height_add_dim_of_ne_bot ih (maximalIdeal _) hm
      rw [ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
          inferInstance), add_zero, IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at key
      rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), key]
      simp
    · exact powerSeriesRing_height_add_dim_of_ne_bot ih y hy0

theorem mvPowerSeries_height_add_ringKrullDim_quotient (σ : Type*) [Fintype σ]
    (y : Ideal (MvPowerSeries σ k)) [y.IsPrime] :
    (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries σ k ⧸ y) = Fintype.card σ := by
  let e := (renameEquiv k (Fintype.equivFin σ)).toRingEquiv
  have : (y.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  rw [← RingEquiv.height_map e y,
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv y (y.map e) e rfl)]
  exact powerSeriesRing_height_add_dim_fin (Fintype.card σ) (y.map e)

end LargeCharacteristic

end
