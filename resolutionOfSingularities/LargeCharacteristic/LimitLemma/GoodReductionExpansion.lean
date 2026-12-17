import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.LimitLemma.SettingFacts

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

section Generic

variable {σ : Type*} [Fintype σ]

theorem goodRedExp_monomial_eq_prod {R : Type*} [CommRing R] (b : σ →₀ ℕ) :
    (monomial b (1 : R) : MvPowerSeries σ R) = ∏ s, (X s : MvPowerSeries σ R) ^ b s := by
  classical
  have h : ∀ t : Finset σ, ∏ s ∈ t, (X s : MvPowerSeries σ R) ^ b s =
      monomial (∑ s ∈ t, Finsupp.single s (b s)) 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial,
        one_mul]
  rw [h, Finsupp.univ_sum_single]

theorem goodRedExp_mem_span_monomial {R : Type*} [CommRing R] {U : Set (σ →₀ ℕ)} (f : MvPowerSeries σ R)
    (hf : ∀ e, coeff e f ≠ 0 → e ∈ U) :
    f ∈ Ideal.span ((fun d => (monomial d (1 : R) : MvPowerSeries σ R)) '' U) := by
  classical
  let Smin : Set (σ →₀ ℕ) := {b | Minimal (· ∈ U) b}
  have hfin : Smin.Finite := WellQuasiOrderedLE.finite_of_isAntichain fun x hx y hy hxy hle =>
    hxy (le_antisymm hle (hy.2 hx.1 hle))
  have hex : ∀ b ∈ U, ∃ m ∈ Smin, m ≤ b := fun b hb => by
    obtain ⟨m, hmb, hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal hb
    exact ⟨m, hm, hmb⟩
  let ch : (σ →₀ ℕ) → (σ →₀ ℕ) := fun e => if h : e ∈ U then (hex e h).choose else 0
  have hch : ∀ e ∈ U, ch e ∈ Smin ∧ ch e ≤ e := fun e he => by
    simp only [ch, dif_pos he]
    exact (hex e he).choose_spec
  let F : (σ →₀ ℕ) → MvPowerSeries σ R := fun m d =>
    if d + m ∈ U ∧ ch (d + m) = m then coeff (d + m) f else 0
  have hF : ∀ m d, coeff d (F m) = if d + m ∈ U ∧ ch (d + m) = m then coeff (d + m) f else 0 :=
    fun _ _ => rfl
  have hsum : f = ∑ m ∈ hfin.toFinset, monomial m 1 * F m := by
    ext e
    rw [map_sum]
    simp only [coeff_monomial_mul, one_mul, hF]
    by_cases he : e ∈ U
    · obtain ⟨hcS, hce⟩ := hch e he
      rw [Finset.sum_eq_single (ch e)]
      · rw [if_pos hce, tsub_add_cancel_of_le hce, if_pos ⟨he, rfl⟩]
      · intro m _ hm
        split_ifs with h1 h2
        · rw [tsub_add_cancel_of_le h1] at h2
          exact absurd h2.2.symm hm
        · rfl
        · rfl
      · intro hnot
        exact absurd (hfin.mem_toFinset.2 hcS) hnot
    · rw [Finset.sum_eq_zero]
      · by_contra h
        exact he (hf e h)
      · intro m _
        split_ifs with h1 h2
        · rw [tsub_add_cancel_of_le h1] at h2
          exact absurd h2.1 he
        · rfl
        · rfl
  rw [hsum]
  exact Ideal.sum_mem _ fun m hm => Ideal.mul_mem_right _ _
    (Ideal.subset_span ⟨m, (hfin.mem_toFinset.1 hm).1, rfl⟩)

open Classical in

def goodRedExp_lowDeg (N : ℕ) : Finset (σ →₀ ℕ) :=
  ((Fintype.piFinset fun _ : σ => Finset.range N).image Finsupp.equivFunOnFinite.symm).filter
    fun m => m.degree < N

theorem goodRedExp_mem_lowDeg {N : ℕ} {e : σ →₀ ℕ} (he : e.degree < N) :
    e ∈ goodRedExp_lowDeg N := by
  classical
  rw [goodRedExp_lowDeg, Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨⇑e, Fintype.mem_piFinset.2 fun i => ?_, Finsupp.equivFunOnFinite_symm_coe e⟩, he⟩
  have : e i ≤ e.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
  rw [Finset.mem_range]
  omega

theorem goodRedExp_sub_trunc_mem {R : Type*} [CommRing R] (N : ℕ) (g : MvPowerSeries σ R) :
    g - (truncFinset R (goodRedExp_lowDeg N) g : MvPowerSeries σ R) ∈
      Ideal.span ((fun d => (monomial d (1 : R) : MvPowerSeries σ R)) ''
        {m | N ≤ m.degree}) := by
  refine goodRedExp_mem_span_monomial _ fun e he => ?_
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  apply he
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncFinset_of_mem _ (goodRedExp_mem_lowDeg hlt),
    sub_self]

end Generic

section Small

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] (T : Subring K)

def goodRedExp_intSubring : Subring (MvPowerSeries σ K) where
  carrier := {f | ∀ e, coeff e f ∈ T}
  mul_mem' := by
    classical
    intro f g hf hg e
    rw [coeff_mul]
    exact T.sum_mem fun p _ => T.mul_mem (hf _) (hg _)
  one_mem' := by
    classical
    intro e
    rw [coeff_one]
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  add_mem' := by
    intro f g hf hg e
    rw [map_add]
    exact T.add_mem (hf e) (hg e)
  zero_mem' := by
    intro e
    rw [map_zero]
    exact T.zero_mem
  neg_mem' := by
    intro f hf e
    rw [map_neg]
    exact T.neg_mem (hf e)

theorem goodRedExp_mem_intSubring {f : MvPowerSeries σ K} :
    f ∈ goodRedExp_intSubring (σ := σ) T ↔ ∀ e, coeff e f ∈ T := Iff.rfl

theorem goodRedExp_C_mem_intSubring {c : K} (hc : c ∈ T) :
    (C c : MvPowerSeries σ K) ∈ goodRedExp_intSubring (σ := σ) T := by
  classical
  intro e
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact T.zero_mem

def goodRedExp_Small (I : Ideal T) (N : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ e, ∃ x : T, x ∈ I ^ (N - e.degree) ∧ (x : K) = coeff e f

variable {T}

theorem goodRedExp_small_of_mem {I : Ideal T} {f : MvPowerSeries σ K}
    (hf : f ∈ goodRedExp_intSubring (σ := σ) T) : goodRedExp_Small T I 0 f := by
  intro e
  refine ⟨⟨coeff e f, hf e⟩, ?_, rfl⟩
  simp

theorem goodRedExp_mem_of_small {I : Ideal T} {N : ℕ} {f : MvPowerSeries σ K}
    (hf : goodRedExp_Small T I N f) : f ∈ goodRedExp_intSubring (σ := σ) T := by
  intro e
  obtain ⟨x, -, hx⟩ := hf e
  rw [← hx]
  exact x.2

theorem goodRedExp_small_add {I : Ideal T} {N : ℕ} {f g : MvPowerSeries σ K}
    (hf : goodRedExp_Small T I N f) (hg : goodRedExp_Small T I N g) :
    goodRedExp_Small T I N (f + g) := by
  intro e
  obtain ⟨x, hx, hx'⟩ := hf e
  obtain ⟨y, hy, hy'⟩ := hg e
  exact ⟨x + y, Ideal.add_mem _ hx hy, by rw [map_add, ← hx', ← hy']; rfl⟩

theorem goodRedExp_small_neg {I : Ideal T} {N : ℕ} {f : MvPowerSeries σ K}
    (hf : goodRedExp_Small T I N f) : goodRedExp_Small T I N (-f) := by
  intro e
  obtain ⟨x, hx, hx'⟩ := hf e
  exact ⟨-x, (Ideal.neg_mem_iff _).2 hx, by rw [map_neg, ← hx']; rfl⟩

theorem goodRedExp_small_sub {I : Ideal T} {N : ℕ} {f g : MvPowerSeries σ K}
    (hf : goodRedExp_Small T I N f) (hg : goodRedExp_Small T I N g) :
    goodRedExp_Small T I N (f - g) := by
  rw [sub_eq_add_neg]
  exact goodRedExp_small_add hf (goodRedExp_small_neg hg)

theorem goodRedExp_small_zero {I : Ideal T} {N : ℕ} :
    goodRedExp_Small T I N (0 : MvPowerSeries σ K) :=
  fun _ => ⟨0, Ideal.zero_mem _, by simp⟩

theorem goodRedExp_small_mono {I : Ideal T} {N N' : ℕ} (h : N' ≤ N) {f : MvPowerSeries σ K}
    (hf : goodRedExp_Small T I N f) : goodRedExp_Small T I N' f := by
  intro e
  obtain ⟨x, hx, hx'⟩ := hf e
  exact ⟨x, Ideal.pow_le_pow_right (by omega) hx, hx'⟩

theorem goodRedExp_small_mul {I : Ideal T} {N N' : ℕ} {f g : MvPowerSeries σ K}
    (hf : goodRedExp_Small T I N f) (hg : goodRedExp_Small T I N' g) :
    goodRedExp_Small T I (N + N') (f * g) := by
  classical
  choose xf hxf hxf' using hf
  choose xg hxg hxg' using hg
  intro e
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, xf p.1 * xg p.2, ?_, ?_⟩
  · refine Ideal.sum_mem _ fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hd : (p.1 + p.2).degree = p.1.degree + p.2.degree := map_add _ _ _
    rw [hp] at hd
    have hm := Ideal.mul_mem_mul (hxf p.1) (hxg p.2)
    rw [← pow_add] at hm
    exact Ideal.pow_le_pow_right (by omega) hm
  · rw [coeff_mul]
    push_cast
    exact Finset.sum_congr rfl fun p _ => by rw [hxf', hxg']

theorem goodRedExp_small_one_of {I : Ideal T} {f : MvPowerSeries σ K}
    (hf : f ∈ goodRedExp_intSubring (σ := σ) T) (h0 : ∃ x ∈ I, (x : K) = constantCoeff f) :
    goodRedExp_Small T I 1 f := by
  intro e
  by_cases he : e = 0
  · subst he
    obtain ⟨x, hx, hx'⟩ := h0
    refine ⟨x, by simpa using hx, ?_⟩
    rw [hx', coeff_zero_eq_constantCoeff_apply]
  · have : 1 ≤ e.degree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h
      exact he ((Finsupp.degree_eq_zero_iff e).1 h)
    refine ⟨⟨coeff e f, hf e⟩, ?_, rfl⟩
    rw [show 1 - e.degree = 0 by omega, pow_zero]
    simp

theorem goodRedExp_small_one {I : Ideal T} :
    goodRedExp_Small T I 0 (1 : MvPowerSeries σ K) :=
  goodRedExp_small_of_mem (Subring.one_mem _)

theorem goodRedExp_small_pow {I : Ideal T} {z : MvPowerSeries σ K}
    (hz : goodRedExp_Small T I 1 z) (k : ℕ) : goodRedExp_Small T I k (z ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact goodRedExp_small_one
  | succ k ih => rw [pow_succ]; exact goodRedExp_small_mul ih hz

theorem goodRedExp_small_prod {I : Ideal T} {z : σ → MvPowerSeries σ K}
    (hz : ∀ i, goodRedExp_Small T I 1 (z i)) (d : σ →₀ ℕ) :
    goodRedExp_Small T I d.degree (∏ i, z i ^ d i) := by
  classical
  rw [Finsupp.degree_eq_sum]
  have : ∀ s : Finset σ, goodRedExp_Small T I (∑ i ∈ s, d i) (∏ i ∈ s, z i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using goodRedExp_small_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact goodRedExp_small_mul (goodRedExp_small_pow (hz a) _) ih
  exact this Finset.univ

end Small

section Unique

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] {T : Subring K}

theorem goodRedExp_ringHom_ext {R : Type*} [CommRing R] (I : Ideal T) (hK : ⨅ N : ℕ, I ^ N = ⊥)
    (α β : MvPowerSeries σ R →+* MvPowerSeries σ K)
    (hC : ∀ a, α (C a) = β (C a)) (hX : ∀ i, α (X i) = β (X i))
    (hα : ∀ g, α g ∈ goodRedExp_intSubring (σ := σ) T)
    (hβ : ∀ g, β g ∈ goodRedExp_intSubring (σ := σ) T)
    (hz : ∀ i, goodRedExp_Small T I 1 (α (X i))) : α = β := by
  classical
  have hpoly : ∀ P : MvPolynomial σ R, α (P : MvPowerSeries σ R) = β P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C]; exact hC a
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hp, hX]
  have hsmall : ∀ (N : ℕ) (g : MvPowerSeries σ R), goodRedExp_Small T I N (α g - β g) := by
    intro N g
    have key : ∀ r ∈ Ideal.span ((fun d => (monomial d (1 : R) : MvPowerSeries σ R)) ''
        {m | N ≤ m.degree}), goodRedExp_Small T I N (α r) ∧ goodRedExp_Small T I N (β r) := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨d, hd, rfl⟩ := hx
        dsimp only
        have h1 : goodRedExp_Small T I N (α (monomial d 1)) := by
          rw [goodRedExp_monomial_eq_prod, map_prod]
          simp only [map_pow]
          exact goodRedExp_small_mono hd (goodRedExp_small_prod hz d)
        refine ⟨h1, ?_⟩
        rw [goodRedExp_monomial_eq_prod, map_prod] at h1 ⊢
        simp only [map_pow] at h1 ⊢
        simp only [hX] at h1
        exact h1
      | zero => simp only [map_zero]; exact ⟨goodRedExp_small_zero, goodRedExp_small_zero⟩
      | add x y _ _ hx hy =>
        rw [map_add, map_add]
        exact ⟨goodRedExp_small_add hx.1 hy.1, goodRedExp_small_add hx.2 hy.2⟩
      | smul c x _ hx =>
        rw [smul_eq_mul, map_mul, map_mul]
        refine ⟨?_, ?_⟩
        · simpa using goodRedExp_small_mul (goodRedExp_small_of_mem (I := I) (hα c)) hx.1
        · simpa using goodRedExp_small_mul (goodRedExp_small_of_mem (I := I) (hβ c)) hx.2
    have hr := key _ (goodRedExp_sub_trunc_mem N g)
    have e1 : α g - β g = α (g - (truncFinset R (goodRedExp_lowDeg N) g : MvPowerSeries σ R)) -
        β (g - (truncFinset R (goodRedExp_lowDeg N) g : MvPowerSeries σ R)) := by
      rw [map_sub, map_sub, hpoly]
      ring
    rw [e1]
    exact goodRedExp_small_sub hr.1 hr.2
  refine RingHom.ext fun g => MvPowerSeries.ext fun e => ?_
  rw [← sub_eq_zero, ← map_sub]
  have hN : ∀ N : ℕ, ∃ x : T, x ∈ I ^ N ∧ (x : K) = coeff e (α g - β g) := fun N => by
    obtain ⟨x, hx, hx'⟩ := hsmall (N + e.degree) g e
    exact ⟨x, by simpa using hx, hx'⟩
  obtain ⟨x0, -, hx0⟩ := hN 0
  have hmem : x0 ∈ ⨅ N : ℕ, I ^ N := by
    rw [Submodule.mem_iInf]
    intro N
    obtain ⟨x, hx, hx'⟩ := hN N
    have : x = x0 := Subtype.ext (hx'.trans hx0.symm)
    rwa [← this]
  rw [hK, Submodule.mem_bot] at hmem
  rw [← hx0, hmem]
  rfl

def goodRedExp_VB (N : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree < N → coeff e f = 0

theorem goodRedExp_vb_mul {a b : ℕ} {f g : MvPowerSeries σ K} (hf : goodRedExp_VB a f)
    (hg : goodRedExp_VB b g) : goodRedExp_VB (a + b) (f * g) := by
  classical
  intro e he
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hd : (p.1 + p.2).degree = p.1.degree + p.2.degree := map_add _ _ _
  rw [hp] at hd
  by_cases h1 : p.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem goodRedExp_vb_zero_left {b : ℕ} {f g : MvPowerSeries σ K} (hg : goodRedExp_VB b g) :
    goodRedExp_VB b (f * g) := by
  simpa using goodRedExp_vb_mul (a := 0) (f := f) (fun e he => absurd he (Nat.not_lt_zero _)) hg

theorem goodRedExp_vb_mono {a b : ℕ} (h : b ≤ a) {f : MvPowerSeries σ K}
    (hf : goodRedExp_VB a f) : goodRedExp_VB b f := fun e he => hf e (by omega)

theorem goodRedExp_vb_one_of {f : MvPowerSeries σ K} (hf : constantCoeff f = 0) :
    goodRedExp_VB 1 f := by
  intro e he
  have : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
  subst this
  rw [coeff_zero_eq_constantCoeff_apply, hf]

theorem goodRedExp_vb_prod {z : σ → MvPowerSeries σ K} (hz : ∀ i, goodRedExp_VB 1 (z i))
    (d : σ →₀ ℕ) : goodRedExp_VB d.degree (∏ i, z i ^ d i) := by
  classical
  rw [Finsupp.degree_eq_sum]
  have hpow : ∀ (i : σ) (k : ℕ), goodRedExp_VB k (z i ^ k) := by
    intro i k
    induction k with
    | zero => exact fun e he => absurd he (Nat.not_lt_zero _)
    | succ k ih => rw [pow_succ]; exact goodRedExp_vb_mul ih (hz i)
  have : ∀ s : Finset σ, goodRedExp_VB (∑ i ∈ s, d i) (∏ i ∈ s, z i ^ d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun e he => absurd he (by simp)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact goodRedExp_vb_mul (hpow a _) ih
  exact this Finset.univ

theorem goodRedExp_algHom_mem (θ : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K)
    (hθ : ∀ i, θ (X i) ∈ goodRedExp_intSubring (σ := σ) T)
    (hθ0 : ∀ i, constantCoeff (θ (X i)) = 0) {f : MvPowerSeries σ K}
    (hf : f ∈ goodRedExp_intSubring (σ := σ) T) : θ f ∈ goodRedExp_intSubring (σ := σ) T := by
  classical
  intro e
  set N := e.degree + 1
  set P := truncFinset K (goodRedExp_lowDeg (σ := σ) N) f
  have key : ∀ r ∈ Ideal.span ((fun d => (monomial d (1 : K) : MvPowerSeries σ K)) ''
      {m | N ≤ m.degree}), goodRedExp_VB N (θ r) := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      dsimp only
      rw [goodRedExp_monomial_eq_prod, map_prod]
      simp only [map_pow]
      exact goodRedExp_vb_mono hd (goodRedExp_vb_prod (fun i => goodRedExp_vb_one_of (hθ0 i)) d)
    | zero => rw [map_zero]; exact fun _ _ => by simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact fun e he => by rw [map_add, hx e he, hy e he, add_zero]
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul]
      exact goodRedExp_vb_zero_left hx
  have h1 := key _ (goodRedExp_sub_trunc_mem N f) e (by omega)
  have hP : θ (P : MvPowerSeries σ K) ∈ goodRedExp_intSubring (σ := σ) T := by
    rw [P.as_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, map_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
    have hmon : (monomial m (MvPolynomial.coeff m P) : MvPowerSeries σ K) =
        C (MvPolynomial.coeff m P) * monomial m 1 := by
      ext n
      rw [coeff_C_mul, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hcP : MvPolynomial.coeff m P ∈ T := by
      rw [coeff_truncFinset]
      split_ifs
      · exact hf m
      · exact T.zero_mem
    rw [hmon, map_mul, goodRedExp_monomial_eq_prod, map_prod]
    refine Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => ?_)
    · have : θ (C (MvPolynomial.coeff m P)) = C (MvPolynomial.coeff m P) :=
        θ.commutes (MvPolynomial.coeff m P)
      rw [this]
      exact goodRedExp_C_mem_intSubring T hcP
    · rw [map_pow]
      exact Subring.pow_mem _ (hθ i) _
  rw [map_sub, map_sub, sub_eq_zero] at h1
  rw [h1]
  exact hP e

end Unique

section Restrict

variable {σ : Type*} [Fintype σ] {R : Type*} [CommRing R] (P : σ → Prop) [DecidablePred P]

def goodRedExp_restrictFun (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun e => if ∀ i, P i → e i = 0 then coeff e f else 0

theorem goodRedExp_coeff_restrictFun (f : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    coeff e (goodRedExp_restrictFun P f) = if ∀ i, P i → e i = 0 then coeff e f else 0 := rfl

def goodRedExp_restrict : MvPowerSeries σ R →+* MvPowerSeries σ R where
  toFun := goodRedExp_restrictFun P
  map_one' := by
    classical
    ext e
    rw [goodRedExp_coeff_restrictFun, coeff_one]
    by_cases he : e = 0
    · subst he
      simp
    · simp [he]
  map_mul' f g := by
    classical
    ext e
    rw [goodRedExp_coeff_restrictFun, coeff_mul, coeff_mul]
    simp only [goodRedExp_coeff_restrictFun]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : ∀ i, P i → p.1 i = 0 := fun i hi => by
        have := hk i hi
        rw [← hp] at this
        simp only [Finsupp.coe_add, Pi.add_apply] at this
        omega
      have h2 : ∀ i, P i → p.2 i = 0 := fun i hi => by
        have := hk i hi
        rw [← hp] at this
        simp only [Finsupp.coe_add, Pi.add_apply] at this
        omega
      rw [if_pos h1, if_pos h2]
    · refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : ∀ i, P i → p.1 i = 0
      · have h2 : ¬ ∀ i, P i → p.2 i = 0 := by
          intro h2
          apply hk
          intro i hi
          rw [← hp]
          simp [h1 i hi, h2 i hi]
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  map_zero' := by
    ext e
    rw [goodRedExp_coeff_restrictFun]
    simp
  map_add' f g := by
    ext e
    rw [goodRedExp_coeff_restrictFun, map_add, map_add, goodRedExp_coeff_restrictFun,
      goodRedExp_coeff_restrictFun]
    split_ifs <;> simp

theorem goodRedExp_coeff_restrict (f : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    coeff e (goodRedExp_restrict P f) = if ∀ i, P i → e i = 0 then coeff e f else 0 := rfl

theorem goodRedExp_restrict_C (a : R) : goodRedExp_restrict P (C a : MvPowerSeries σ R) = C a := by
  classical
  ext e
  rw [goodRedExp_coeff_restrict, coeff_C]
  by_cases he : e = 0
  · subst he
    simp
  · simp [he]

theorem goodRedExp_restrict_X (i : σ) :
    goodRedExp_restrict P (X i : MvPowerSeries σ R) = if P i then 0 else X i := by
  classical
  ext e
  rw [goodRedExp_coeff_restrict, coeff_X]
  by_cases hP : P i
  · rw [if_pos hP, map_zero]
    by_cases he : e = Finsupp.single i 1
    · subst he
      rw [if_neg]
      intro h
      simpa using h i hP
    · simp [he]
  · rw [if_neg hP, coeff_X]
    by_cases he : e = Finsupp.single i 1
    · subst he
      rw [if_pos]
      intro j hj
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact hP hj
    · simp [he]

variable {K : Type*} [Field K] {T : Subring K}

theorem goodRedExp_restrict_mem {f : MvPowerSeries σ K}
    (hf : f ∈ goodRedExp_intSubring (σ := σ) T) :
    goodRedExp_restrict P f ∈ goodRedExp_intSubring (σ := σ) T := by
  intro e
  rw [goodRedExp_coeff_restrict]
  split_ifs
  · exact hf e
  · exact T.zero_mem

theorem goodRedExp_small_restrict {I : Ideal T} {N : ℕ} {f : MvPowerSeries σ K}
    (hf : goodRedExp_Small T I N f) : goodRedExp_Small T I N (goodRedExp_restrict P f) := by
  intro e
  rw [goodRedExp_coeff_restrict]
  split_ifs
  · exact hf e
  · exact ⟨0, Ideal.zero_mem _, by simp⟩

end Restrict

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

abbrev goodRedExp_T : Subring S.K' := (integralClosure (PowerSeries S.k) S.K').toSubring

theorem goodRedExp_dvr : IsDiscreteValuationRing S.goodRedExp_T :=
  S.integralClosure_isDiscreteValuationRing.1

theorem goodRedExp_io_mem (g : S.Lam) :
    S.io g ∈ goodRedExp_intSubring (σ := Fin n) S.goodRedExp_T :=
  fun e => (mem_integralClosure_iff _ _).2 (S.io_isExpansion.isIntegral_coeff g e)

theorem goodRedExp_not_isUnit_of {x : S.goodRedExp_T}
    (h : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → (x : S.K') * y ≠ 1) : ¬ IsUnit x := by
  rintro ⟨u, hu⟩
  apply h ((u⁻¹ : S.goodRedExp_Tˣ) : S.goodRedExp_T) ((mem_integralClosure_iff _ _).1 (u⁻¹ : S.goodRedExp_Tˣ).1.2)
  have h1 := congrArg (fun z : S.goodRedExp_T => (z : S.K')) u.mul_inv
  simp only [Subring.coe_mul, Subring.coe_one] at h1
  rw [← hu]
  exact h1

theorem goodRedExp_lam_nonunit (y : S.K') (hy : IsIntegral (PowerSeries S.k) y) :
    algebraMap (PowerSeries S.k) S.K' PowerSeries.X * y ≠ 1 := by
  intro h
  set f := IsScalarTower.toAlgHom (PowerSeries S.k) (LaurentSeries S.k) S.K'
  have hinv : y = f (algebraMap (PowerSeries S.k) (LaurentSeries S.k) PowerSeries.X)⁻¹ := by
    rw [map_inv₀]
    have : f (algebraMap (PowerSeries S.k) (LaurentSeries S.k) PowerSeries.X) =
        algebraMap (PowerSeries S.k) S.K' PowerSeries.X := by
      simp [f, IsScalarTower.algebraMap_apply (PowerSeries S.k) (LaurentSeries S.k) S.K']
    rw [this]
    exact (eq_inv_of_mul_eq_one_right h)
  rw [hinv] at hy
  have hy' := (isIntegral_algHom_iff f f.toRingHom.injective).1 hy
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hy'
  have h2 : algebraMap (PowerSeries S.k) (LaurentSeries S.k) (PowerSeries.X * z) = 1 := by
    rw [map_mul, hz, mul_inv_cancel₀]
    intro h0
    have := IsFractionRing.injective (PowerSeries S.k) (LaurentSeries S.k)
      (h0.trans (map_zero _).symm)
    exact PowerSeries.X_ne_zero this
  have h3 : PowerSeries.X * z = 1 :=
    IsFractionRing.injective (PowerSeries S.k) (LaurentSeries S.k) (h2.trans (map_one _).symm)
  have h4 := congrArg PowerSeries.constantCoeff h3
  simp at h4

section Local

variable [IsLocalRing S.goodRedExp_T]

theorem goodRedExp_mem_max {x : S.goodRedExp_T}
    (h : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → (x : S.K') * y ≠ 1) :
    x ∈ IsLocalRing.maximalIdeal S.goodRedExp_T := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact S.goodRedExp_not_isUnit_of h

theorem goodRedExp_small_io_X (i : Fin n) :
    goodRedExp_Small S.goodRedExp_T (IsLocalRing.maximalIdeal S.goodRedExp_T) 1 (S.io (X i)) := by
  refine goodRedExp_small_one_of (S.goodRedExp_io_mem _) ⟨⟨S.xi i,
    (mem_integralClosure_iff _ _).2 (S.xi_isIntegral i)⟩, S.goodRedExp_mem_max (S.xi_nonunit i), ?_⟩
  rw [S.io_isExpansion.apply_X]
  simp

theorem goodRedExp_small_io {g : S.Lam}
    (hg : PowerSeries.constantCoeff (constantCoeff g) = 0) :
    goodRedExp_Small S.goodRedExp_T (IsLocalRing.maximalIdeal S.goodRedExp_T) 1 (S.io g) := by
  classical
  set I := IsLocalRing.maximalIdeal S.goodRedExp_T
  obtain ⟨c', hc'⟩ := PowerSeries.X_dvd_iff.2 hg
  have hr : g - C (constantCoeff g) ∈ Ideal.span ((fun d => (monomial d (1 : PowerSeries S.k) :
      S.Lam)) '' {m | m ≠ 0}) := by
    refine goodRedExp_mem_span_monomial _ fun e he => ?_
    intro h0
    apply he
    rw [h0, map_sub, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, sub_self]
  have key : ∀ r ∈ Ideal.span ((fun d => (monomial d (1 : PowerSeries S.k) : S.Lam)) ''
      {m | m ≠ 0}), goodRedExp_Small S.goodRedExp_T I 1 (S.io r) := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      dsimp only
      rw [goodRedExp_monomial_eq_prod, map_prod]
      simp only [map_pow]
      refine goodRedExp_small_mono ?_ (goodRedExp_small_prod S.goodRedExp_small_io_X d)
      rw [Nat.one_le_iff_ne_zero]
      intro h
      exact hd ((Finsupp.degree_eq_zero_iff d).1 h)
    | zero => rw [map_zero]; exact goodRedExp_small_zero
    | add x y _ _ hx hy => rw [map_add]; exact goodRedExp_small_add hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, map_mul]
      simpa using goodRedExp_small_mul (goodRedExp_small_of_mem (I := I) (S.goodRedExp_io_mem c)) hx
  have hC : goodRedExp_Small S.goodRedExp_T I 1 (S.io (C (constantCoeff g))) := by
    rw [S.io_isExpansion.apply_C, hc', map_mul]
    set x1 : S.goodRedExp_T := ⟨algebraMap (PowerSeries S.k) S.K' PowerSeries.X,
      (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩
    set x2 : S.goodRedExp_T := ⟨algebraMap (PowerSeries S.k) S.K' c',
      (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩
    have hx1 : x1 ∈ I := S.goodRedExp_mem_max S.goodRedExp_lam_nonunit
    refine goodRedExp_small_one_of (goodRedExp_C_mem_intSubring _ (x1 * x2).2)
      ⟨x1 * x2, Ideal.mul_mem_right _ _ hx1, ?_⟩
    simp [x1, x2]
  have e : S.io g = S.io (C (constantCoeff g)) + S.io (g - C (constantCoeff g)) := by
    rw [← map_add, add_sub_cancel]
  rw [e]
  exact goodRedExp_small_add hC (key _ hr)

theorem goodRedExp_ev_mem {g : S.Lam} (hg : PowerSeries.constantCoeff (constantCoeff g) = 0) :
    ∃ x ∈ IsLocalRing.maximalIdeal S.goodRedExp_T, (x : S.K') = S.ev g := by
  obtain ⟨x, hx, hx'⟩ := S.goodRedExp_small_io hg 0
  refine ⟨x, by simpa using hx, ?_⟩
  rw [hx', coeff_zero_eq_constantCoeff_apply]
  rfl

end Local

abbrev goodRedExp_moved (c : Fin n → S.K') (hc : ∀ i, IsIntegral (PowerSeries S.k) (c i))
    (hcn : ∀ i (y : S.K'), IsIntegral (PowerSeries S.k) y → c i * y ≠ 1) : Setting.{u} p n :=
  { S with xi := c, xi_isIntegral := hc, xi_nonunit := hcn }

theorem goodRedExp_ev_isIntegral (g : S.Lam) : IsIntegral (PowerSeries S.k) (S.ev g) := by
  have := S.io_isExpansion.isIntegral_coeff g 0
  rwa [coeff_zero_eq_constantCoeff_apply] at this

theorem goodRedExp_constantCoeff_of_isCoordinates {Xc : Fin n → S.Lam} (hX : S.IsCoordinates Xc)
    (i : Fin n) : PowerSeries.constantCoeff (constantCoeff (Xc i)) = 0 := by
  have h := mem_seriesMaximalIdeal.1 (hX.mem_maximalIdeal i)
  rw [red, MvPowerSeries.constantCoeff_map] at h
  exact h

theorem goodRedExp_ev_nonunit [IsLocalRing S.goodRedExp_T] {Xc : Fin n → S.Lam}
    (hX : S.IsCoordinates Xc) (i : Fin n) (y : S.K') (hy : IsIntegral (PowerSeries S.k) y) :
    S.ev (Xc i) * y ≠ 1 := by
  intro h
  obtain ⟨x, hx, hx'⟩ := S.goodRedExp_ev_mem (S.goodRedExp_constantCoeff_of_isCoordinates hX i)
  have hu : IsUnit x := by
    refine isUnit_iff_exists_inv.2 ⟨⟨y, (mem_integralClosure_iff _ _).2 hy⟩, ?_⟩
    apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_one]
    rw [hx']
    exact h
  exact (IsLocalRing.mem_maximalIdeal x).1 hx hu

theorem goodRedExp_iInf_pow [IsLocalRing S.goodRedExp_T] :
    ⨅ N : ℕ, IsLocalRing.maximalIdeal S.goodRedExp_T ^ N = ⊥ := by
  have : IsNoetherianRing S.goodRedExp_T := by
    have := S.goodRedExp_dvr
    infer_instance
  exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top

theorem goodRedExp_io_eq [IsLocalRing S.goodRedExp_T] {Xc : Fin n → S.Lam}
    (hX : S.IsCoordinates Xc) (hc : ∀ i, IsIntegral (PowerSeries S.k) (S.ev (Xc i)))
    (hcn : ∀ i (y : S.K'), IsIntegral (PowerSeries S.k) y → S.ev (Xc i) * y ≠ 1)
    (φ : S.Lam ≃ₐ[PowerSeries S.k] S.Lam) (hφ : ∀ i, φ (X i) = Xc i)
    (χ : S.BB ≃ₐ[S.K'] S.BB) (hχ : ∀ i, χ.symm (X i) = S.recentred Xc i) (g : S.Lam) :
    S.io (φ g) = χ.symm ((S.goodRedExp_moved (fun i => S.ev (Xc i)) hc hcn).io g) := by
  let S' := S.goodRedExp_moved (fun i => S.ev (Xc i)) hc hcn
  have hτ : S'.IsExpansion S'.io := S'.io_isExpansion
  have hτC : ∀ a, S'.io (C a) = C (algebraMap (PowerSeries S.k) S.K' a) := hτ.apply_C
  have hτX : ∀ i, S'.io (X i) = C (S.ev (Xc i)) + X i := hτ.apply_X
  have hτint : ∀ g e, IsIntegral (PowerSeries S.k) (coeff e (S'.io g)) := hτ.isIntegral_coeff
  have hχint : ∀ f ∈ goodRedExp_intSubring (σ := Fin n) S.goodRedExp_T,
      χ.symm f ∈ goodRedExp_intSubring (σ := Fin n) S.goodRedExp_T := by
    intro f hf
    refine goodRedExp_algHom_mem (χ.symm : S.BB →ₐ[S.K'] S.BB) (fun i => ?_) (fun i => ?_) hf
    · rw [AlgEquiv.coe_toAlgHom, hχ, recentred]
      exact Subring.sub_mem _ (S.goodRedExp_io_mem _)
        (goodRedExp_C_mem_intSubring _ ((mem_integralClosure_iff _ _).2 (hc i)))
    · rw [AlgEquiv.coe_toAlgHom, hχ, recentred, map_sub, constantCoeff_C]
      exact sub_self _
  have key := goodRedExp_ringHom_ext (IsLocalRing.maximalIdeal S.goodRedExp_T) S.goodRedExp_iInf_pow
    (S.io.comp (φ : S.Lam →+* S.Lam)) ((χ.symm : S.BB →+* S.BB).comp S'.io) (fun a => ?_)
    (fun i => ?_) (fun g => S.goodRedExp_io_mem _) (fun g => hχint _ fun e =>
      (mem_integralClosure_iff _ _).2 (hτint g e)) (fun i => ?_)
  · exact congrArg (fun F => F g) key
  · simp only [RingHom.comp_apply, RingHom.coe_coe]
    have h1 : φ (C a) = C a := φ.commutes a
    have h2 : χ.symm (C (algebraMap (PowerSeries S.k) S.K' a)) =
        C (algebraMap (PowerSeries S.k) S.K' a) := χ.symm.commutes _
    rw [h1, hτC, h2, S.io_isExpansion.apply_C]
  · simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [hφ, hτX, map_add, hχ, recentred]
    have h2 : χ.symm (C (S.ev (Xc i))) = C (S.ev (Xc i)) := χ.symm.commutes _
    rw [h2]
    ring
  · simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [hφ]
    exact S.goodRedExp_small_io (S.goodRedExp_constantCoeff_of_isCoordinates hX i)

theorem goodRedExp_io_restrict [IsLocalRing S.goodRedExp_T] (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ i, P i → S.xi i = 0) (g : S.Lam) :
    S.io (goodRedExp_restrict P g) = goodRedExp_restrict P (S.io g) := by
  have key := goodRedExp_ringHom_ext (IsLocalRing.maximalIdeal S.goodRedExp_T) S.goodRedExp_iInf_pow
    ((goodRedExp_restrict P).comp S.io) (S.io.comp (goodRedExp_restrict P)) (fun a => ?_)
    (fun i => ?_) (fun g => goodRedExp_restrict_mem P (S.goodRedExp_io_mem g))
    (fun g => S.goodRedExp_io_mem _)
    (fun i => goodRedExp_small_restrict P (S.goodRedExp_small_io_X i))
  · exact (congrArg (fun F => F g) key).symm
  · simp only [RingHom.comp_apply]
    rw [S.io_isExpansion.apply_C, goodRedExp_restrict_C, goodRedExp_restrict_C,
      S.io_isExpansion.apply_C]
  · simp only [RingHom.comp_apply]
    rw [S.io_isExpansion.apply_X, goodRedExp_restrict_X, map_add, goodRedExp_restrict_C,
      goodRedExp_restrict_X]
    by_cases hi : P i
    · rw [if_pos hi, if_pos hi, hP i hi, map_zero, map_zero, add_zero]
    · rw [if_neg hi, if_neg hi, S.io_isExpansion.apply_X]

end Setting

end LimitLemma

end LargeCharacteristic

end
