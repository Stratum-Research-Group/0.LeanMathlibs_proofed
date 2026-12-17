import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ZeroVariablesSpecialization
open scoped BigOperators
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
universe u

def yExponent {σ : Type} (isY : σ → Bool) (N : σ →₀ ℕ) : σ → ℤ := fun i => if isY i then (N i : ℤ) else 0

def yDegree {σ : Type} [Fintype σ] (isY : σ → Bool) (N : σ →₀ ℕ) : ℕ := ∑ i, if isY i then N i else 0

def yExponentPair {σ : Type} (isY : σ → Bool) (N : σ →₀ ℕ) : ℤ × (σ → ℤ) := (0, yExponent isY N)

noncomputable abbrev coeffProdOneAddXZpow {k : Type u} [CommRing k] {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → ℤ) (N : σ →₀ ℕ) : k :=
  coeff N ((prodOneAddXZpow p : (MvPowerSeries σ k)ˣ) : MvPowerSeries σ k)

structure MonomialHasseSystem (A : Type u) [CommRing A] [IsLocalRing A] (σ : Type) [Fintype σ]
    [DecidableEq σ] where
  D : (σ →₀ ℕ) → A →+ A
  D_zero : ∀ f, D 0 f = f
  leib : ∀ N f g, D N (f * g) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N, D x.1 f * D x.2 g
  isY : σ → Bool
  isW : σ → Bool
  Valid : ℤ × (σ → ℤ) → Prop
  mon : ℤ × (σ → ℤ) → A
  valid_add : ∀ p q, Valid p → Valid q → Valid (p + q)
  mon_add : ∀ p q, Valid p → Valid q → mon (p + q) = mon p * mon q
  valid_zero : Valid 0
  mon_zero : mon 0 = 1
  valid_single : ∀ i, isY i = true → Valid (0, Pi.single i 1)
  valid_w : Valid (1, 0)
  delta : ∀ p N, Valid p → mon (yExponentPair isY N) * D N (mon p) = coeffProdOneAddXZpow p.2 N * mon p
  coeff_eq_zero_of_exists_isW : ∀ p N, Valid p → (∃ i, isW i = true ∧ N i ≠ 0) → (coeffProdOneAddXZpow p.2 N : A) = 0
  ylead : ℤ × (σ → ℤ) → σ →₀ ℕ
  ylead_spec : ∀ p, Valid p → Valid (p - yExponentPair isY (ylead p)) ∧ (∀ i, isY i = true → (p - yExponentPair isY (ylead p)).2 i = 0) ∧
    D (ylead p) (mon p) = mon (p - yExponentPair isY (ylead p)) ∧ p = yExponentPair isY (ylead p) + (p - yExponentPair isY (ylead p))
  m_span : maximalIdeal A = Ideal.span {x | ∃ p, Valid p ∧ p ≠ 0 ∧ x = mon p}
  gens : ∃ G : Finset (ℤ × (σ → ℤ)), (∀ g ∈ G, Valid g ∧ g ≠ 0) ∧ ∀ p, Valid p → p ∈ AddSubmonoid.closure (G : Set (ℤ × (σ → ℤ)))

namespace MonomialHasseSystem
variable {A : Type u} [CommRing A] [IsLocalRing A] {σ : Type} [Fintype σ]
  [DecidableEq σ] (S : MonomialHasseSystem A σ)

def HasApproxConstantLifts : Prop := ∀ (n : ℕ) (u : A), ∃ l, u - l ∈ maximalIdeal A ∧ ∀ N : σ →₀ ℕ, (∀ i, S.isW i = true → N i = 0) →
  N ≠ 0 → S.D N l ∈ maximalIdeal A ^ (n - N.degree)

theorem isExponent_nsmul_and_monomial_nsmul_eq_pow {p : ℤ × (σ → ℤ)} (hp : S.Valid p) (n : ℕ) : S.Valid (n • p) ∧ S.mon (n • p) = S.mon p ^ n := by
  induction n with
  | zero => simp [S.valid_zero, S.mon_zero]
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact ⟨S.valid_add _ _ ih.1 hp, by rw [S.mon_add _ _ ih.1 hp, ih.2]⟩

theorem isExponent_sum_and_monomial_sum_eq_prod {ι : Type} (s : Finset ι) (f : ι → ℤ × (σ → ℤ)) (n : ι → ℕ) (hf : ∀ i ∈ s, S.Valid (f i)) :
    S.Valid (∑ i ∈ s, n i • f i) ∧ S.mon (∑ i ∈ s, n i • f i) = ∏ i ∈ s, S.mon (f i) ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.valid_zero, S.mon_zero]
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 := S.isExponent_nsmul_and_monomial_nsmul_eq_pow (hf a (Finset.mem_insert_self a s)) (n a)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨S.valid_add _ _ h1.1 ih'.1, by rw [S.mon_add _ _ h1.1 ih'.1, h1.2, ih'.2]⟩

theorem monomial_mem_maximalIdeal {p : ℤ × (σ → ℤ)} (hp : S.Valid p) (h0 : p ≠ 0) : S.mon p ∈ maximalIdeal A := by
  rw [S.m_span]; exact Ideal.subset_span ⟨p, hp, h0, rfl⟩

theorem yExponent_eq_sum (N : σ →₀ ℕ) : yExponent S.isY N = ∑ i, (if S.isY i then N i else 0) • (Pi.single i 1 : σ → ℤ) := by
  funext j
  simp only [yExponent, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  split_ifs <;> simp_all

theorem yExponentPair_eq_sum (N : σ →₀ ℕ) : yExponentPair S.isY N = ∑ i, (if S.isY i then N i else 0) • ((0, Pi.single i 1) : ℤ × (σ → ℤ)) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    simp only [Prod.smul_fst, smul_zero, Finset.sum_const_zero]
    rfl
  · rw [Prod.snd_sum]
    simp only [Prod.smul_snd]
    exact S.yExponent_eq_sum N

theorem isExponent_yExponentPair_and_monomial_mem (N : σ →₀ ℕ) : S.Valid (yExponentPair S.isY N) ∧ S.mon (yExponentPair S.isY N) ∈ maximalIdeal A ^ yDegree S.isY N := by
  classical
  let s : Finset σ := Finset.univ.filter fun i => S.isY i = true
  have hs : yExponentPair S.isY N = ∑ i ∈ s, N i • ((0, Pi.single i 1) : ℤ × (σ → ℤ)) := by
    rw [yExponentPair_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hv : ∀ i ∈ s, S.Valid (0, Pi.single i 1) := fun i hi => S.valid_single i (Finset.mem_filter.1 hi).2
  obtain ⟨h1, h2⟩ := S.isExponent_sum_and_monomial_sum_eq_prod s (fun i => (0, Pi.single i 1)) (fun i => N i) hv
  refine ⟨hs ▸ h1, ?_⟩
  rw [hs, h2]
  have hd : yDegree S.isY N = ∑ i ∈ s, N i := by rw [yDegree, Finset.sum_filter]
  rw [hd]
  have := Ideal.prod_mem_prod (s := s) (I := fun i => maximalIdeal A ^ N i) (x := fun i => S.mon (0, Pi.single i 1) ^ N i)
    (fun i hi => Ideal.pow_mem_pow (S.monomial_mem_maximalIdeal (hv i hi) (by
      intro h; have := congrFun (congrArg Prod.snd h) i; simp at this)) _)
  rw [Finset.prod_pow_eq_pow_sum] at this
  exact this

theorem yDegree_add (N1 N2 : σ →₀ ℕ) : yDegree S.isY (N1 + N2) = yDegree S.isY N1 + yDegree S.isY N2 := by
  simp only [yDegree, Finsupp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem yExponent_eq_zero_of_yDegree_eq_zero {N : σ →₀ ℕ} (h : yDegree S.isY N = 0) : yExponent S.isY N = 0 := by
  funext i
  simp only [yExponent, Pi.zero_apply]
  split_ifs with hi
  · have := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
    simp only [hi, if_true] at this
    simp [this]
  · rfl

theorem yExponentPair_eq_zero_of_yDegree_eq_zero {N : σ →₀ ℕ} (h : yDegree S.isY N = 0) : yExponentPair S.isY N = 0 :=
  Prod.ext rfl (S.yExponent_eq_zero_of_yDegree_eq_zero h)

theorem hasse_mem_maximalIdeal_of_yDegree_eq_zero {x : A} (hx : x ∈ maximalIdeal A) : ∀ N, yDegree S.isY N = 0 → S.D N x ∈ maximalIdeal A := by
  rw [S.m_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, h0, rfl⟩ := hx
    intro N hN
    have h := S.delta p N hp
    rw [S.yExponentPair_eq_zero_of_yDegree_eq_zero hN, S.mon_zero, one_mul] at h
    rw [h]
    exact Ideal.mul_mem_left _ _ (S.monomial_mem_maximalIdeal hp h0)
  | zero => intro N _; rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => intro N hN; rw [map_add]; exact Ideal.add_mem _ (hx N hN) (hy N hN)
  | smul a x _ hx =>
    intro N hN
    rw [smul_eq_mul, S.leib]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (hx q.2 ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have := S.yDegree_add q.1 q.2
    rw [hq] at this
    omega

theorem hasse_mem_maximalIdeal_pow_sub_yDegree (n : ℕ) : ∀ N x, x ∈ maximalIdeal A ^ n → S.D N x ∈ maximalIdeal A ^ (n - yDegree S.isY N) := by
  induction n with
  | zero => intro N x _; simp
  | succ n ih =>
    intro N x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [S.leib]
      refine Ideal.sum_mem _ fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hadd := S.yDegree_add q.1 q.2
      rw [hq] at hadd
      have h1 := ih q.1 a ha
      by_cases h2 : yDegree S.isY q.2 = 0
      · have h3 := S.hasse_mem_maximalIdeal_of_yDegree_eq_zero hb q.2 h2
        have := Ideal.mul_mem_mul h1 h3
        rw [← pow_succ] at this
        exact Ideal.pow_le_pow_right (by omega) this
      · have := Ideal.mul_mem_right (S.D q.2 b) _ h1
        exact Ideal.pow_le_pow_right (by omega) this
    · intro x y hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy

def logHasse (N : σ →₀ ℕ) (f : A) : A := S.mon (yExponentPair S.isY N) * S.D N f

theorem logHasse_mem_maximalIdeal_pow {n : ℕ} (N : σ →₀ ℕ) {x : A} (hx : x ∈ maximalIdeal A ^ n) : S.logHasse N x ∈ maximalIdeal A ^ n := by
  have h1 := (S.isExponent_yExponentPair_and_monomial_mem N).2
  have h2 := S.hasse_mem_maximalIdeal_pow_sub_yDegree n N x hx
  have := Ideal.mul_mem_mul h1 h2
  rw [← pow_add] at this
  exact Ideal.pow_le_pow_right (by omega) this

theorem logHasse_monomial_eq_coeffProdOneAddXZpow_mul {p : ℤ × (σ → ℤ)} (hp : S.Valid p) (N : σ →₀ ℕ) : S.logHasse N (S.mon p) = coeffProdOneAddXZpow p.2 N * S.mon p :=
  S.delta p N hp

def IsApproxConstant (n : ℕ) (l : A) : Prop :=
  ∀ N : σ →₀ ℕ, (∀ i, S.isW i = true → N i = 0) → N ≠ 0 → S.D N l ∈ maximalIdeal A ^ (n - N.degree)

theorem logHasse_mul_sub_mul_logHasse_mem_of_isApproxConstant {n : ℕ} {l : A} (hl : S.IsApproxConstant n l) (N : σ →₀ ℕ) (hN : ∀ i, S.isW i = true → N i = 0) (x : A) :
    S.logHasse N (l * x) - l * S.logHasse N x ∈ maximalIdeal A ^ (n - N.degree) := by
  have hmem : ((0 : σ →₀ ℕ), N) ∈ Finset.HasAntidiagonal.antidiagonal N := by simp
  have h : S.D N (l * x) - l * S.D N x ∈ maximalIdeal A ^ (n - N.degree) := by
    rw [S.leib, ← Finset.add_sum_erase _ _ hmem, S.D_zero, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun q hq => ?_
    obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hq1 : q.1 ≠ 0 := by
      intro h0; apply hne; ext1
      · exact h0
      · simp only; rw [← hq, h0, zero_add]
    have hc : ∀ i, S.isW i = true → q.1 i = 0 := by
      intro i hi; have := hN i hi; rw [← hq] at this; simp only [Finsupp.add_apply] at this; omega
    have hdeg : q.1.degree ≤ N.degree := by rw [← hq, map_add]; omega
    exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (hl q.1 hc hq1))
  have : S.logHasse N (l * x) - l * S.logHasse N x = S.mon (yExponentPair S.isY N) * (S.D N (l * x) - l * S.D N x) := by
    simp only [logHasse]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ h

end MonomialHasseSystem
end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
