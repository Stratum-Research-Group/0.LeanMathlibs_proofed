import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace FrobeniusIdealRefinement
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

variable {p : ℕ}

theorem sum_pow_prime_eq_of_natCast_eq_zero (hp : p.Prime) {R : Type*} [CommRing R] (h0 : (p : R) = 0) {ι : Type*} (s : Finset ι)
    (g : ι → R) : (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, g i ^ p := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).2 h0
    have := Fact.mk hp
    simpa only [frobenius_def] using map_sum (frobenius R p) g s

theorem sub_pow_prime_eq_of_natCast_eq_zero (hp : p.Prime) {R : Type*} [CommRing R] (h0 : (p : R) = 0) (x y : R) :
    (x - y) ^ p = x ^ p - y ^ p := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).2 h0
    have := Fact.mk hp
    exact sub_pow_char x y

theorem add_pow_prime_eq_of_natCast_eq_zero (hp : p.Prime) {R : Type*} [CommRing R] (h0 : (p : R) = 0) (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).2 h0
    have := Fact.mk hp
    exact add_pow_char x y p

theorem monomial_map {A A' : Type*} [CommRing A] [CommRing A'] (f : A →+* A') {d : ℕ} (t : Fin d → A)
    (α : Fin d → Fin p) : monomial (fun i => f (t i)) α = f (monomial t α) := by
  simp [monomial, map_prod, map_pow]

theorem relFrobenius_map {A A' : Type*} [CommRing A] [CommRing A'] (f : A →+* A') {d : ℕ} (t : Fin d → A)
    (c : (Fin d → Fin p) → A) : relFrobenius p (fun i => f (t i)) (fun α => f (c α)) = f (relFrobenius p t c) := by
  simp only [relFrobenius, map_sum, map_mul, map_pow, monomial_map]

theorem relFrobenius_const_mul {A : Type*} [CommRing A] {d : ℕ} (t : Fin d → A) (k : A) (c : (Fin d → Fin p) → A) :
    relFrobenius p t (fun α => k * c α) = k ^ p * relFrobenius p t c := by
  simp only [relFrobenius, Finset.mul_sum, mul_pow, mul_assoc]

theorem relFrobenius_sub (hp : p.Prime) {A : Type*} [CommRing A] (h0 : (p : A) = 0) {d : ℕ} (t : Fin d → A)
    (c e : (Fin d → Fin p) → A) : relFrobenius p t (fun α => c α - e α) = relFrobenius p t c - relFrobenius p t e := by
  simp only [relFrobenius, sub_pow_prime_eq_of_natCast_eq_zero hp h0, sub_mul, Finset.sum_sub_distrib]

theorem relFrobenius_add (hp : p.Prime) {A : Type*} [CommRing A] (h0 : (p : A) = 0) {d : ℕ} (t : Fin d → A)
    (c e : (Fin d → Fin p) → A) : relFrobenius p t (fun α => c α + e α) = relFrobenius p t c + relFrobenius p t e := by
  simp only [relFrobenius, add_pow_prime_eq_of_natCast_eq_zero hp h0, add_mul, Finset.sum_add_distrib]

theorem relFrobenius_mul_const {A : Type*} [CommRing A] {d : ℕ} (t : Fin d → A) (k : A) (c : (Fin d → Fin p) → A) :
    relFrobenius p t (fun α => c α * k) = k ^ p * relFrobenius p t c := by
  simp only [mul_comm _ k]; exact relFrobenius_const_mul t k c

theorem eq_of_relFrobenius_eq {A : Type*} [CommRing A] {d : ℕ} {t : Fin d → A} (ht : IsPBasis p t)
    {c e : (Fin d → Fin p) → A} (h : relFrobenius p t c = relFrobenius p t e) : c = e :=
  (ht (relFrobenius p t c)).unique rfl h

theorem isPBasis_map_localization (hp : 0 < p) {A A' : Type*} [CommRing A] [CommRing A'] {d : ℕ} {t : Fin d → A}
    (ht : IsPBasis p t) (f : A →+* A') (h : A) (hu : IsUnit (f h))
    (hs : ∀ a' : A', ∃ a : A, ∃ n : ℕ, a' * f h ^ n = f a)
    (hk : ∀ a : A, f a = 0 → ∃ m : ℕ, h ^ m * a = 0) : IsPBasis p (fun i => f (t i)) := by
  obtain ⟨u, hu'⟩ := hu
  have hcd : ∀ c : (Fin d → Fin p) → A', ∃ N : ℕ, ∃ a : (Fin d → Fin p) → A,
      ∀ α, c α * f h ^ N = f (a α) := by
    intro c
    choose a n hn using fun α => hs (c α)
    refine ⟨Finset.univ.sup n, fun α => a α * h ^ (Finset.univ.sup n - n α), fun α => ?_⟩
    have hle : n α ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ α)
    rw [map_mul, ← hn α, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
  have hfu : ∀ k : ℕ, IsUnit (f h ^ k) := fun k => (hu' ▸ u.isUnit).pow k
  have hpp : ∀ m : ℕ, m * p = m + m * (p - 1) := fun m => by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp [Nat.mul_succ, Nat.add_comm]
  have huniq : ∀ c1 c2 : (Fin d → Fin p) → A',
      relFrobenius p (fun i => f (t i)) c1 = relFrobenius p (fun i => f (t i)) c2 → c1 = c2 := by
    intro c1 c2 hc
    obtain ⟨N1, a1, h1⟩ := hcd c1
    obtain ⟨N2, a2, h2⟩ := hcd c2
    set N := N1 + N2
    have e1 : ∀ α, c1 α * f h ^ N = f (a1 α * h ^ N2) := fun α => by
      rw [map_mul, ← h1 α, map_pow, mul_assoc, ← pow_add]
    have e2 : ∀ α, c2 α * f h ^ N = f (a2 α * h ^ N1) := fun α => by
      rw [map_mul, ← h2 α, map_pow, mul_assoc, ← pow_add, Nat.add_comm N2 N1]
    have hX : f (relFrobenius p t (fun α => a1 α * h ^ N2)) = f (relFrobenius p t (fun α => a2 α * h ^ N1)) := by
      rw [← relFrobenius_map, ← relFrobenius_map]
      simp only [← e1, ← e2]
      rw [relFrobenius_mul_const, relFrobenius_mul_const, hc]
    obtain ⟨m, hm⟩ := hk (relFrobenius p t (fun α => a1 α * h ^ N2) - relFrobenius p t (fun α => a2 α * h ^ N1))
      (by rw [map_sub, hX, sub_self])
    have hm' : relFrobenius p t (fun α => h ^ m * (a1 α * h ^ N2)) =
        relFrobenius p t (fun α => h ^ m * (a2 α * h ^ N1)) := by
      rw [relFrobenius_const_mul, relFrobenius_const_mul, ← pow_mul, hpp m, pow_add]
      linear_combination (h ^ (m * (p - 1))) * hm
    have hce := eq_of_relFrobenius_eq ht hm'
    funext α
    have hα := congrArg (fun g => f (g α)) hce
    simp only [map_mul, ← e1, ← e2, map_pow] at hα
    have hU : IsUnit (f h ^ N * f h ^ m) := (hfu N).mul (hfu m)
    apply hU.mul_left_cancel
    linear_combination hα
  intro a'
  obtain ⟨a, n, han⟩ := hs a'
  obtain ⟨c, hc0, -⟩ := ht (a * h ^ (n * (p - 1)))
  have hc : a * h ^ (n * (p - 1)) = relFrobenius p t c := hc0
  have hkey : a' * f h ^ (n * p) = f (a * h ^ (n * (p - 1))) := by
    rw [map_mul, ← han, map_pow, mul_assoc, ← pow_add, ← hpp n]
  have hu1 : (↑u⁻¹ : A') ^ (n * p) * f h ^ (n * p) = 1 := by
    rw [← hu', ← mul_pow, Units.inv_mul, one_pow]
  have hex : a' = relFrobenius p (fun i => f (t i)) (fun α => f (c α) * (↑u⁻¹ : A') ^ n) := by
    rw [relFrobenius_mul_const, relFrobenius_map, ← hc, ← hkey, ← pow_mul, mul_comm n p]
    rw [mul_comm p n]
    linear_combination (-a') * hu1
  exact ⟨_, hex, fun y hy => huniq _ _ (hy.symm.trans hex)⟩

def frobeniusIdeal (p : ℕ) {A : Type*} [CommRing A] (K : Ideal A) : Ideal A :=
  Ideal.span ((fun k => k ^ p) '' (K : Set A))

theorem coeff_mem_of_mem_frobeniusIdeal (hp : p.Prime) {A : Type*} [CommRing A] (h0 : (p : A) = 0) {d : ℕ}
    {t : Fin d → A} (ht : IsPBasis p t) (K : Ideal A) {x : A} (hx : x ∈ frobeniusIdeal p K)
    (c : (Fin d → Fin p) → A) (hc : x = relFrobenius p t c) : ∀ α, c α ∈ K := by
  have hW : ∃ e : (Fin d → Fin p) → A, (∀ α, e α ∈ K) ∧ x = relFrobenius p t e := by
    clear hc
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, hk, rfl⟩ := hy
      obtain ⟨c1, hc1, -⟩ := ht 1
      refine ⟨fun α => k * c1 α, fun α => K.mul_mem_right _ hk, ?_⟩
      rw [relFrobenius_const_mul]
      have : (1 : A) = relFrobenius p t c1 := hc1
      rw [← this, mul_one]
    | zero =>
      refine ⟨0, fun α => K.zero_mem, ?_⟩
      simp [relFrobenius, zero_pow hp.ne_zero]
    | add y z _ _ hy hz =>
      obtain ⟨e1, he1, rfl⟩ := hy
      obtain ⟨e2, he2, rfl⟩ := hz
      exact ⟨fun α => e1 α + e2 α, fun α => K.add_mem (he1 α) (he2 α), (relFrobenius_add hp h0 t e1 e2).symm⟩
    | smul a y _ hy =>
      obtain ⟨e1, he1, rfl⟩ := hy
      choose g hg using fun α => (ht (a * monomial t α)).exists
      refine ⟨fun β => ∑ α, e1 α * g α β, fun β => K.sum_mem fun α _ => K.mul_mem_right _ (he1 α), ?_⟩
      have hg' : ∀ α, a * monomial t α = relFrobenius p t (g α) := hg
      calc a • relFrobenius p t e1 = ∑ α, e1 α ^ p * (a * monomial t α) := by
              simp only [relFrobenius, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun α _ => by ring
        _ = ∑ α, ∑ β, (e1 α * g α β) ^ p * monomial t β := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [hg' α, relFrobenius, Finset.mul_sum]
              exact Finset.sum_congr rfl fun β _ => by ring
        _ = relFrobenius p t (fun β => ∑ α, e1 α * g α β) := by
              rw [Finset.sum_comm]; simp only [relFrobenius, sum_pow_prime_eq_of_natCast_eq_zero hp h0, Finset.sum_mul]
  obtain ⟨e, he, hxe⟩ := hW
  have := eq_of_relFrobenius_eq ht (hc.symm.trans hxe)
  intro α; rw [this]; exact he α

theorem exists_monotone_pow_le_frobeniusIdeal {A : Type*} [CommRing A] (J : Ideal A) (hJ : J.FG) :
    ∃ M : ℕ → ℕ, Monotone M ∧ ∀ m, m ≤ M m ∧ J ^ M m ≤ frobeniusIdeal p (J ^ m) := by
  have h1 : ∀ m, ∃ M, m ≤ M ∧ J ^ M ≤ frobeniusIdeal p (J ^ m) := by
    intro m
    have hrad : J ^ m ≤ (frobeniusIdeal p (J ^ m)).radical := fun x hx =>
      ⟨p, Ideal.subset_span ⟨x, hx, rfl⟩⟩
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (Ideal.FG.pow hJ)
    refine ⟨m * (k + 1), Nat.le_mul_of_pos_right m (Nat.succ_pos k), ?_⟩
    rw [pow_mul]
    exact le_trans (Ideal.pow_le_pow_right (Nat.le_succ k)) hk
  choose M0 hM0 using h1
  refine ⟨fun m => (Finset.range (m + 1)).sup M0, fun a b hab => ?_, fun m => ?_⟩
  · exact Finset.sup_mono (Finset.range_subset_range.mpr (by omega))
  · have hle : M0 m ≤ (Finset.range (m + 1)).sup M0 :=
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self m))
    exact ⟨(hM0 m).1.trans hle, le_trans (Ideal.pow_le_pow_right hle) (hM0 m).2⟩

theorem smodEq_pow_smul_top_iff_sub_mem {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) (x y : R) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem isPBasis_map_of_isAdicComplete (hp : p.Prime) {B B' : Type*} [CommRing B] [CommRing B'] (hB : (p : B) = 0)
    (hB' : (p : B') = 0) {d : ℕ} {t : Fin d → B} (ht : IsPBasis p t) (f : B →+* B') (J : Ideal B) (hJ : J.FG)
    (hc : IsAdicComplete (J.map f) B')
    (hsurj : ∀ (n : ℕ) (b' : B'), ∃ b : B, b' - f b ∈ J.map f ^ n)
    (hinj : ∀ (n : ℕ) (b : B), f b ∈ J.map f ^ n → b ∈ J ^ n) : IsPBasis p (fun i => f (t i)) := by
  obtain ⟨M, hMmono, hM⟩ := exists_monotone_pow_le_frobeniusIdeal (p := p) J hJ
  have hmemJ' : ∀ n b, b ∈ J ^ n → f b ∈ J.map f ^ n := fun n b hb => by
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem f hb
  have hcoef : ∀ m (c : (Fin d → Fin p) → B), relFrobenius p t c ∈ J ^ M m → ∀ α, c α ∈ J ^ m :=
    fun m c hx => coeff_mem_of_mem_frobeniusIdeal hp hB ht _ ((hM m).2 hx) c rfl
  have hΦ' : ∀ n (e : (Fin d → Fin p) → B'), (∀ α, e α ∈ J.map f ^ n) →
      relFrobenius p (fun i => f (t i)) e ∈ J.map f ^ n := fun n e he =>
    Ideal.sum_mem _ fun α _ => Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (he α) p hp.pos)
  have hle : ∀ m, J.map f ^ M m ≤ J.map f ^ m := fun m => Ideal.pow_le_pow_right (hM m).1
  have huniq : ∀ c1 c2 : (Fin d → Fin p) → B',
      relFrobenius p (fun i => f (t i)) c1 = relFrobenius p (fun i => f (t i)) c2 → c1 = c2 := by
    intro c1 c2 h12
    funext α
    rw [← sub_eq_zero]
    refine hc.haus' _ fun m => ?_
    rw [smodEq_pow_smul_top_iff_sub_mem, sub_zero]
    choose b hb using fun α => hsurj (M m) (c1 α - c2 α)
    have h1 := hΦ' (M m) _ hb
    rw [relFrobenius_sub hp hB', relFrobenius_sub hp hB', h12, sub_self, zero_sub, relFrobenius_map, neg_mem_iff] at h1
    have hbm := hcoef m b (hinj _ _ h1) α
    have := Ideal.add_mem _ (hle m (hb α)) (hmemJ' m _ hbm)
    simpa using this
  intro a'
  choose a ha using fun m => hsurj (M m) a'
  choose c hcdef using fun m => (ht (a m)).exists
  have hcdef' : ∀ m, a m = relFrobenius p t (c m) := hcdef
  have hcau : ∀ α, ∀ {m n : ℕ}, m ≤ n →
      f (c m α) ≡ f (c n α) [SMOD (J.map f ^ m • ⊤ : Submodule B' B')] := by
    intro α m n hmn
    rw [smodEq_pow_smul_top_iff_sub_mem, ← map_sub]
    refine hmemJ' m _ ?_
    have h1 : f (a m - a n) ∈ J.map f ^ M m := by
      have e : f (a m - a n) = (a' - f (a n)) - (a' - f (a m)) := by rw [map_sub]; ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (hMmono hmn) (ha n)) (ha m)
    have h2 := hinj _ _ h1
    rw [hcdef' m, hcdef' n, ← relFrobenius_sub hp hB] at h2
    exact hcoef m _ h2 α
  choose c' hc' using fun α => hc.prec' (fun n => f (c n α)) (hcau α)
  have heq : a' = relFrobenius p (fun i => f (t i)) c' := by
    rw [← sub_eq_zero]
    refine hc.haus' _ fun n => ?_
    rw [smodEq_pow_smul_top_iff_sub_mem, sub_zero]
    have e : a' - relFrobenius p (fun i => f (t i)) c' =
        (a' - f (a n)) + relFrobenius p (fun i => f (t i)) (fun α => f (c n α) - c' α) := by
      rw [relFrobenius_sub hp hB', relFrobenius_map, ← hcdef' n]; ring
    rw [e]
    refine Ideal.add_mem _ (hle n (ha n)) (hΦ' n _ fun α => ?_)
    exact (smodEq_pow_smul_top_iff_sub_mem _ _ _ _).1 (hc' α n)
  exact ⟨c', heq, fun y hy => huniq _ _ (hy.symm.trans heq)⟩

end FrobeniusIdealRefinement
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
