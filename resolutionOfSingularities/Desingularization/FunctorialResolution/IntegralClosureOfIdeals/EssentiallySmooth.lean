import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.FractionRingMap
import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
import Desingularization.FunctorialResolution.NormalizationBaseChange.NormalizationUnderSmoothBaseChange
import Desingularization.FunctorialResolution.TotalFractions.TotalFractionRings
import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.Ingredients TensorProduct
open scoped nonZeroDivisors

namespace Desingularization.FunctorialResolution.IntegralClosureOfIdeals

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

private theorem mem_integralClosureSet_iff_mem_ideal {R : Type u} [CommRing R] (K : Ideal R) (z : R) :
    z ∈ integralClosureSet K ↔ z ∈ IntegralClosurePowers.integralClosureIdeal K := by
  rw [← SetLike.mem_coe, IntegralClosurePowers.coe_integralClosureIdeal]

private theorem exists_mul_mem_integralClosureSet_of_map (M : Submonoid A) [IsLocalization M B]
    (J : Ideal A) (y : A) (hy : algebraMap A B y ∈ integralClosureSet (J.map (algebraMap A B))) :
    ∃ m ∈ M, m * y ∈ integralClosureSet J := by
  classical
  rw [IntegralClosurePowers.mem_integralClosureSet_iff] at hy
  obtain ⟨n, c, hc, heq⟩ := hy
  have hc' : ∀ k, ∃ p : A × M, p.1 ∈ J ^ k ∧ c k * algebraMap A B p.2 = algebraMap A B p.1 := by
    intro k
    have hk := hc k
    rw [← Ideal.map_pow] at hk
    obtain ⟨⟨a, s⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff M B).1 hk
    exact ⟨((a : A), s), a.2, h⟩
  choose p hp1 hp2 using hc'
  obtain ⟨T, hT⟩ : ∃ T : A, T = ∏ k ∈ Finset.range (n + 1), ((p k).2 : A) := ⟨_, rfl⟩
  have hTM : T ∈ M := hT ▸ Submonoid.prod_mem _ (fun k _ => (p k).2.2)
  obtain ⟨d, hd⟩ : ∃ d : ℕ → A,
      ∀ k, d k = (p k).1 * ∏ l ∈ (Finset.range (n + 1)).erase k, ((p l).2 : A) := ⟨_, fun _ => rfl⟩
  have hdc : ∀ k ∈ Finset.range (n + 1), c k * algebraMap A B T = algebraMap A B (d k) := by
    intro k hk
    rw [hT, ← Finset.mul_prod_erase _ _ hk, map_mul, ← mul_assoc, hp2 k, hd, map_mul]
  obtain ⟨e, he⟩ : ∃ e : ℕ → A, ∀ k, e k = d k * T ^ (k - 1) := ⟨_, fun _ => rfl⟩
  have heJ : ∀ k, e k ∈ J ^ k := fun k => by
    rw [he, hd]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hp1 k))
  obtain ⟨P, hP⟩ : ∃ P : A, P = (T * y) ^ n + ∑ i ∈ Finset.range n, e (n - i) * (T * y) ^ i :=
    ⟨_, rfl⟩
  have hPB : algebraMap A B P = 0 := by
    have hexp : algebraMap A B P = algebraMap A B T ^ n *
        ((algebraMap A B y) ^ n + ∑ i ∈ Finset.range n, c (n - i) * (algebraMap A B y) ^ i) := by
      rw [hP, map_add, map_sum, map_pow, map_mul, mul_add, mul_pow, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hk : n - i ∈ Finset.range (n + 1) := by
        rw [Finset.mem_range]; omega
      have hTpow : algebraMap A B T ^ n =
          algebraMap A B T ^ (n - i - 1) * algebraMap A B T * algebraMap A B T ^ i := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      simp only [he, map_mul, map_pow]
      rw [← hdc _ hk, hTpow]
      ring
    rw [hexp, heq, mul_zero]
  obtain ⟨⟨m, hm⟩, hmP⟩ := (IsLocalization.map_eq_zero_iff M B P).1 hPB
  refine ⟨m * T, M.mul_mem hm hTM, ?_⟩
  rcases n with _ | n
  · have hP1 : P = 1 := by rw [hP]; simp
    rw [hP1, mul_one] at hmP
    have hm0 : m = 0 := hmP
    rw [hm0, zero_mul, zero_mul]
    exact IdealIntegralClosure.mem_integralClosure_of_mem J J.zero_mem
  · rw [IntegralClosurePowers.mem_integralClosureSet_iff]
    refine ⟨n + 1, fun k => e k * m ^ k, fun k => Ideal.mul_mem_right _ _ (heJ k), ?_⟩
    have hsum : (m * T * y) ^ (n + 1) +
        ∑ i ∈ Finset.range (n + 1), e (n + 1 - i) * m ^ (n + 1 - i) * (m * T * y) ^ i =
        m ^ n * (m * P) := by
      rw [hP, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hkey : m ^ (n + 1 - i) * m ^ i = m ^ n * m := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        linear_combination (e (n + 1 - i) * (T * y) ^ i) * hkey
    show (m * T * y) ^ (n + 1) +
        ∑ i ∈ Finset.range (n + 1), e (n + 1 - i) * m ^ (n + 1 - i) * (m * T * y) ^ i = 0
    rw [hsum, hmP, mul_zero]

theorem integralClosureIdeal_localization (M : Submonoid A) [IsLocalization M B] (J : Ideal A) :
    (Ideal.span (algebraMap A B '' integralClosureSet J) : Set B) = {x | x ∈ integralClosureSet (J.map (algebraMap A B))} := by
  ext x
  constructor
  · intro hx
    have hle : Ideal.span (algebraMap A B '' integralClosureSet J) ≤
        IntegralClosurePowers.integralClosureIdeal (J.map (algebraMap A B)) := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, ← mem_integralClosureSet_iff_mem_ideal]
      exact IdealIntegralClosure.map_mem_integralClosure_map _ J ha
    exact (mem_integralClosureSet_iff_mem_ideal _ _).2 (hle hx)
  · intro hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    have hx' : IsLocalization.mk' B a s ∈ integralClosureSet (J.map (algebraMap A B)) := hx
    have ha : algebraMap A B a ∈ integralClosureSet (J.map (algebraMap A B)) := by
      rw [← IsLocalization.mk'_spec B a s, mem_integralClosureSet_iff_mem_ideal]
      exact Ideal.mul_mem_right _ _ ((mem_integralClosureSet_iff_mem_ideal _ _).1 hx')
    obtain ⟨m, hm, hma⟩ := exists_mul_mem_integralClosureSet_of_map M J a ha
    have hmk : IsLocalization.mk' B a s =
        IsLocalization.mk' B (m * a) (⟨m * s, M.mul_mem hm s.2⟩ : M) := by
      rw [IsLocalization.mk'_eq_iff_eq]
      show algebraMap A B (m * (s : A) * a) = algebraMap A B ((s : A) * (m * a))
      ring_nf
    show IsLocalization.mk' B a s ∈ Ideal.span (algebraMap A B '' integralClosureSet J)
    rw [hmk, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, hma, rfl⟩)

theorem exists_nonZeroDivisor_dvd [IsNoetherianRing A] [IsReduced A] (M : Submonoid A) [IsLocalization M B] (t₀ : A)
    (ht : algebraMap A B t₀ ∈ B⁰) : ∃ δ ∈ A⁰, ∃ b : B, algebraMap A B t₀ * b = algebraMap A B δ := by
  classical
  have hfin := minimalPrimes.finite_of_isNoetherianRing A
  obtain ⟨F, hF⟩ : ∃ F : Finset (Ideal A), F = hfin.toFinset := ⟨_, rfl⟩
  have hmemF : ∀ p, p ∈ F ↔ p ∈ minimalPrimes A := fun p => by rw [hF, Set.Finite.mem_toFinset]
  have hprime : ∀ p ∈ F, p.IsPrime := fun p hp => IsMinimalPrime.isPrime ((hmemF p).1 hp)
  have hnil : ∀ x : A, (∀ p ∈ F, x ∈ p) → x = 0 := by
    intro x hx
    have hx' : x ∈ sInf ((⊥ : Ideal A).minimalPrimes) :=
      Ideal.mem_sInf.2 (fun p hp => hx p ((hmemF p).2 hp))
    rw [Ideal.sInf_minimalPrimes] at hx'
    obtain ⟨n, hn⟩ := hx'
    exact IsNilpotent.eq_zero ⟨n, (Ideal.mem_bot).1 hn⟩
  obtain ⟨FQ, hFQ⟩ : ∃ FQ : Finset (Ideal A), FQ = F.filter (fun Q => ∃ m ∈ M, m ∈ Q) := ⟨_, rfl⟩
  obtain ⟨FP, hFP⟩ : ∃ FP : Finset (Ideal A), FP = F.filter (fun Q => ¬ ∃ m ∈ M, m ∈ Q) := ⟨_, rfl⟩
  have hmemFQ : ∀ Q, Q ∈ FQ ↔ Q ∈ F ∧ ∃ m ∈ M, m ∈ Q := fun Q => by rw [hFQ, Finset.mem_filter]
  have hmemFP : ∀ Q, Q ∈ FP ↔ Q ∈ F ∧ ¬ ∃ m ∈ M, m ∈ Q := fun Q => by rw [hFP, Finset.mem_filter]
  obtain ⟨g, hg⟩ : ∃ g : Ideal A → A,
      g = fun Q => if h : ∃ m ∈ M, m ∈ Q then h.choose else 1 := ⟨_, rfl⟩
  have hgM : ∀ Q, g Q ∈ M := by
    intro Q
    rw [hg]
    dsimp only
    split_ifs with h
    · exact h.choose_spec.1
    · exact M.one_mem
  have hgQ : ∀ Q ∈ FQ, g Q ∈ Q := by
    intro Q hQ
    have h := ((hmemFQ Q).1 hQ).2
    rw [hg]
    dsimp only
    rw [dif_pos h]
    exact h.choose_spec.2
  obtain ⟨s, hs⟩ : ∃ s : A, s = ∏ Q ∈ FQ, g Q := ⟨_, rfl⟩
  have hsM : s ∈ M := hs ▸ Submonoid.prod_mem _ (fun Q _ => hgM Q)
  have hsQ : ∀ Q ∈ FQ, s ∈ Q := by
    intro Q hQ
    rw [hs, ← Finset.mul_prod_erase _ _ hQ]
    exact Ideal.mul_mem_right _ _ (hgQ Q hQ)
  have hnot : ¬ ((FP.inf id : Ideal A) : Set A) ⊆ ⋃ Q ∈ (FQ : Set (Ideal A)), ((id Q : Ideal A) : Set A) := by
    rw [Ideal.subset_union_prime (s := FQ) (f := id) ⊥ ⊥ (fun Q hQ _ _ => hprime Q ((hmemFQ Q).1 hQ).1)]
    rintro ⟨Q, hQ, hle⟩
    obtain ⟨hQF, m, hmM, hmQ⟩ := (hmemFQ Q).1 hQ
    obtain ⟨P, hP, hPQ⟩ := ((hprime Q hQF).inf_le').1 hle
    obtain ⟨hPF, hPM⟩ := (hmemFP P).1 hP
    have hQmin : IsMinimalPrime Q := (hmemF Q).1 hQF
    have hQP : Q ≤ P := hQmin.2 ⟨hprime P hPF, bot_le⟩ hPQ
    exact hPM ⟨m, hmM, hQP hmQ⟩
  obtain ⟨e, heI, heQ⟩ := Set.not_subset.1 hnot
  have heP : ∀ P ∈ FP, e ∈ P := fun P hP => Finset.inf_le (f := id) hP heI
  have heQ' : ∀ Q ∈ FQ, e ∉ Q := fun Q hQ h => heQ (Set.mem_iUnion₂.2 ⟨Q, hQ, h⟩)
  have hse : s * e = 0 := by
    apply hnil
    intro p hp
    by_cases h : ∃ m ∈ M, m ∈ p
    · exact Ideal.mul_mem_right _ _ (hsQ p ((hmemFQ p).2 ⟨hp, h⟩))
    · exact Ideal.mul_mem_left _ _ (heP p ((hmemFP p).2 ⟨hp, h⟩))
  have hfe : algebraMap A B e = 0 := (IsLocalization.map_eq_zero_iff M B e).2 ⟨⟨s, hsM⟩, hse⟩
  have hright : ∀ y : A, y * (t₀ * s + e) = 0 → y = 0 := by
    intro y hy
    have h1 : algebraMap A B (y * s) * algebraMap A B t₀ = 0 := by
      have h := congrArg (algebraMap A B) hy
      rw [map_mul, map_add, map_mul, hfe, add_zero, map_zero] at h
      rw [map_mul]
      linear_combination h
    have h2 : algebraMap A B (y * s) = 0 := (mem_nonZeroDivisors_iff.1 ht).2 _ h1
    obtain ⟨⟨m, hm⟩, hmy⟩ := (IsLocalization.map_eq_zero_iff M B _).1 h2
    apply hnil
    intro p hp
    have hpp := hprime p hp
    by_cases h : ∃ m ∈ M, m ∈ p
    · have hQ : p ∈ FQ := (hmemFQ p).2 ⟨hp, h⟩
      have hyδ : y * (t₀ * s + e) ∈ p := hy ▸ p.zero_mem
      rcases hpp.mem_or_mem hyδ with h' | h'
      · exact h'
      · exfalso
        apply heQ' p hQ
        have h3 := p.sub_mem h' (Ideal.mul_mem_left _ t₀ (hsQ p hQ))
        simpa using h3
    · have h4 : m * (y * s) ∈ p := hmy ▸ p.zero_mem
      rcases hpp.mem_or_mem h4 with h' | h'
      · exact absurd ⟨m, hm, h'⟩ h
      · rcases hpp.mem_or_mem h' with h'' | h''
        · exact h''
        · exact absurd ⟨s, hsM, h''⟩ h
  refine ⟨t₀ * s + e, ?_, algebraMap A B s, ?_⟩
  · refine mem_nonZeroDivisors_iff.2 ⟨fun y hy => hright y (by rw [mul_comm]; exact hy), hright⟩
  · rw [map_add, map_mul, hfe, add_zero]

end

def IsEssentiallySmooth {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (g : A →+* C) (h : C →+* B) (M : Submonoid C),
    g.Smooth ∧ (letI := h.toAlgebra; IsLocalization M B) ∧ h.comp g = f

end Desingularization.FunctorialResolution.IntegralClosureOfIdeals
