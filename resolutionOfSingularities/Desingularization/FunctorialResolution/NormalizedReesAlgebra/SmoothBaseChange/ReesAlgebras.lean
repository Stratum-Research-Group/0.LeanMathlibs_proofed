import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.MonomialCoefficients
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ReesAlgebras
universe u

open Polynomial

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra (N : Submodule A K) : Subalgebra A K[X] where
  carrier := {p | ∀ i, p.coeff i ∈ N ^ i}
  mul_mem' {p q} hp hq i := by
    rw [Set.mem_setOf_eq] at hp hq
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, pow_add]
    exact Submodule.mul_mem_mul (hp _) (hq _)
  add_mem' {p q} hp hq i := by
    rw [Set.mem_setOf_eq] at hp hq
    rw [coeff_add]; exact add_mem (hp i) (hq i)
  algebraMap_mem' a i := by
    rw [Polynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · subst h; rw [pow_zero]; exact Submodule.algebraMap_mem a
    · exact zero_mem _

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_reesAlgebra {N : Submodule A K} {p : K[X]} : p ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N ↔ ∀ i, p.coeff i ∈ N ^ i := Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.monomial_mem_reesAlgebra {N : Submodule A K} {i : ℕ} {x : K} : monomial i x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N ↔ x ∈ N ^ i := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_reesAlgebra]
  constructor
  · intro h; simpa using h i
  · intro h j
    rw [Polynomial.coeff_monomial_apply]
    split_ifs with hij
    · subst hij; exact h
    · exact zero_mem _

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.integralOverSubmodule_iff_isIntegral_monomial (N : Submodule A K) (x : K) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x ↔ IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) (monomial 1 x : K[X]) := by
  constructor
  · rintro ⟨n, a, ha, h⟩
    let c : ℕ → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N := fun i => ⟨monomial i (a i), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.monomial_mem_reesAlgebra.2 (ha i)⟩
    have hcv : ∀ i, algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) K[X] (c i) = monomial i (a i) := fun i => rfl
    refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isIntegral_of_monic_equation c (n := n) ?_
    have h2 : ∀ i ∈ Finset.range (n + 1),
        algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) K[X] (c (i + 1)) * (monomial 1 x) ^ (n - i) =
          monomial (n + 1) (a (i + 1) * x ^ (n - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hcv, monomial_pow, one_mul, monomial_mul_monomial, show i + 1 + (n - i) = n + 1 by omega]
    rw [Finset.sum_congr rfl h2, monomial_pow, one_mul, ← map_sum, ← map_add, h, map_zero]
  · rintro ⟨p, hp, hpe⟩
    set M := p.natDegree with hM
    have hco := congrArg (fun f : K[X] => f.coeff M) hpe
    simp only [eval₂_eq_sum_range, finsetSum_coeff, Polynomial.coeff_zero] at hco
    have hterm : ∀ i ∈ Finset.range (M + 1),
        (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) K[X] (p.coeff i) * (monomial 1 x) ^ i).coeff M =
          ((p.coeff i : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) : K[X]).coeff (M - i) * x ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [monomial_pow, one_mul]
      conv_lhs => rw [show M = M - i + i by omega]
      rw [coeff_mul_monomial]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, show M - M = 0 by omega] at hco
    have hlead : ((p.coeff M : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) : K[X]) = 1 := by
      rw [hM, coeff_natDegree, hp.leadingCoeff]; rfl
    rw [hlead, Polynomial.coeff_one_zero, one_mul] at hco
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, Finset.sum_range_zero, zero_add, pow_zero] at hco
      have := subsingleton_of_zero_eq_one hco.symm
      exact ⟨0, fun _ => 0, fun _ => zero_mem _, Subsingleton.elim _ _⟩
    · obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      refine ⟨m, fun i => ((p.coeff (M - i) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) : K[X]).coeff i,
        fun i => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_reesAlgebra.1 (p.coeff (M - i)).2 i, ?_⟩
      rw [hm] at hco
      rw [← hco, add_comm (x ^ (m + 1))]
      congr 1
      rw [← Finset.sum_range_reflect (fun j => ((p.coeff j : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) : K[X]).coeff (m + 1 - j) * x ^ j) (m + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      dsimp only
      have e1 : m + 1 - 1 - i = m - i := by omega
      have e2 : m + 1 - (i + 1) = m - i := by omega
      have e3 : m + 1 - (m - i) = i + 1 := by omega
      simp only [hm, e1, e2, e3]

attribute [local instance] Polynomial.algebra in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.isIntegral_monomial_coeff (N : Submodule A K) {c : K[X]} (hc : IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) c) (n : ℕ) :
    IsIntegral (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) (monomial n (c.coeff n)) := by
  have h : IsIntegral (Polynomial (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N)) (_root_.Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.coeffMonomialEmbedding K c) := by
    refine _root_.Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.isIntegral_of_map_mem_range (_root_.Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.coeffMonomialEmbedding K) (fun r => ?_) hc
    have hl : _root_.Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.coeffMonomialEmbedding K (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) K[X] r) ∈
        lifts (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.reesAlgebra N) K[X]) := by
      rw [lifts_iff_coeff_lifts]
      intro k
      rw [_root_.Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.coeffMonomialEmbedding_coeff]
      exact ⟨⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.monomial_mem_reesAlgebra.2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_reesAlgebra.1 r.2 k)⟩, rfl⟩
    obtain ⟨q, hq⟩ := (mem_lifts _).mp hl
    exact ⟨q, hq⟩
  have := (Polynomial.isIntegral_iff_isIntegral_coeff.mp h) n
  rwa [_root_.Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.coeffMonomialEmbedding_coeff] at this

end

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.isIntegral_of_isIntegral_injective_map {S T U R' : Type*} [CommRing S] [CommRing T] [CommRing U] [CommRing R']
    [Algebra S T] [Algebra R' U] (Θ : T →+* U) (hΘ : Function.Injective Θ)
    (h : ∀ r : R', algebraMap R' U r ∈ (Θ.comp (algebraMap S T)).range) {w : T}
    (hw : IsIntegral R' (Θ w)) : IsIntegral S w := by
  obtain ⟨p, hp, he⟩ := hw
  have hl : p.map (algebraMap R' U) ∈ Polynomial.lifts (Θ.comp (algebraMap S T)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨t, ht⟩ := h (p.coeff n)
    exact ⟨t, ht⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hp.map _)
  refine ⟨q, hqm, hΘ ?_⟩
  rw [map_zero, Polynomial.hom_eval₂, ← Polynomial.eval_map, hq, Polynomial.eval_map, he]

section

variable {R L : Type u} [CommRing R] [CommRing L] [Algebra R L]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mul_le_toSubmodule (S : Subalgebra R L) {N₁ N₂ : Submodule R L} (h₁ : N₁ ≤ Subalgebra.toSubmodule S)
    (h₂ : N₂ ≤ Subalgebra.toSubmodule S) : N₁ * N₂ ≤ Subalgebra.toSubmodule S :=
  Submodule.mul_le.2 fun _ ha _ hb => S.mul_mem (h₁ ha) (h₂ hb)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.pow_le_toSubmodule (S : Subalgebra R L) {N : Submodule R L} (h : N ≤ Subalgebra.toSubmodule S) :
    ∀ i : ℕ, N ^ i ≤ Subalgebra.toSubmodule S
  | 0 => by rw [pow_zero]; exact Submodule.one_le.2 S.one_mem
  | i + 1 => by rw [pow_succ]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mul_le_toSubmodule S (pow_le_toSubmodule S h i) h

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.isIntegral_of_integralOverSubmodule {P : Type u} [CommRing P] [Algebra R P] [Algebra P L] [IsScalarTower R P L]
    {N : Submodule R L} (hN : N ≤ Subalgebra.toSubmodule (IsScalarTower.toAlgHom R P L).range) {y : L}
    (hy : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N y) : IsIntegral P y := by
  obtain ⟨n, a, ha, h⟩ := hy
  have hc : ∀ i, ∃ c : P, algebraMap P L c = a i := fun i => by
    obtain ⟨c, hc⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.pow_le_toSubmodule _ hN i (ha i)
    exact ⟨c, hc⟩
  choose c hc using hc
  refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isIntegral_of_monic_equation c (n := n) ?_
  simp only [hc]
  exact h

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ReesAlgebras
