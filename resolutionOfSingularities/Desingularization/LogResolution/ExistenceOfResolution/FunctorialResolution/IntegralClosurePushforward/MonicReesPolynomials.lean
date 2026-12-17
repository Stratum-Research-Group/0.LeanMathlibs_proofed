import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.RatioIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.MonicReesPolynomials
open Polynomial

universe u

section

variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_monic_rees_polynomial (J : Ideal A) (x : A) (n : ℕ) (c : ℕ → A) (hc : ∀ i, c i ∈ J ^ i) :
    ∃ P : (reesAlgebra J)[X], P.Monic ∧ P.eval₂ (algebraMap (reesAlgebra J) A[X]) (monomial 1 x) =
      monomial n (x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i) := by
  let b : Fin n → reesAlgebra J := fun i =>
    ⟨monomial (n - i) (c (n - i)), reesAlgebra.monomial_mem.2 (hc _)⟩
  refine ⟨X ^ n + ∑ i : Fin n, Polynomial.C (b i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
  rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
  have e : ∀ i : Fin n, algebraMap (reesAlgebra J) A[X] (b i) * monomial 1 x ^ (i : ℕ)
      = monomial n (c (n - i) * x ^ (i : ℕ)) := by
    intro i
    show monomial (n - i) (c (n - i)) * monomial 1 x ^ (i : ℕ) = _
    rw [monomial_pow, one_mul, monomial_mul_monomial, Nat.sub_add_cancel i.2.le]
  simp only [e]
  rw [monomial_pow, one_mul, ← map_sum, ← map_add,
    Fin.sum_univ_eq_sum_range (fun i => c (n - i) * x ^ i) n]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_prime_not_integralOverIdeal_quotient (J : Ideal A) {x : A} (hx : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal J x) :
    ∃ p : Ideal A, p.IsPrime ∧ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (J.map (Ideal.Quotient.mk p)) (Ideal.Quotient.mk p x) := by
  let y : A[X] := monomial 1 x
  let Sm : Submonoid A[X] :=
    { carrier := {z | ∃ P : (reesAlgebra J)[X], P.Monic ∧ P.eval₂ (algebraMap (reesAlgebra J) A[X]) y = z}
      one_mem' := ⟨1, monic_one, eval₂_one _ _⟩
      mul_mem' := by
        rintro a b ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P * Q, hP.mul hQ, eval₂_mul _ _⟩ }
  have hdis : Disjoint ((⊥ : Ideal A[X]) : Set A[X]) Sm := by
    rw [Set.disjoint_left]
    rintro z hz ⟨P, hP, hPz⟩
    have hz0 : z = 0 := hz
    apply hx
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_idealIntegralClosure_iff]
    exact ⟨P, hP, hPz.trans hz0⟩
  obtain ⟨𝔓, h𝔓, -, hd⟩ := Ideal.exists_le_prime_disjoint ⊥ Sm hdis
  refine ⟨𝔓.comap Polynomial.C, Ideal.comap_isPrime Polynomial.C 𝔓, ?_⟩
  rintro ⟨n, cb, hcb, he⟩
  have hlift : ∀ i, ∃ a ∈ J ^ i, Ideal.Quotient.mk (𝔓.comap Polynomial.C) a = cb i := by
    intro i
    have := hcb i
    rw [← Ideal.map_pow] at this
    exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 this
  choose c hcJ hce using hlift
  obtain ⟨P, hP, hPe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_monic_rees_polynomial J x n c hcJ
  set e := x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i with he_def
  have hep : e ∈ 𝔓.comap Polynomial.C := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, he_def, map_add, map_sum, map_pow]
    simp only [map_mul, map_pow, hce]
    exact he
  have hmem : monomial n e ∈ 𝔓 := by
    rw [← C_mul_X_pow_eq_monomial]
    exact 𝔓.mul_mem_right _ hep
  exact Set.disjoint_left.1 hd hmem ⟨P, hP, hPe⟩

set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_valuation_of_not_integralOverIdeal (J : Ideal A) {x : A} (hx : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal J x) :
    ∃ (p : Ideal A) (_ : p.IsPrime) (V : ValuationSubring (FractionRing (A ⧸ p))) (φ : A →+* V),
      (∀ a, (φ a : FractionRing (A ⧸ p)) = algebraMap (A ⧸ p) _ (Ideal.Quotient.mk p a)) ∧
      φ x ∉ J.map φ := by
  obtain ⟨p, hp, hx'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_prime_not_integralOverIdeal_quotient J hx
  obtain ⟨V, hAV, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_valuation_of_not_integral_domain (J.map (Ideal.Quotient.mk p)) hx'
  set ι : A →+* FractionRing (A ⧸ p) := (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p)
  let φ : A →+* V := ι.codRestrict V.toSubring (fun a => hAV _)
  refine ⟨p, hp, V, φ, fun a => rfl, ?_⟩
  have hlt' : ∀ j ∈ J, V.valuation (ι j) < V.valuation (ι x) := fun j hj =>
    hlt _ (Ideal.mem_map_of_mem _ hj)
  have hy0 : V.valuation (ι x) ≠ 0 := by
    have := hlt' 0 J.zero_mem
    rw [map_zero, map_zero] at this
    exact (ne_of_lt this).symm
  let T : Ideal V :=
    { carrier := {z | V.valuation (z : FractionRing (A ⧸ p)) < V.valuation (ι x)}
      add_mem' := fun {a b} ha hb => by
        show V.valuation ((a : FractionRing (A ⧸ p)) + b) < _
        exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ha hb)
      zero_mem' := by
        show V.valuation ((0 : V) : FractionRing (A ⧸ p)) < _
        rw [show ((0 : V) : FractionRing (A ⧸ p)) = 0 from rfl, map_zero]; exact zero_lt_iff.2 hy0
      smul_mem' := fun c {a} ha => by
        show V.valuation (((c * a : V)) : FractionRing (A ⧸ p)) < _
        rw [show ((c * a : V) : FractionRing (A ⧸ p)) = (c : FractionRing (A ⧸ p)) * a from rfl, map_mul]
        calc V.valuation (c : FractionRing (A ⧸ p)) * V.valuation (a : FractionRing (A ⧸ p))
            ≤ 1 * V.valuation (a : FractionRing (A ⧸ p)) :=
              mul_le_mul' (V.valuation_le_one c) le_rfl
          _ = _ := one_mul _
          _ < _ := ha }
  intro hmem
  have hT : φ x ∈ T := (Ideal.span_le (I := T) (s := φ '' (J : Set A))).2
    (by rintro _ ⟨j, hj, rfl⟩; exact hlt' j hj) hmem
  exact lt_irrefl _ (show V.valuation (ι x) < V.valuation (ι x) from hT)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.MonicReesPolynomials
