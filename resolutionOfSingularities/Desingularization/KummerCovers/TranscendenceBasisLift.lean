import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

open MvPolynomial IsLocalRing

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem exists_transcendence_lift {O B : Type u} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B]
    [Algebra.FiniteType O B] (𝔭 : Ideal B) [𝔭.IsPrime] (h𝔪 : maximalIdeal O ≤ 𝔭.comap (algebraMap O B)) :
    ∃ (e : ℕ) (z : Fin e → B),
      (∀ p : MvPolynomial (Fin e) O, aeval z p ∈ 𝔭 → ∀ c, p.coeff c ∈ maximalIdeal O) ∧
      (∀ b : B, ∃ (n : ℕ) (c : Fin (n + 1) → MvPolynomial (Fin e) O), aeval z (c (Fin.last n)) ∉ 𝔭 ∧
        ∑ k, aeval z (c k) * b ^ (k : ℕ) ∈ 𝔭) := by
  classical
  let k := O ⧸ maximalIdeal O
  let A := B ⧸ 𝔭
  letI : Field k := Ideal.Quotient.field (maximalIdeal O)
  letI : Algebra k A := Ideal.Quotient.algebraQuotientOfLEComap h𝔪
  have hkA : ∀ o : O, algebraMap k A (Ideal.Quotient.mk _ o) = Ideal.Quotient.mk 𝔭 (algebraMap O B o) :=
    fun o => rfl
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).2 (RingHom.injective _)
  obtain ⟨s, hsfin, hs⟩ := Subalgebra.fg_def.1 (Algebra.FiniteType.out (R := O) (A := B))
  let S : Set A := Ideal.Quotient.mk 𝔭 '' s
  have : IsScalarTower O k A := IsScalarTower.of_algebraMap_eq fun o => (hkA o).symm
  have hS : Algebra.adjoin k S = ⊤ := by
    refine eq_top_iff.2 fun a _ha => ?_
    clear _ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hb : b ∈ Algebra.adjoin O s := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap o =>
      rw [← hkA]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have : Algebra.IsAlgebraic (Algebra.adjoin k S) A := by
    constructor
    intro a
    refine ⟨Polynomial.X - Polynomial.C ⟨a, hS ▸ Algebra.mem_top⟩, Polynomial.X_sub_C_ne_zero _, ?_⟩
    simp
  obtain ⟨t, htS, ht⟩ := exists_isTranscendenceBasis_subset (R := k) S
  have htfin : t.Finite := (hsfin.image _).subset htS
  have : Finite t := htfin.to_subtype
  let eq := Finite.equivFin t
  let zbar : Fin (Nat.card t) → A := fun i => (eq.symm i : A)
  have hind' : AlgebraicIndependent k zbar := ht.1.comp _ eq.symm.injective
  have hrange : Set.range zbar = Set.range (Subtype.val : t → A) := by
    ext a; constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨eq j, ?_⟩
      show ((eq.symm (eq j) : t) : A) = j
      rw [Equiv.symm_apply_apply]
  choose z hz using fun i => Ideal.Quotient.mk_surjective (zbar i)
  have hmk : ∀ p : MvPolynomial (Fin (Nat.card t)) O, Ideal.Quotient.mk 𝔭 (aeval z p) =
      aeval zbar (p.map (Ideal.Quotient.mk (maximalIdeal O))) := fun p => by
    rw [aeval_def, aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    have h1 : (Ideal.Quotient.mk 𝔭).comp (algebraMap O B) =
        (algebraMap k A).comp (Ideal.Quotient.mk (maximalIdeal O)) := RingHom.ext fun o => (hkA o).symm
    have h2 : (Ideal.Quotient.mk 𝔭) ∘ z = zbar := funext hz
    rw [h1, h2]
  refine ⟨Nat.card t, z, fun p hp c => ?_, fun b => ?_⟩
  · have h0 : aeval zbar (p.map (Ideal.Quotient.mk (maximalIdeal O))) = 0 := by
      rw [← hmk]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp
    have h1 : p.map (Ideal.Quotient.mk (maximalIdeal O)) = 0 :=
      (algebraicIndependent_iff_injective_aeval.1 hind') (h0.trans (map_zero _).symm)
    have := congrArg (MvPolynomial.coeff c) h1
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · have halgT := ht.isAlgebraic
    rw [← hrange] at halgT
    obtain ⟨q, hq0, hqb⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range zbar))
      (Ideal.Quotient.mk 𝔭 b))
    have hcoef : ∀ j, ∃ Q : MvPolynomial (Fin (Nat.card t)) O,
        aeval zbar (Q.map (Ideal.Quotient.mk (maximalIdeal O))) = (q.coeff j : A) := fun j => by
      have hmem : (q.coeff j : A) ∈ (MvPolynomial.aeval (R := k) zbar).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval k zbar]; exact (q.coeff j).2
      obtain ⟨P, hP⟩ := hmem
      obtain ⟨Q, hQ⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective P
      exact ⟨Q, by rw [hQ]; exact hP⟩
    choose Q hQ using hcoef
    refine ⟨q.natDegree, fun j => Q j, ?_, ?_⟩
    · intro hin
      have h0 : Ideal.Quotient.mk 𝔭 (aeval z (Q (Fin.last q.natDegree : ℕ))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 hin
      rw [hmk, hQ, Fin.val_last] at h0
      have : q.leadingCoeff = 0 := Subtype.ext h0
      exact hq0 (Polynomial.leadingCoeff_eq_zero.1 this)
    · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have : ∑ j : Fin (q.natDegree + 1), Ideal.Quotient.mk 𝔭 (aeval z (Q j) * b ^ (j : ℕ)) =
          Polynomial.aeval (Ideal.Quotient.mk 𝔭 b) q := by
        rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hmk, hQ, map_pow, Subalgebra.smul_def, smul_eq_mul]
      rw [this, hqb]

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
