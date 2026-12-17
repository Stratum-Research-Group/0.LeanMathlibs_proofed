import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonicRoots
universe u

section

open Polynomial

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

section

variable (ι : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
  (hC : ∀ a : A, ι (AddMonoidAlgebra.single 0 (algebraMap A _ a)) =
    algebraMap (MvPolynomial (Fin r) A) _ (MvPolynomial.C a))
  (hU : ∀ D, ι (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := FractionRing A) D) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D = 1)
include hC hU

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.mem_range_of_monic_eval_eq_zero (p : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)[X]) (hp : p.Monic) (hco : ∀ i, p.coeff i ∈ Set.range ι) (y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (hy : p.eval y = 0) : y ∈ Set.range ι := by
  letI : Algebra (MvPolynomial (Fin r) (FractionRing A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι).toAlgebra
  haveI := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.isFractionRing_polynomialEmbedding ι hC hU
  let b : ℕ → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r := fun i => Classical.choose (hco i)
  have hb : ∀ i, ι (b i) = p.coeff i := fun i => Classical.choose_spec (hco i)
  let Nf : ℕ → ℕ := fun i => Classical.choose (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.exists_mul_inverseDiagonalMonomial_mem_range (b i))
  have hNf : ∀ i M, Nf i ≤ M → b i * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial _ r M ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent _ r).range :=
    fun i => Classical.choose_spec (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.exists_mul_inverseDiagonalMonomial_mem_range (b i))
  let N : ℕ := (Finset.range (p.natDegree + 1)).sup Nf
  let t : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := ι (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial _ r N)
  have ht : t ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι) := by
    refine (RingHom.mem_range.1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inverseDiagonalMonomial_mem_range (K := FractionRing A) (r := r) N)).elim fun s hs => ⟨s, ?_⟩
    show ι (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent _ r s) = t
    rw [hs]
  have hbt : ∀ i, i ≤ p.natDegree → p.coeff i * t ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι) := fun i hi => by
    have hle : Nf i ≤ N := Finset.le_sup (f := Nf) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    refine (RingHom.mem_range.1 (hNf i N hle)).elim fun s hs => ⟨s, ?_⟩
    show ι (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent _ r s) = p.coeff i * t
    rw [hs, map_mul, hb]
  have hrange : ∀ z w, z ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι) → w ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι) → z * w ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι) :=
    fun z w hz hw => hz.elim fun a ha => hw.elim fun c hc => ⟨a * c, by rw [map_mul, ha, hc]⟩
  have hpow : ∀ k : ℕ, t ^ k ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι) := fun k => by
    induction k with
    | zero => exact ⟨1, by rw [pow_zero, map_one]⟩
    | succ k ih => rw [pow_succ]; exact hrange _ _ ih ht
  have hq : ∀ i, (p.scaleRoots t).coeff i ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι) := fun i => by
    rw [coeff_scaleRoots]
    by_cases hi : i < p.natDegree
    · refine (Nat.exists_eq_add_of_lt hi).elim fun k hk => ?_
      have he : p.natDegree - i = k + 1 := by omega
      rw [he, pow_succ', ← mul_assoc]
      exact hrange _ _ (hbt i hi.le) (hpow k)
    · have he : p.natDegree - i = 0 := by omega
      rw [he, pow_zero, mul_one]
      rcases (not_lt.1 hi).eq_or_lt with h | h
      · rw [← h, hp.coeff_natDegree]; exact ⟨1, map_one _⟩
      · rw [coeff_eq_zero_of_natDegree_lt h]; exact ⟨0, map_zero _⟩
  have hqm : (p.scaleRoots t).Monic := by
    rw [Monic, leadingCoeff, natDegree_scaleRoots, coeff_scaleRoots_natDegree]
    exact hp
  have hlift : p.scaleRoots t ∈ lifts (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι) := (lifts_iff_coeff_lifts _).2 hq
  have hint : IsIntegral (MvPolynomial (Fin r) (FractionRing A)) (t * y) := by
    refine (lifts_and_natDegree_eq_and_monic hlift hqm).elim fun q hq' => ⟨q, hq'.2.2, ?_⟩
    rw [← eval_map]
    change eval (t * y) (q.map (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι)) = 0
    rw [hq'.1]
    exact scaleRoots_eval₂_eq_zero (RingHom.id _) hy
  refine (IsIntegrallyClosed.isIntegral_iff.1 hint).elim fun s hs => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.diagonalMonomial _ r N * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.inversePolynomialToLaurent _ r s, ?_⟩
  rw [map_mul]
  change ι (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.diagonalMonomial _ r N) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι s = y
  change _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.polynomialEmbedding ι s = t * y at hs
  rw [hs, ← mul_assoc, ← map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.diagonalMonomial_mul_inverseDiagonalMonomial, map_one, one_mul]

end

end

end Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonicRoots
