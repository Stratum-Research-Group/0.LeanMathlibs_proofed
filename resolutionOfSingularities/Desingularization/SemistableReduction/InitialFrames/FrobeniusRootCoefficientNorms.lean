import Desingularization.SemistableReduction.InitialFrames.FrobeniusRootBasisExpansion
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

omit [IsUltrametricDist Q] [PerfectRing Q p] in
lemma sum_mul_pow_eq_sum_monomial_mul_sum_pow {d : ℕ} (b : Fin d → Q) (z : Fin n → Q) (A : Fin d → (Fin n → Fin (p ^ e)) → Q)
    (hb : ∀ i, b i ^ p ^ e = ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval z K * A i K ^ p ^ e) (c' : Fin d → Q) :
    (∑ i, c' i * b i) ^ p ^ e = ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval z K * (∑ i, c' i * A i K) ^ p ^ e := by
  rw [sum_pow_char_pow]
  simp_rw [mul_pow, hb, sum_pow_char_pow, Finset.mul_sum, mul_pow]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun i _ => by ring

include hc in
theorem norm_coeff_le_norm_sum_mul_frobeniusRootRingHom [IsAlgClosed P] (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (N : Subfield Q)
    (hξN : ∀ f, ξ f ∈ N) (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN) (hzX : ∀ m, (zN m : Q) = ξ (boundedX hO m))
    {d : ℕ} (bas : Fin d → O) (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1)
    (hort : ∀ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) →
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (a i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst c (a i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)))
    (cN : Fin d → Q) (hcN : ∀ i, cN i ∈ N) (i : Fin d) :
    ‖cN i‖ ≤ ‖∑ i', cN i' * frobeniusRootRingHom hO hc e hroot ξ (bas i')‖ := by
  have hq : p ^ e ≠ 0 := (pow_pos hp.out.pos _).ne'
  obtain ⟨h, hh1, hbq⟩ := exists_frobeniusRootRingHom_basis_pow_eq_sum_monomial hO hc e hroot ξ hξ bas hint
  set z : Fin n → Q := fun m => ξ (boundedX hO m) with hzdef
  have hz1 : ∀ m, ‖z m‖ ≤ 1 := fun m => by
    rw [hzdef]; simp only; rw [← hzX]; exact (hz.2 0 (fun _ => 0)).2 m
  have hmono : ∀ K : Fin n → Fin (p ^ e), ‖Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval z K‖ ≤ 1 := fun K => by
    unfold Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval; rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz1 m)
  let A : Fin d → (Fin n → Fin (p ^ e)) → Q := fun i K => ξ (h i K)
  let b : Fin d → Q := fun i => frobeniusRootRingHom hO hc e hroot ξ (bas i)
  have hy := sum_mul_pow_eq_sum_monomial_mul_sum_pow e b z A hbq
  have hii : ∀ c' : Fin d → Q, (∀ i, c' i ∈ N) → ∀ K, ‖∑ i, c' i * A i K‖ ≤ ‖∑ i, c' i * b i‖ := by
    intro c' hc' K
    have hℓ : ∀ K, ∑ i, c' i * A i K ∈ N := fun K => N.sum_mem fun i _ => N.mul_mem (hc' i) (hξN _)
    have h1 := norm_pow_le_norm_sum_monomial_mul_pow_prime_pow N zN hz e _ hℓ K
    have hzz : (fun m => (zN m : Q)) = z := funext fun m => hzX m
    rw [hzz, ← hy, norm_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq).1 h1
  have hiii : ∀ c' : Fin d → Q, (∀ i, c' i ∈ ξ.range) → ∀ i, ∃ K, ‖c' i‖ ≤ ‖∑ i', c' i' * A i' K‖ := by
    intro c' hc' i
    choose f hf using hc'
    have hy1 : ‖c' i‖ ≤ ‖∑ i, c' i * b i‖ := by
      have h2 := hort (fun i => (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (fun i => (hO _).1 (f i).2) i
      have h3 : (∑ i', c' i' * b i') = frobeniusRootRingHom hO hc e hroot ξ (∑ i', boundedSubst hO hc (f i') * bas i') := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [map_mul, frobeniusRootRingHom_of_eq_subst hO hc e hroot ξ (f i') (boundedSubst hO hc (f i')) rfl, hf]
      rw [← hf i, hξ, h3, norm_frobeniusRootRingHom hO hc e hroot ξ hξ]
      convert h2 using 2
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    obtain ⟨K, -, hK⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.univ_nonempty (α := Fin n → Fin (p ^ e)))
      (fun K => Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval z K * (∑ i, c' i * A i K) ^ p ^ e)
    refine ⟨K, hy1.trans ?_⟩
    rw [← hy, norm_pow, norm_mul, norm_pow] at hK
    have h4 : ‖∑ i, c' i * b i‖ ^ p ^ e ≤ ‖∑ i, c' i * A i K‖ ^ p ^ e :=
      hK.trans (mul_le_of_le_one_left (by positivity) (hmono K))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq).1 h4
  obtain ⟨K, hK⟩ := elim ξ.range d A (fun i K => ⟨h i K, rfl⟩) (fun i K => hh1 i K) hiii cN i
  exact hK.trans (hii cN hcN K)

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
