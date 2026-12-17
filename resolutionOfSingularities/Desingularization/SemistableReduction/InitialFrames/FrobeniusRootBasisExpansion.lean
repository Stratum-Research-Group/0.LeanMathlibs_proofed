import Desingularization.SemistableReduction.InitialFrames.RadicialSubstitution
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

noncomputable def boundedSubst (a : O) : O := ⟨subst c (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), (hO _).2 (isBdd_subst hc ((hO a).1 a.2))⟩

include hO hc in
theorem exists_frobeniusRootRingHom_eq_sum_mul_basis {d : ℕ} (bas : Fin d → O)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (f : O) :
    ∃ a : Fin d → O, frobeniusRootRingHom hO hc e hroot ξ f = ∑ i, ξ (a i) * frobeniusRootRingHom hO hc e hroot ξ (bas i) := by
  obtain ⟨a, ha, hf⟩ := hdec f ((hO f).1 f.2)
  let a' : Fin d → O := fun i => ⟨a i, (hO _).2 (ha i)⟩
  refine ⟨a', ?_⟩
  have : f = ∑ i, boundedSubst hO hc (a' i) * bas i := by
    apply Subtype.ext
    rw [hf, AddSubmonoidClass.coe_finsetSum]
    rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, frobeniusRootRingHom_of_eq_subst hO hc e hroot ξ (a' i) (boundedSubst hO hc (a' i)) rfl]

noncomputable def boundedX (m : Fin n) : O := ⟨X m, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩

omit [IsUltrametricDist Q] [PerfectRing Q p] in
include hO in
lemma map_sumMonomialMulPow {q : ℕ} (h : (Fin n → Fin q) → O) (hF : sumMonomialMulPow q (fun K => (h K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) ∈ O) :
    ξ ⟨sumMonomialMulPow q (fun K => (h K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)), hF⟩ = ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedX hO m)) K * ξ (h K) ^ q := by
  have : (⟨sumMonomialMulPow q (fun K => (h K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)), hF⟩ : O) = ∑ K, (∏ m, boundedX hO m ^ (K m : ℕ)) * h K ^ q := by
    apply Subtype.ext
    simp [sumMonomialMulPow, monomialOfFin, boundedX, AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_finsetProd]
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, map_prod]

omit [IsUltrametricDist Q] [PerfectRing Q p] in
lemma norm_pow_le_norm_sum_monomial_mul_pow_prime_pow (N : Subfield Q) (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN) (e : ℕ)
    (ℓ : (Fin n → Fin (p ^ e)) → Q) (hℓ : ∀ K, ℓ K ∈ N) (K : Fin n → Fin (p ^ e)) :
    ‖ℓ K‖ ^ p ^ e ≤ ‖∑ K', Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => (zN m : Q)) K' * ℓ K' ^ p ^ e‖ := by
  let ℓN : (Fin n → Fin (p ^ e)) → N := fun K => ⟨ℓ K, hℓ K⟩
  let xN : N := ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval zN K * ℓN K ^ p ^ e
  have hx : (xN : Q) = ∑ K', Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => (zN m : Q)) K' * ℓ K' ^ p ^ e := by
    simp [xN, ℓN, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval]
  obtain ⟨b, hb, hbn⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.exists_eq_sum_monomialEval_mul_pow_pow hz e xN
  have hbl := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.eq_of_sum_monomialEval_mul_pow_pow_eq hz e b ℓN hb.symm
  rw [← hx]
  have h1 : ‖ℓ K‖ = ‖b K‖ := by rw [hbl]; rfl
  rw [h1]
  exact hbn K

omit [IsUltrametricDist Q] in
include hc in
theorem exists_frobeniusRootRingHom_basis_pow_eq_sum_monomial [IsAlgClosed P] (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) {d : ℕ} (bas : Fin d → O)
    (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1) :
    ∃ h : Fin d → (Fin n → Fin (p ^ e)) → O, (∀ i K, ‖ξ (h i K)‖ ≤ 1) ∧
      ∀ i, frobeniusRootRingHom hO hc e hroot ξ (bas i) ^ p ^ e =
        ∑ K, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedX hO m)) K * ξ (h i K) ^ p ^ e := by
  have hq : p ^ e ≠ 0 := (pow_pos hp.out.pos _).ne'
  have key : ∀ i, ∃ h' : (Fin n → Fin (p ^ e)) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (h' K)) ∧
      (frobeniusSubstPreimage hO e hroot (bas i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = sumMonomialMulPow (p ^ e) h' := fun i =>
    exists_sumMonomialMulPow_of_isBdd e ((hO _).1 (frobeniusSubstPreimage hO e hroot (bas i)).2)
  choose h' hb hF using key
  refine ⟨fun i K => ⟨h' i K, (hO _).2 (hb i K)⟩, fun i K => ?_, fun i => ?_⟩
  · rw [hξ]
    have h1 := supNorm_pow_le_supNorm_sumMonomialMulPow e (hb i) K
    rw [← hF i, ← supNorm_subst hc ((hO _).1 (frobeniusSubstPreimage hO e hroot (bas i)).2), ← pow_prime_pow_eq_subst_frobeniusSubstPreimage,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow ((hO _).1 (bas i).2)] at h1
    have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (h' i K) ^ p ^ e ≤ 1 :=
      h1.trans (pow_le_one₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (hint i))
    exact (pow_le_one_iff_of_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hq).1 h2
  · rw [frobeniusRootRingHom_apply, frobeniusRootFun_pow_prime_pow]
    have hmem : sumMonomialMulPow (p ^ e) (fun K => ((⟨h' i K, (hO _).2 (hb i K)⟩ : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) ∈ O := by
      rw [← hF i]; exact (frobeniusSubstPreimage hO e hroot (bas i)).2
    rw [← map_sumMonomialMulPow hO ξ _ hmem]
    congr 1
    exact Subtype.ext (hF i)

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
