import Desingularization.LogResolution.OrthonormalFrames.FrobeniusRootSpanSet
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierFlows.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

noncomputable def monomialMulPowBasis {d : ℕ} (bas : Fin d → O) (J : Fin n → Fin p) (i : Fin d) : O :=
  (∏ m, boundedCoeffsX hO m ^ (J m : ℕ)) * bas i ^ p

include hc in
lemma frobeniusRootHom_monomialMulPowBasis {d : ℕ} (bas : Fin d → O) (J : Fin n → Fin p) (i : Fin d) :
    frobeniusRootHom hO hc e hroot ξ (monomialMulPowBasis hO bas J i) =
      Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)) J * frobeniusRootHom hO hc e hroot ξ (bas i) ^ p := by
  simp only [monomialMulPowBasis, map_mul, map_prod, map_pow, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval]

include hc in
lemma norm_frobeniusRootHom_X (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (m : Fin n) :
    ‖frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)‖ = 1 := by
  rw [norm_frobeniusRootHom hO hc e hroot ξ hξ]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m

include hc e hroot in
lemma supNorm_monomialMulPowBasis_le_one (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) {d : ℕ} (bas : Fin d → O)
    (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1) (J : Fin n → Fin p) (i : Fin d) :
    Desingularization.NonarchimedeanAnalysis.supNorm (monomialMulPowBasis hO bas J i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1 := by
  rw [← norm_frobeniusRootHom hO hc e hroot ξ hξ, frobeniusRootHom_monomialMulPowBasis hO hc e hroot ξ, norm_mul, norm_pow]
  have h1 := norm_monomialEval_le_one (z := fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m))
    (fun m => (norm_frobeniusRootHom_X hO hc e hroot ξ hξ m).le) J
  have h2 : ‖frobeniusRootHom hO hc e hroot ξ (bas i)‖ ≤ 1 := by
    rw [norm_frobeniusRootHom hO hc e hroot ξ hξ]
    exact hint i
  exact mul_le_one₀ h1 (by positivity) (pow_le_one₀ (norm_nonneg _) h2)

include hc in
theorem exists_coeffs_monomialEval_mul_pow_eq_sum (hξ : ∀ f : O, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) {d : ℕ} (bas : Fin d → O)
    (hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
    (hort : ∀ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) →
      ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (a i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst c (a i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))) :
    ∃ ρ : (Fin n → Fin p) → Fin d → Fin d → (Fin n → Fin p) → Q,
      (∀ J i i' I, ρ J i i' I ∈ ξ.range) ∧ (∀ J i i' I, ‖ρ J i i' I‖ ≤ 1) ∧
      ∀ J i, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)) J * frobeniusRootHom hO hc e hroot ξ (bas i) ^ p =
        ∑ i', (∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedCoeffsX hO m)) I * ρ J i i' I ^ p) *
          frobeniusRootHom hO hc e hroot ξ (bas i') := by
  have key : ∀ (J : Fin n → Fin p) (i : Fin d), ∃ ρ' : Fin d → (Fin n → Fin p) → O,
      (∀ i' I, Desingularization.NonarchimedeanAnalysis.supNorm (ρ' i' I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1) ∧
      Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootHom hO hc e hroot ξ (boundedCoeffsX hO m)) J * frobeniusRootHom hO hc e hroot ξ (bas i) ^ p =
        ∑ i', (∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξ (boundedCoeffsX hO m)) I * ξ (ρ' i' I) ^ p) *
          frobeniusRootHom hO hc e hroot ξ (bas i') := by
    intro J i
    have hg1 := supNorm_monomialMulPowBasis_le_one hO hc e hroot ξ hξ bas hint J i
    obtain ⟨α, hα, hgα⟩ := hdec (monomialMulPowBasis hO bas J i) ((hO _).1 (monomialMulPowBasis hO bas J i).2)
    have hαb : ∀ i', Desingularization.NonarchimedeanAnalysis.supNorm (α i') ≤ 1 := fun i' =>
      (hort α hα i').trans (by rw [← hgα]; exact hg1)
    let αO : Fin d → O := fun i' => ⟨α i', (hO _).2 (hα i')⟩
    choose r hr hre using fun i' => exists_map_eq_sum_monomialEval_mul_pow hO ξ (αO i')
    refine ⟨r, fun i' I => ?_, ?_⟩
    · have h := (hr i' I).trans (hαb i')
      exact (pow_le_one_iff_of_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hp.out.ne_zero).1 h
    · rw [← frobeniusRootHom_monomialMulPowBasis hO hc e hroot ξ bas J i]
      have hsum : monomialMulPowBasis hO bas J i = ∑ i', substCoord hO hc (αO i') * bas i' := by
        apply Subtype.ext
        rw [hgα, AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [map_mul, frobeniusRootHom_eq_of_eq_subst hO hc e hroot ξ (αO i') (substCoord hO hc (αO i')) rfl, hre]
  choose ρ' hρ1 hρe using key
  refine ⟨fun J i i' I => ξ (ρ' J i i' I), fun J i i' I => ⟨_, rfl⟩, fun J i i' I => ?_, hρe⟩
  rw [hξ]
  exact hρ1 J i i' I

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
