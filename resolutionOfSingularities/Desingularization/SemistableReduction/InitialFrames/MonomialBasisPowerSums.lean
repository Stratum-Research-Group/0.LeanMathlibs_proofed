import Desingularization.SemistableReduction.InitialFrames.IntegralMonomialBasisPowers
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

omit [IsUltrametricDist Q] [PerfectRing Q p] in
lemma sum_pow_mul_monomial_mul_basis_pow_eq {d : ℕ} (bL : Fin d → Q) (mε mz : (Fin n → Fin p) → Q)
    (ρ : (Fin n → Fin p) → Fin d → Fin d → (Fin n → Fin p) → Q)
    (hρ : ∀ J i, mε J * bL i ^ p = ∑ i', (∑ I, mz I * ρ J i i' I ^ p) * bL i')
    (cv : (Fin n → Fin p) × Fin d → Q) :
    ∑ r, cv r ^ p * (mε r.1 * bL r.2 ^ p) =
      ∑ i', (∑ I, mz I * (∑ r, cv r * ρ r.1 r.2 i' I) ^ p) * bL i' := by
  have lhs : ∑ r, cv r ^ p * (mε r.1 * bL r.2 ^ p) =
      ∑ r, ∑ i', ∑ I, cv r ^ p * mz I * ρ r.1 r.2 i' I ^ p * bL i' := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hρ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have rhs : ∑ i', (∑ I, mz I * (∑ r, cv r * ρ r.1 r.2 i' I) ^ p) * bL i' =
      ∑ i', ∑ I, ∑ r, cv r ^ p * mz I * ρ r.1 r.2 i' I ^ p * bL i' := by
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [sum_pow_char, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [lhs, rhs]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i' _ => Finset.sum_comm)

omit [IsAlgClosed P] [IsUltrametricDist Q] [PerfectRing Q p] in
lemma coe_sum_boundedSubst_pow_mul_monomialMulPow {d : ℕ} (bas : Fin d → O) (f : (Fin n → Fin p) × Fin d → O) :
    ((∑ r, boundedSubst hO hc (f r) ^ p * monomialMulPow hO bas r.1 r.2 : O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) =
      Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.seriesPBasisSum (fun J => ∑ i, subst c (f (J, i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) := by
  haveI := charP_mvPowerSeries (n := n) (P := P) (p := p)
  rw [AddSubmonoidClass.coe_finsetSum, Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.seriesPBasisSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [monomialMulPow, boundedSubst, boundedX, MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd,
    Desingularization.NonarchimedeanAnalysis.BoundedSeriesField.monomialX]
  ring

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
