import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.GaloisOrbitRadius
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → series n P} {O : Subalgebra P (series n P)}
  (hO : ∀ f, f ∈ O ↔ IsBounded f) (hc : UniversalSplitting.ComparisonInjective c) (e : ℕ)
  (hroot : ∀ f : series n P, IsBounded f → ∃ g : series n P, IsBounded g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

omit [IsUltrametricDist Q] [PerfectRing Q p] in
lemma subst_X_eq_id {d : ℕ} (bL : Fin d → Q) (mε mz : (Fin n → Fin p) → Q)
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
lemma series_eq_sum {d : ℕ} (bas : Fin d → O) (f : (Fin n → Fin p) × Fin d → O) :
    ((∑ r, subringOfStalk hO hc (f r) ^ p * galoisOrbit hO bas r.1 r.2 : O) : series n P) =
      SeriesExpansion.functionFamily (fun J => ∑ i, subst c (f (J, i) : series n P) * (bas i : series n P)) := by
  haveI := charP_powerSeries (n := n) (P := P) (p := p)
  rw [AddSubmonoidClass.coe_finsetSum, SeriesExpansion.functionFamily, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [galoisOrbit, subringOfStalk, stalk, MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd,
    SeriesExpansion.mulX]
  ring

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
