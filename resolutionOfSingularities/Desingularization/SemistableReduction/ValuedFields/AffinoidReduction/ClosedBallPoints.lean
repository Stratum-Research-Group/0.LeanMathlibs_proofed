import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SplittingMapElimination
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type u} [Field Q] [CharP Q p]

lemma isAlgebraic_of_mem {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (α : ι → κ → Q) (mI : κ → Q)
    (bL : ι → Q) (mε : μ → Q) (ρ : ι → κ → μ → Q)
    (h : ∀ i I, mI I * bL i = ∑ J, mε J * ρ i I J ^ p) :
    ∑ i, (∑ I, mI I * α i I ^ p) * bL i = ∑ J, mε J * (∑ i, ∑ I, α i I * ρ i I J) ^ p := by
  have lhs : ∑ i, (∑ I, mI I * α i I ^ p) * bL i =
      ∑ i, ∑ I, ∑ J, α i I ^ p * (mε J * ρ i I J ^ p) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.mul_sum, ← h]; ring
  have rhs : ∑ J, mε J * (∑ i, ∑ I, α i I * ρ i I J) ^ p =
      ∑ J, ∑ i, ∑ I, α i I ^ p * (mε J * ρ i I J ^ p) := by
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  rw [lhs, rhs]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

end

variable {n p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [IsAlgClosed P] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p] [PerfectRing Q p]
  {c : Fin n → series n P} {O : Subalgebra P (series n P)}
  (hO : ∀ f, f ∈ O ↔ IsBounded f) (hc : UniversalSplitting.ComparisonInjective c) (e : ℕ)
  (hroot : ∀ f : series n P, IsBounded f → ∃ g : series n P, IsBounded g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

include hc in
lemma point_smul_X (m : Fin n) : comparisonMapLift hO hc e hroot ξ (subringOfStalk hO hc (stalk hO m)) = ξ (stalk hO m) :=
  linearMap_C hO hc e hroot ξ _ _ rfl

include hc in
lemma point_mem_support (N : Subfield Q) (hξN : ∀ f, ξ f ∈ N) {d : ℕ} (bas : Fin d → O)
    (hdec : ∀ f : series n P, IsBounded f → ∃ a : Fin d → series n P, (∀ i, IsBounded (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : series n P)) (f : O) :
    comparisonMapLift hO hc e hroot ξ f ∈ splitting N (fun i => comparisonMapLift hO hc e hroot ξ (bas i)) := by
  obtain ⟨a, ha⟩ := first_estimate hO hc e hroot ξ bas hdec f
  exact ⟨fun i => ξ (a i), fun i => hξN _, ha⟩

include hc in
theorem bound_of_mem_closedBall (N : Subfield Q) (hξN : ∀ f, ξ f ∈ N) (zN : Fin n → N) (hz : IsOrthogonalBasis p zN)
    (hzX : ∀ m, (zN m : Q) = ξ (stalk hO m)) {d : ℕ} (bas : Fin d → O)
    (hdec : ∀ f : series n P, IsBounded f → ∃ a : Fin d → series n P, (∀ i, IsBounded (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : series n P))
    (x : Q) (hx : x ∈ splitting N (fun i => comparisonMapLift hO hc e hroot ξ (bas i))) :
    ∃ a : (Fin n → Fin p) → Q, (∀ I, a I ∈ splitting N (fun i => comparisonMapLift hO hc e hroot ξ (bas i))) ∧
      x = ∑ I, DerivationExpansions.monomial (fun m => comparisonMapLift hO hc e hroot ξ (stalk hO m)) I * a I ^ p := by
  obtain ⟨cc, hcc, rfl⟩ := hx
  choose α hα hαe using fun i => exists_of_norm_bound N zN hz (cc i) (hcc i)
  let mO : (Fin n → Fin p) → O := fun I => ∏ m, subringOfStalk hO hc (stalk hO m) ^ (I m : ℕ)
  have hmO : ∀ I, comparisonMapLift hO hc e hroot ξ (mO I) = DerivationExpansions.monomial (fun m => (zN m : Q)) I := fun I => by
    simp only [mO, map_prod, map_pow, point_smul_X, DerivationExpansions.monomial, hzX]
  choose r _ hr using fun i I => exists_splitting_map hO (comparisonMapLift hO hc e hroot ξ) (mO I * bas i)
  refine ⟨fun J => ∑ i, ∑ I, α i I * comparisonMapLift hO hc e hroot ξ (r i I J), fun J => ?_, ?_⟩
  · refine sum_mem _ _ fun i _ => sum_mem _ _ fun I _ => smul_mem (hα i I) ?_
    exact point_mem_support hO hc e hroot ξ N hξN bas hdec _
  · rw [← isAlgebraic_of_mem α (DerivationExpansions.monomial fun m => (zN m : Q)) _ _ _ (fun i I => by rw [← hmO, ← map_mul, hr])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hαe i]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FrobeniusPowerSeries
