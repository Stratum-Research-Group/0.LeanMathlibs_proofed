import Desingularization.SemistableReduction.InitialFrames.PrimePowerExpansion
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type u} [Field Q] [CharP Q p]

lemma sum_mul_pow_mul_eq_sum_mul_sum_pow {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (α : ι → κ → Q) (mI : κ → Q)
    (bL : ι → Q) (mε : μ → Q) (ρ : ι → κ → μ → Q)
    (h : ∀ i I, mI I * bL i = ∑ J, mε J * ρ i I J ^ p) :
    ∑ i, (∑ I, mI I * α i I ^ p) * bL i = ∑ J, mε J * (∑ i, ∑ I, α i I * ρ i I J) ^ p := by
  have lhs : ∑ i, (∑ I, mI I * α i I ^ p) * bL i =
      ∑ i, ∑ I, ∑ J, α i I ^ p * (mε J * ρ i I J ^ p) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.mul_sum, ← h]
    ring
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
  {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)}
  (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hc : ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst c) (e : ℕ)
  (hroot : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f ^ p ^ e = subst c g) (ξ : O →+* Q)

include hc in
lemma frobeniusRootRingHom_boundedSubst_boundedX (m : Fin n) : frobeniusRootRingHom hO hc e hroot ξ (boundedSubst hO hc (boundedX hO m)) = ξ (boundedX hO m) :=
  frobeniusRootRingHom_of_eq_subst hO hc e hroot ξ _ _ rfl

include hc in
lemma frobeniusRootRingHom_mem_spanSet (N : Subfield Q) (hξN : ∀ f, ξ f ∈ N) {d : ℕ} (bas : Fin d → O)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (f : O) :
    frobeniusRootRingHom hO hc e hroot ξ f ∈ spanSet N (fun i => frobeniusRootRingHom hO hc e hroot ξ (bas i)) := by
  obtain ⟨a, ha⟩ := exists_frobeniusRootRingHom_eq_sum_mul_basis hO hc e hroot ξ bas hdec f
  exact ⟨fun i => ξ (a i), fun i => hξN _, ha⟩

include hc in
theorem exists_eq_sum_monomial_mul_pow_of_mem_spanSet (N : Subfield Q) (hξN : ∀ f, ξ f ∈ N) (zN : Fin n → N) (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zN)
    (hzX : ∀ m, (zN m : Q) = ξ (boundedX hO m)) {d : ℕ} (bas : Fin d → O)
    (hdec : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      f = ∑ i, subst c (a i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P))
    (x : Q) (hx : x ∈ spanSet N (fun i => frobeniusRootRingHom hO hc e hroot ξ (bas i))) :
    ∃ a : (Fin n → Fin p) → Q, (∀ I, a I ∈ spanSet N (fun i => frobeniusRootRingHom hO hc e hroot ξ (bas i))) ∧
      x = ∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => frobeniusRootRingHom hO hc e hroot ξ (boundedX hO m)) I * a I ^ p := by
  obtain ⟨cc, hcc, rfl⟩ := hx
  choose α hα hαe using fun i => exists_eq_sum_monomial_mul_pow_prime N zN hz (cc i) (hcc i)
  let mO : (Fin n → Fin p) → O := fun I => ∏ m, boundedSubst hO hc (boundedX hO m) ^ (I m : ℕ)
  have hmO : ∀ I, frobeniusRootRingHom hO hc e hroot ξ (mO I) = Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => (zN m : Q)) I := fun I => by
    simp only [mO, map_prod, map_pow, frobeniusRootRingHom_boundedSubst_boundedX, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, hzX]
  choose r _ hr using fun i I => exists_map_eq_sum_monomial_mul_pow hO (frobeniusRootRingHom hO hc e hroot ξ) (mO I * bas i)
  refine ⟨fun J => ∑ i, ∑ I, α i I * frobeniusRootRingHom hO hc e hroot ξ (r i I J), fun J => ?_, ?_⟩
  · refine sum_mem_spanSet _ _ fun i _ => sum_mem_spanSet _ _ fun I _ => smul_mem_spanSet (hα i I) ?_
    exact frobeniusRootRingHom_mem_spanSet hO hc e hroot ξ N hξN bas hdec _
  · rw [← sum_mul_pow_mul_eq_sum_mul_sum_pow α (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval fun m => (zN m : Q)) _ _ _
      (fun i I => by rw [← hmO, ← map_mul, hr])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hαe i]

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
