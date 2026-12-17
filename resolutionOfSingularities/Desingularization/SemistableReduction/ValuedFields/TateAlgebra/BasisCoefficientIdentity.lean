import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.FrobeniusSeparability
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

open Polynomial

section
variable {E : Type u} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p] {L0 Kc : Subfield E}
  {A : Subring E}

lemma basis_linearIndependent (F : IntermediateField L0 E) {n : ℕ} (bF : Module.Basis (Fin n) L0 F) :
    independentFamily L0 (fun β => (bF β : E)) := by
  intro a ha hs β
  have key := (Fintype.linearIndependent_iff.1 bF.linearIndependent) (fun β => ⟨a β, ha β⟩) ?_ β
  · exact congrArg Subtype.val key
  · apply Subtype.ext
    refine Eq.trans ?_ (hs.trans (by simp))
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Algebra.smul_def]
    rfl

lemma basis_repr (F : IntermediateField L0 E) {n : ℕ} (bF : Module.Basis (Fin n) L0 F) {x : E}
    (hx : x ∈ F) : ∃ l : Fin n → E, (∀ β, l β ∈ L0) ∧ x = ∑ β, l β * (bF β : E) := by
  refine ⟨fun β => (bF.repr ⟨x, hx⟩ β : E), fun β => (bF.repr _ β).2, ?_⟩
  have hsum := congrArg (fun y : F => (y : E)) (bF.sum_repr ⟨x, hx⟩)
  refine hsum.symm.trans ?_
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Algebra.smul_def]
  rfl

omit [CharP E p] in
lemma coeff_identity {r n : ℕ} {ι : Type*} [Fintype ι] (M : ι → E) (l : Fin r → Fin n → E)
    (c : Fin r → Fin n → ι → E) (hc : ∀ i β, l i β = ∑ α, M α * c i β α ^ p) [CharP E p]
    (x : Fin r → E) (β : Fin n) :
    ∑ α, M α * (∑ i, x i * c i β α) ^ p = ∑ i, x i ^ p * l i β := by
  simp only [sum_pow_char, mul_pow, hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma coeff_identity_of_pow {r n : ℕ} (f : Fin r → E) (φ : Fin n → E) (l : Fin r → Fin n → E)
    (hl : ∀ i, f i ^ p = ∑ β, l i β * φ β) (x : Fin r → E) :
    (∑ i, x i * f i) ^ p = ∑ β, (∑ i, x i ^ p * l i β) * φ β := by
  simp only [sum_pow_char, mul_pow, hl, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
