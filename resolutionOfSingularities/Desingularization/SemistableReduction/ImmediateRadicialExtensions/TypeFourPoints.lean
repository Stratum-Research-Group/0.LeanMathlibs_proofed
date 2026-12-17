import Desingularization.SemistableReduction.ImmediateRadicialExtensions.BaseFieldImage
open Polynomial IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension

theorem isSeparable_of_isRoot_separable_of_coeff_mem {K S : Type*} [Field K] [Field S] [Algebra K S] (F : IntermediateField K S)
    {x : S} (P : S[X]) (hP : P.Separable) (hx : P.eval x = 0) (hc : ∀ i, P.coeff i ∈ F) :
    IsSeparable F x := by
  obtain ⟨Q, hQ'⟩ : P ∈ Polynomial.lifts (algebraMap F S) :=
    (lifts_iff_coeff_lifts P).mpr fun n => ⟨⟨P.coeff n, hc n⟩, rfl⟩
  have hQ : Q.map (algebraMap F S) = P := hQ'
  have hQs : Q.Separable := (separable_map (algebraMap F S)).mp (by rw [hQ]; exact hP)
  have hQx : aeval x Q = 0 := by rw [aeval_def, ← eval_map, hQ, hx]
  exact hQs.of_dvd (minpoly.dvd F x hQx)

section
variable {p : ℕ} [Fact p.Prime] {C S : Type u} [Field C] [NormedField S] [IsUltrametricDist S]
  [Algebra C S] [IsAlgClosed C] [Algebra (ZMod p) S] [Algebra (ZMod p) C]

theorem isTypeFourPoint_of_dist_pos_of_not_attained {T : S} {δ : ℝ} (hδ : 0 < δ) (hTδ : ∀ c : C, δ ≤ ‖T - algebraMap C S c‖)
    (hTim : ∀ c : C, ∃ c' : C, ‖T - algebraMap C S c'‖ < ‖T - algebraMap C S c‖) :
    Desingularization.SemistableReduction.ImmediateExtensions.IsTypeFourPoint NormedField.valuation (baseFieldImage p C S) T := by
  have hlow : ∀ c : baseFieldImage p C S, (⟨δ, hδ.le⟩ : ℝ≥0) ≤ NormedField.valuation (T - (c : S)) := by
    rintro ⟨x, c, rfl⟩
    show δ ≤ ‖T - algebraMap C S c‖
    exact hTδ c
  refine ⟨lt_of_lt_of_le (show (0 : ℝ≥0) < ⟨δ, hδ.le⟩ from hδ) (le_ciInf hlow), ?_⟩
  rintro _ ⟨c, rfl⟩ heq
  obtain ⟨c', hc'⟩ := hTim c
  have h1 : LocalMonomialization.infDist NormedField.valuation T (baseFieldImage p C S) ≤
      NormedField.valuation (T - algebraMap C S c') :=
    ciInf_le (OrderBot.bddBelow _) (⟨algebraMap C S c', c', rfl⟩ : baseFieldImage p C S)
  rw [← heq] at h1
  have h2 : NormedField.valuation (T - algebraMap C S c') < NormedField.valuation (T - algebraMap C S c) :=
    hc'
  exact absurd h1 (not_le.mpr h2)

theorem mem_baseFieldImage_sup_adjoin_of_mem_adjoin {T : S} {y : S} (hy : y ∈ IntermediateField.adjoin C {T}) :
    y ∈ (baseFieldImage p C S ⊔ IntermediateField.adjoin (algebraicClosure (ZMod p) S) {T}) := by
  set L := baseFieldImage p C S ⊔ IntermediateField.adjoin (algebraicClosure (ZMod p) S) {T}
  have hT : T ∈ L := (le_sup_right : _ ≤ L) (mem_adjoin_simple_self _ T)
  have hA : ∀ P : C[X], aeval T P ∈ L := by
    intro P
    rw [aeval_eq_sum_range]
    refine L.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact L.mul_mem ((le_sup_left : _ ≤ L) ⟨P.coeff i, rfl⟩) (pow_mem hT i)
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff C y).mp hy
  exact L.div_mem (hA P) (hA Q)

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumSimpleExtension
