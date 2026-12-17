import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeparableOfFrobeniusIndependent
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.LinearDisjointness
universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis
open Polynomial

theorem linearIndependent_frobenius_of_isSeparable {P : Type u} [Field P] [IsAlgClosed P] (B K' L : Subfield P) (hBK : B ≤ K')
    {m : ℕ} (y : Fin m → P) (hyL : ∀ l, y l ∈ L) (hyK : AlgebraicIndependent K' y)
    (halg : ∀ x ∈ L, ∃ f : P[X], f ≠ 0 ∧
      (∀ i, f.coeff i ∈ Subfield.closure ((B : Set P) ∪ Set.range y)) ∧ f.eval x = 0)
    {q : ℕ} (x : Fin q → P) (hxL : ∀ i, x i ∈ L)
    (hind : ∀ a : Fin q → P, (∀ i, a i ∈ algebraicClosure B P) → ∑ i, a i * x i = 0 → ∀ i, a i = 0) :
    ∀ c : Fin q → P, (∀ i, c i ∈ Subfield.closure ((algebraicClosure B P : Set P) ∪ K')) →
      ∑ i, c i * x i = 0 → ∀ i, c i = 0 := by
  classical
  let Ba := algebraicClosure B P
  have : IsAlgClosed Ba := IsAlgClosure.isAlgClosed B
  let A : IntermediateField Ba P := IntermediateField.adjoin Ba (L : Set P)
  let B' : IntermediateField Ba P := IntermediateField.adjoin Ba (K' : Set P)
  have hBaB : ∀ b ∈ B, b ∈ Ba := fun b hb => Ba.algebraMap_mem ⟨b, hb⟩
  have hyB' : AlgebraicIndependent B' y := by
    let K'' : IntermediateField K' P := IntermediateField.adjoin K' (Ba : Set P)
    have : Algebra.IsAlgebraic K' K'' := by
      refine IntermediateField.isAlgebraic_adjoin fun x hx => ?_
      have hi : IsIntegral B x := (mem_algebraicClosure_iff.1 hx).isIntegral
      obtain ⟨f, hfm, hfc, hfx⟩ := exists_monic_poly_of_isIntegral hi
      refine isIntegral_of_monic_aeval_eq_zero f hfm (fun i => ?_) hfx
      rw [range_subset] at hfc ⊢
      exact hBK (hfc i)
    have h2 : AlgebraicIndependent K'' y := hyK.extendScalars K''
    refine coeffSeq_monotone y K'' B' (fun b => ?_) h2
    have hb : (b : P) ∈ K''.toSubfield := by
      have : B'.toSubfield ≤ K''.toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro z (⟨z, rfl⟩ | hz)
        · exact IntermediateField.subset_adjoin _ _ z.2
        · exact K''.algebraMap_mem ⟨z, hz⟩
      exact this b.2
    exact ⟨⟨b, hb⟩, rfl⟩
  have halgA : ∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin Ba (Set.range y)) a := by
    let Gy := IntermediateField.adjoin Ba (Set.range y)
    have hA : A.toSubfield ≤ (algebraicClosure Gy P).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro z (⟨z, rfl⟩ | hz)
      · show _ ∈ algebraicClosure Gy P
        rw [mem_algebraicClosure_iff]
        have : algebraMap Ba P z = algebraMap Gy P ⟨_, Gy.algebraMap_mem z⟩ := rfl
        rw [this]; exact isAlgebraic_algebraMap _
      · show _ ∈ algebraicClosure Gy P
        rw [mem_algebraicClosure_iff]
        obtain ⟨f, hf0, hfc, hfx⟩ := halg z hz
        refine isAlgebraic_of_aeval_eq_zero f hf0 (fun i => ?_) hfx
        rw [range_ite]
        have : Subfield.closure ((B : Set P) ∪ Set.range y) ≤ Gy.toSubfield := by
          rw [Subfield.closure_le]
          rintro w (hw | ⟨l, rfl⟩)
          · exact Gy.algebraMap_mem ⟨w, hBaB w hw⟩
          · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
        exact this (hfc i)
    intro a ha
    exact mem_algebraicClosure_iff.1 (hA ha)
  have Hld : A.LinearDisjoint B' :=
    free_linearlyDisjoint Ba P A B' m y (fun l => IntermediateField.subset_adjoin _ _ (hyL l)) hyB' halgA
  let xa : Fin q → A := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ (hxL i)⟩
  have hli : LinearIndependent Ba xa := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 := congrArg (fun z : A => (z : P)) hg
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, IntermediateField.coe_zero,
      xa, Algebra.smul_def] at h1
    exact Subtype.ext (hind (fun i => (g i : P)) (fun i => (g i).2) h1 i)
  have hlin := Hld.linearIndependent_left hli
  intro c hc hsum i
  have hcB' : ∀ i, c i ∈ B' := by
    have : Subfield.closure ((Ba : Set P) ∪ K') ≤ B'.toSubfield := by
      rw [Subfield.closure_le]
      rintro w (hw | hw)
      · exact B'.algebraMap_mem ⟨w, hw⟩
      · exact IntermediateField.subset_adjoin _ _ hw
    exact fun i => this (hc i)
  have := Fintype.linearIndependent_iff.1 hlin (fun i => ⟨c i, hcB' i⟩) (by
    simp only [Function.comp_apply, Algebra.smul_def]
    exact hsum) i
  exact congrArg Subtype.val this

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis
