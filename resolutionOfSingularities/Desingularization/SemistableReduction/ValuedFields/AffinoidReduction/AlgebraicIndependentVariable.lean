import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IntegralityOfRelation
universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis
open Polynomial

theorem algebraicIndependent_variable {P : Type u} [Field P] {B K' L : Subfield P} (hBK : B ≤ K') {m : ℕ}
    (y z : Fin m → P) (hz : AlgebraicIndependent K' z) (hzL : ∀ l, z l ∈ K' ⊔ L)
    (halg : ∀ x ∈ L, ∃ f : P[X], f ≠ 0 ∧
      (∀ i, f.coeff i ∈ Subfield.closure ((B : Set P) ∪ Set.range y)) ∧ f.eval x = 0) :
    AlgebraicIndependent K' y := by
  classical
  let G : IntermediateField K' P := IntermediateField.adjoin K' (Set.range y)
  have hGr : Set.range (algebraMap G P) = G := range_ite G
  have hClosureLeG : Subfield.closure ((B : Set P) ∪ Set.range y) ≤ G.toSubfield := by
    rw [Subfield.closure_le]; rintro x (hx | ⟨l, rfl⟩)
    · exact G.algebraMap_mem ⟨x, hBK hx⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  have hcl : K' ⊔ L ≤ (algebraicClosure G P).toSubfield := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · show x ∈ algebraicClosure G P
      rw [mem_algebraicClosure_iff]
      have : x = algebraMap G P ⟨x, G.algebraMap_mem ⟨x, hx⟩⟩ := rfl
      rw [this]; exact isAlgebraic_algebraMap _
    · obtain ⟨f, hf0, hfc, hfx⟩ := halg x hx
      show x ∈ algebraicClosure G P
      rw [mem_algebraicClosure_iff]
      exact isAlgebraic_of_aeval_eq_zero f hf0 (fun i => by rw [hGr]; exact hClosureLeG (hfc i)) hfx
  have : FaithfulSMul K' P :=
    (faithfulSMul_iff_algebraMap_injective K' P).2 (algebraMap K' P).injective
  let M := AlgebraicIndependent.matroid K' P
  have hzI : M.Indep (Set.range z) :=
    AlgebraicIndependent.matroid_indep_iff.2 hz.to_subtype_range
  have hsub : Set.range z ⊆ M.closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨l, rfl⟩
    have h1 : IsAlgebraic G (z l) := (mem_algebraicClosure_iff).1 (hcl (hzL l))
    exact (IntermediateField.isAlgebraic_adjoin_iff).1 h1
  have rle : ∀ f : Fin m → P, (Set.range f).encard ≤ m := by
    intro f
    calc (Set.range f).encard ≤ (Set.univ : Set (Fin m)).encard := by
          rw [← Set.image_univ]; exact Set.encard_image_le _ _
      _ = m := by simp
  have hz_enc : (Set.range z).encard = m :=
    le_antisymm (rle z) (by simpa using hz.injective.encard_range.ge)
  have hle1 := hzI.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at hle1
  have hle2 : M.eRk (Set.range y) ≤ (Set.range y).encard := M.eRk_le_encard _
  have hle3 : (Set.range y).encard ≤ m := rle y
  have hyI : M.Indep (Set.range y) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range y)).2
      (le_antisymm hle2 (hle3.trans (hz_enc ▸ hle1)))
  have henc : (Set.range y).encard = m := le_antisymm hle3 (hz_enc ▸ hle1.trans hle2)
  have hyinj : Function.Injective y := by
    have hcard : Nat.card (Fin m) ≤ Nat.card (Set.range y) := by
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
      have := (Set.finite_range y).cast_ncard_eq
      rw [henc] at this
      exact_mod_cast this.symm.le
    have hb := (Set.rangeFactorization_surjective (f := y)).bijective_of_nat_card_le hcard
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  exact (algebraicIndependent_subtype_range hyinj).1 (AlgebraicIndependent.matroid_indep_iff.1 hyI)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeparatingTranscendenceBasis
