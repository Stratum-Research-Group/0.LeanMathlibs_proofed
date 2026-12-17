import Desingularization.SemistableReduction.PthRootSeries.BaseEmbedding
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian

section
variable {k M : Type u} [Field k] [Field M] [Algebra k M]

lemma isSeparable_adjoin_of_adjoin_bot {S : Set M} {g : M}
    (h : IsSeparable (IntermediateField.adjoin (⊥ : IntermediateField k M) S) g) :
    IsSeparable (IntermediateField.adjoin k S) g := by
  have hle : ∀ x : M, x ∈ IntermediateField.adjoin (⊥ : IntermediateField k M) S →
      x ∈ IntermediateField.adjoin k S := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin (⊥ : IntermediateField k M) S).restrictScalars k := hx
    rw [IntermediateField.restrictScalars_adjoin] at hx'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hx'
    refine Set.union_subset (fun y hy => ?_) (IntermediateField.subset_adjoin k S)
    exact (bot_le : (⊥ : IntermediateField k M) ≤ IntermediateField.adjoin k S) hy
  let F := IntermediateField.adjoin (⊥ : IntermediateField k M) S
  let L := IntermediateField.adjoin k S
  let φ : F →+* L :=
    { toFun := fun x => ⟨(x : M), hle _ x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra F L := φ.toAlgebra
  haveI : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsSeparable.tower_top L h

lemma isSeparatingTranscendenceBasis_of_bot {n : ℕ} {y : Fin n → M} (h : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k M) y) :
    IsSeparatingTranscendenceBasis k y := by
  refine ⟨AlgebraicIndependent.restrictScalars (K := (⊥ : IntermediateField k M))
    (algebraMap k (⊥ : IntermediateField k M)).injective h.1, fun g => isSeparable_adjoin_of_adjoin_bot (h.2 g)⟩

lemma isSeparatingTranscendenceBasisOver_comp_equiv {ι ι' : Type} {B : IntermediateField k M} {y : ι → M} (h : IsSeparatingTranscendenceBasisOver B y)
    (e : ι' ≃ ι) : IsSeparatingTranscendenceBasisOver B (y ∘ e) := by
  refine ⟨h.1.comp e e.injective, fun g => ?_⟩
  rw [e.surjective.range_comp]
  exact h.2 g

end

section
variable {n j : ℕ}

def baseSumVerticalEquiv (hj : j ≤ n) : Fin n ≃ Desingularization.NonarchimedeanAnalysis.FinBelow n j ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n j where
  toFun a := if h : (a : ℕ) < j then .inl ⟨a, h⟩ else .inr ⟨a, not_lt.1 h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv a := by
    by_cases h : (a : ℕ) < j <;> simp [h]
  right_inv x := by
    rcases x with ⟨a, h⟩ | ⟨a, h⟩
    · simp [h]
    · simp [not_lt.2 h]

def baseIndexEquiv (hj : j ≤ n) : Fin j ≃ {a : Fin n // (a : ℕ) < j} where
  toFun m := ⟨Fin.castLE hj m, m.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv m := rfl
  right_inv a := rfl

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian
