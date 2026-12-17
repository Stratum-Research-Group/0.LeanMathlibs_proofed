import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusPresentationInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeSlice
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_top_iff_ne_zero {L : Type u} [Field L] [Algebra k L] (f : L) : IsUnitIn (⊤ : Subalgebra vk.integer L) f ↔ f ≠ 0 :=
  ⟨fun h => h.2.1, fun h => isUnitIn_top h⟩

def restrictField (η : SeminormPoint vk K) (hv : η.R = ⊤) (B : IntermediateField k K) : SeminormPoint vk B where
  R := ⊤
  v := fun f => η.v f
  junk := fun x hx => absurd Algebra.mem_top hx
  nonneg := fun x => η.nonneg x
  one := by simpa using η.one
  mul := fun x _ y _ => by
    have := η.mul x (by rw [hv]; trivial) y (by rw [hv]; trivial)
    simpa using this
  add := fun x _ y _ => by
    have := η.add x (by rw [hv]; trivial) y (by rw [hv]; trivial)
    simpa using this
  triv := η.triv.imp (fun h c => h c) (fun h c hc => h c hc)
  supp := fun x _ => by
    rw [η.supp (x : K) (by rw [hv]; trivial), hv, isUnitIn_top_iff_ne_zero, isUnitIn_top_iff_ne_zero]
    simp

theorem restrictField_support (η : SeminormPoint vk K) (hv : η.R = ⊤) (B : IntermediateField k K) : (restrictField η hv B).R = ⊤ := rfl
theorem restrictField_toFun (η : SeminormPoint vk K) (hv : η.R = ⊤) (B : IntermediateField k K) (f : B) : (restrictField η hv B).v f = η.v f := rfl

theorem isRestriction_restrictField (η : SeminormPoint vk K) (hv : η.R = ⊤) (B : IntermediateField k K) : IsRestriction B.val η (restrictField η hv B) := by
  refine ⟨?_, fun f => rfl⟩
  rw [restrictField_support, hv]; ext x; simp

noncomputable def adjoinOthers {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (i₀ : Fin j) : IntermediateField k K :=
  (IntermediateField.adjoin K₀ (χ '' {i₀}ᶜ)).restrictScalars k

theorem mem_adjoinOthers {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (i₀ : Fin j) {f : K} :
    f ∈ adjoinOthers K₀ χ i₀ ↔ f ∈ IntermediateField.adjoin K₀ (χ '' {i₀}ᶜ) := IntermediateField.mem_restrictScalars k

theorem mem_adjoinOthers_of_mem {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (i₀ : Fin j) {f : K} (hf : f ∈ K₀) :
    f ∈ adjoinOthers K₀ χ i₀ := by
  rw [mem_adjoinOthers]
  exact IntermediateField.algebraMap_mem _ (⟨f, hf⟩ : K₀)

theorem apply_mem_adjoinOthers_of_ne {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) {i₀ a : Fin j} (ha : a ≠ i₀) :
    χ a ∈ adjoinOthers K₀ χ i₀ := by
  rw [mem_adjoinOthers]
  exact IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩

theorem isPurelyTranscendentalBy_adjoinOthers {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} (hV : IsPurelyTranscendentalBy K₀.val χ) (i₀ : Fin j) :
    IsPurelyTranscendentalBy (adjoinOthers K₀ χ i₀).val (fun _ : Unit => χ i₀) := by
  refine ⟨?_, ?_⟩
  · have h0 := hV.1
    rw [IntermediateField.fieldRange_val] at h0
    have h1 : Transcendental (Algebra.adjoin K₀ (χ '' {i₀}ᶜ)) (χ i₀) :=
      h0.transcendental_adjoin (by simp)
    have h2 : Transcendental (IntermediateField.adjoin K₀ (χ '' {i₀}ᶜ)) (χ i₀) :=
      IntermediateField.transcendental_adjoin_iff.2 h1
    have h3 : AlgebraicIndependent (IntermediateField.adjoin K₀ (χ '' {i₀}ᶜ)) (fun _ : Unit => χ i₀) :=
      algebraicIndependent_unique_type_iff.2 h2
    rw [IntermediateField.fieldRange_val]
    exact h3
  · rw [eq_top_iff, ← hV.2]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨f, mem_adjoinOthers_of_mem K₀ χ i₀ f.2⟩, rfl⟩)
    · by_cases ha : a = i₀
      · subst ha; exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨(), rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨χ a, apply_mem_adjoinOthers_of_ne K₀ χ ha⟩, rfl⟩)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeSlice
