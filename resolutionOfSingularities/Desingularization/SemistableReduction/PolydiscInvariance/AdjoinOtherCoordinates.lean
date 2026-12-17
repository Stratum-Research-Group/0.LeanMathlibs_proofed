import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateTorusInvariance
import Desingularization.SemistableReduction.PolydiscInvariance.LocalUniformizationDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.UnivariateSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_top_iff {L : Type u} [Field L] [Algebra k L] (f : L) : Desingularization.LogRegularModels.IsUnitIn (⊤ : Subalgebra k L) f ↔ f ≠ 0 :=
  ⟨fun h => h.2.1, fun h => isUnitIn_top h⟩

def restrict (η : Desingularization.LogRegularModels.SeminormPoint k K) (hv : η.R = ⊤) (B : IntermediateField k K) : Desingularization.LogRegularModels.SeminormPoint k B where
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
  triv := fun c => by simpa using η.triv c
  supp := fun x _ => by
    rw [η.supp (x : K) (by rw [hv]; trivial), hv, isUnitIn_top_iff, isUnitIn_top_iff]
    simp

theorem restrict_ring (η : Desingularization.LogRegularModels.SeminormPoint k K) (hv : η.R = ⊤) (B : IntermediateField k K) : (restrict η hv B).R = ⊤ := rfl

theorem restrict_toFun (η : Desingularization.LogRegularModels.SeminormPoint k K) (hv : η.R = ⊤) (B : IntermediateField k K) (f : B) :
    (restrict η hv B).v f = η.v f := rfl

theorem isRestriction_restrict (η : Desingularization.LogRegularModels.SeminormPoint k K) (hv : η.R = ⊤) (B : IntermediateField k K) :
    IsRestriction B.val η (restrict η hv B) := by
  refine ⟨?_, fun f => rfl⟩
  rw [restrict_ring, hv]; ext x; simp

noncomputable def adjoinOthers {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (i₀ : Fin j) : IntermediateField k K :=
  (IntermediateField.adjoin K₀ (χ '' {i₀}ᶜ)).restrictScalars k

theorem mem_adjoinOthers_iff {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (i₀ : Fin j) {f : K} :
    f ∈ adjoinOthers K₀ χ i₀ ↔ f ∈ IntermediateField.adjoin K₀ (χ '' {i₀}ᶜ) :=
  IntermediateField.mem_restrictScalars k

theorem mem_adjoinOthers_of_mem {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (i₀ : Fin j) {f : K} (hf : f ∈ K₀) :
    f ∈ adjoinOthers K₀ χ i₀ := by
  rw [mem_adjoinOthers_iff]
  exact IntermediateField.algebraMap_mem _ (⟨f, hf⟩ : K₀)

theorem mem_adjoinOthers_of_ne {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) {i₀ a : Fin j} (ha : a ≠ i₀) :
    χ a ∈ adjoinOthers K₀ χ i₀ := by
  rw [mem_adjoinOthers_iff]
  exact IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩

theorem isPureTranscendentalExtension_adjoinOthers {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} (hV : IsPureTranscendentalExtension K₀.val χ) (i₀ : Fin j) :
    IsPureTranscendentalExtension (adjoinOthers K₀ χ i₀).val (fun _ : Unit => χ i₀) := by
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
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨⟨χ a, mem_adjoinOthers_of_ne K₀ χ ha⟩, rfl⟩)

end Desingularization.SemistableReduction.CubeTranslations.UnivariateSlices
