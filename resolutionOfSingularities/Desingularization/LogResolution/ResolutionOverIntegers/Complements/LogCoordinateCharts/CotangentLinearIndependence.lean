import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocalRingCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.KernelRegularParameters
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealGenerators

variable {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

theorem linearIndependent_cotangent_of_forall {c : ℕ} (g : Fin c → B) (hg : ∀ k, g k ∈ maximalIdeal B)
    (hind : ∀ l : Fin c → B, ∑ k, l k * g k ∈ maximalIdeal B ^ 2 → ∀ k, l k ∈ maximalIdeal B) :
    LinearIndependent (ResidueField B) (fun k => (maximalIdeal B).toCotangent ⟨g k, hg k⟩) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  choose l hl using fun k => IsLocalRing.residue_surjective (a k)
  have h0 : (maximalIdeal B).toCotangent (∑ k, l k • (⟨g k, hg k⟩ : maximalIdeal B)) = 0 := by
    rw [map_sum, ← ha]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hl k, map_smul, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  rw [Ideal.toCotangent_eq_zero] at h0
  have h1 : ((∑ k, l k • (⟨g k, hg k⟩ : maximalIdeal B) : maximalIdeal B) : B) = ∑ k, l k * g k := by
    simp [smul_eq_mul]
  rw [h1] at h0
  rw [← hl k, IsLocalRing.residue_eq_zero_iff]
  exact hind l h0 k

theorem exists_span_eq_maximalIdeal_of_linearIndependent [IsRegularLocalRing B] {c : ℕ} (g : Fin c → B) (hg : ∀ k, g k ∈ maximalIdeal B)
    (hli : LinearIndependent (ResidueField B) (fun k => (maximalIdeal B).toCotangent ⟨g k, hg k⟩)) :
    ∃ (d : ℕ) (y : Fin d → B), (∀ j, y j ∈ maximalIdeal B) ∧
      Ideal.span (Set.range g ∪ Set.range y) = maximalIdeal B ∧
      ringKrullDim B = ((c + d : ℕ) : WithBot ℕ∞) := by
  classical
  let v : Fin c → CotangentSpace B := fun k => (maximalIdeal B).toCotangent ⟨g k, hg k⟩
  let W : Submodule (ResidueField B) (CotangentSpace B) :=
    Submodule.span (ResidueField B) (Set.range v)
  let b := Module.finBasis (ResidueField B) (CotangentSpace B ⧸ W)
  choose w hw using fun j => W.mkQ_surjective (b j)
  choose y' hy' using fun j => (maximalIdeal B).toCotangent_surjective (w j)
  refine ⟨Module.finrank (ResidueField B) (CotangentSpace B ⧸ W), fun j => (y' j : B),
    fun j => (y' j).2, ?_, ?_⟩
  · let s : Set (maximalIdeal B) :=
      Set.range (fun k => (⟨g k, hg k⟩ : maximalIdeal B)) ∪ Set.range y'
    let S := Submodule.span (ResidueField B) ((maximalIdeal B).toCotangent '' s)
    have hWS : W ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨_, Or.inl ⟨k, rfl⟩, rfl⟩
    have hmap : Submodule.map W.mkQ S = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨w j, ?_, hw j⟩
      rw [← hy' j]
      exact Submodule.subset_span ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩
    have htop : S = ⊤ := by
      have := Submodule.comap_map_mkQ W S
      rw [hmap, Submodule.comap_top, sup_eq_right.2 hWS] at this
      exact this.symm
    rw [CotangentSpace.span_image_eq_top_iff] at htop
    have e := congrArg (Submodule.map (maximalIdeal B).subtype) htop
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at e
    convert e using 2
    rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  · rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace B).1 inferInstance]
    have h1 := W.finrank_quotient_add_finrank
    have h2 : Module.finrank (ResidueField B) W = c := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [← h1, h2, add_comm]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealGenerators
