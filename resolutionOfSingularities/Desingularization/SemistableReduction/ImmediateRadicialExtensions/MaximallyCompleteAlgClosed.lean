import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgebraicClosureApproximation
import Desingularization.SemistableReduction.AbhyankarInequality.HenselizationConjugateIsometry
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace IsometryExtension

structure IsMaximallyCompleteAlgClosed (P : Type u) [NormedField P] : Prop where
  ac : IsAlgClosed P
  sph : Desingularization.AbsorbingWords.SphericallyComplete P
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r

def IsometryExtensionProperty : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P], IsMaximallyCompleteAlgClosed P → ∀ (M : Subfield P) (σ : M →+* P),
    (∀ x, ‖σ x‖ = ‖(x : P)‖) →
    ((Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.mk M < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∨
      Set.range σ = (M : Set P)) →
    ∃ g : P ≃+* P, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ x : M, g x = σ x

variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

lemma valuation_eq_norm (x : P) : ((NormedField.valuation (K := P) x : ℝ≥0) : ℝ) = ‖x‖ := rfl

theorem exists_isIsometryFixing_apply_eq_of_minpoly (hU : IsometryExtensionProperty.{u}) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (E : IntermediateField k P)
    (hG : LocalMonomialization.IsConjugateIsometric (NormedField.valuation (K := P)) E) (c c' : P) (hc : IsIntegral E c)
    (hc' : aeval c' (minpoly E c) = 0) :
    ∃ h : P ≃ₐ[k] P, IsIsometryFixing (E : Set P) h ∧ h c = c' := by
  haveI := hBig.ac
  let C := algebraicClosure E P
  haveI : IsAlgClosed C := IsAlgClosure.isAlgClosed E
  have hcC : c ∈ C := mem_algebraicClosure_iff.2 hc.isAlgebraic
  have hc'C : c' ∈ C := mem_algebraicClosure_iff.2 ⟨minpoly E c, minpoly.ne_zero hc, hc'⟩
  let x : C := ⟨c, hcC⟩
  let y : C := ⟨c', hc'C⟩
  have hmx : minpoly E x = minpoly E c := (IntermediateField.minpoly_eq x).symm ▸ rfl
  have hy : aeval y (minpoly E x) = 0 := by
    apply (algebraMap C P).injective
    rw [map_zero, hmx, ← aeval_algebraMap_apply]
    exact hc'
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := E) (E := C) (K := C)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) hy
  have hbij : Function.Bijective φ := by
    haveI : Module.IsTorsionFree E C := by
      set_option synthInstance.maxHeartbeats 400000 in infer_instance
    exact Algebra.IsAlgebraic.algHom_bijective φ
  have hφiso : ∀ z : C, ‖((φ z : C) : P)‖ = ‖(z : P)‖ := by
    intro z
    have hzI : IsIntegral E (z : P) := (mem_algebraicClosure_iff.1 z.2).isIntegral
    have hroot : aeval ((φ z : C) : P) (minpoly E (z : P)) = 0 := by
      rw [← IntermediateField.minpoly_eq z]
      show aeval (algebraMap C P (φ z)) _ = 0
      rw [aeval_algebraMap_apply, aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
    have := hG (z : P) ((φ z : C) : P) hzI hroot
    have h2 := congrArg (fun t : ℝ≥0 => (t : ℝ)) this
    simpa [valuation_eq_norm] using h2
  have hφE : ∀ e (he : e ∈ E), ((φ (algebraMap E C ⟨e, he⟩) : C) : P) = e := by
    intro e he; rw [φ.commutes]; rfl
  let σ : C.toSubfield →+* P := (algebraMap C P).comp (φ : C →+* C)
  have hσiso : ∀ z : C.toSubfield, ‖σ z‖ = ‖(z : P)‖ := fun z => hφiso z
  have hσrange : Set.range σ = (C.toSubfield : Set P) := by
    ext t; constructor
    · rintro ⟨z, rfl⟩; exact (φ z).2
    · intro ht
      obtain ⟨z, hz⟩ := hbij.2 (⟨t, ht⟩ : C)
      exact ⟨z, by simp [σ, hz]⟩
  obtain ⟨g, hgiso, hgσ⟩ := hU P ⟨hBig.ac, hBig.sph, hBig.onto⟩ C.toSubfield σ hσiso
    (Or.inr hσrange)
  have hgE : ∀ e ∈ E, g e = e := by
    intro e he
    have hmem : e ∈ C.toSubfield := (algebraicClosure E P).algebraMap_mem (⟨e, he⟩ : E)
    have := hgσ ⟨e, hmem⟩
    rw [this]
    exact hφE e he
  let h : P ≃ₐ[k] P := AlgEquiv.ofRingEquiv (f := g) (fun r => hgE _ (E.algebraMap_mem r))
  refine ⟨h, ⟨fun t => hgiso t, fun t ht => hgE t ht⟩, ?_⟩
  show g c = c'
  rw [hgσ ⟨c, hcC⟩]
  show ((φ x : C) : P) = c'
  rw [hφ]

end IsometryExtension
end Desingularization.SemistableReduction.AlgClosedValuedFields
