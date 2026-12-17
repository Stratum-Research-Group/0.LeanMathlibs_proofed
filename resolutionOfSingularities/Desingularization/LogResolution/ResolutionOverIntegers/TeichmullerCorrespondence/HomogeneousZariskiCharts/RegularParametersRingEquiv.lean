import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncIffRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocalRingCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

theorem isPartOfRegularSystemOfParameters_map_ringEquiv {A B : Type u} [CommRing A] [CommRing B] [IsRegularLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) {s : ℕ} (x : Fin s → A) (hx : IsPartOfRegularSystemOfParameters x) : IsPartOfRegularSystemOfParameters (fun l => e (x l)) := by
  classical
  haveI : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  obtain ⟨c, y, -, hspan, hdim⟩ := SncPrincipalIffRegularMonomial.exists_complement_of_isPartOfRegularSystemOfParameters x hx
  let z : Fin s ⊕ Fin c → B := Sum.elim (fun l => e (x l)) (fun j => e (y j))
  have hz : Ideal.span (Set.range z) = maximalIdeal B := by
    rw [Set.Sum.elim_range, ← map_ringEquiv_maximalIdeal e, ← hspan, Ideal.map_span, Set.image_union,
      ← Set.range_comp, ← Set.range_comp]
    rfl
  have hzm : ∀ i, z i ∈ maximalIdeal B := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hdim' : ringKrullDim B = ((Fintype.card (Fin s ⊕ Fin c) : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv e, hdim]; simp
  have hlin := MonomialDegreeIdeal.linearIndependent_toCotangent_of_span_eq_maximalIdeal z hzm hz hdim'
  exact ⟨fun l => hzm (Sum.inl l), hlin.comp Sum.inl Sum.inl_injective⟩

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem spanIn_singleton_subset_of_mem_span {R : Subalgebra Λ K} {a b : R} (h : a ∈ Ideal.span {b}) :
    spanIn R {(a : K)} ⊆ spanIn R {(b : K)} := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp h
  intro z hz
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine Submodule.mem_span_singleton.mpr ⟨t * r, ?_⟩
  simp only [Subalgebra.smul_def]
  push_cast
  ring

theorem spanIn_singleton_eq_of_span_eq {R : Subalgebra Λ K} {a b : R} (h : Ideal.span {a} = Ideal.span {b}) :
    spanIn R {(a : K)} = spanIn R {(b : K)} :=
  Set.Subset.antisymm (spanIn_singleton_subset_of_mem_span (h ▸ Ideal.mem_span_singleton_self a))
    (spanIn_singleton_subset_of_mem_span (h.symm ▸ Ideal.mem_span_singleton_self b))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
