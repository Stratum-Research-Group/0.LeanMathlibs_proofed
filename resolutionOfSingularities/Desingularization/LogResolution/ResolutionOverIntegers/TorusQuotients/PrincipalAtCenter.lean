import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.InvariantOpenBlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_radical_of_subset {R : Subalgebra k K} {S : Set K} {g : K} (hg : g ∈ R) (h : S ⊆ radicalIn R {g}) :
    spanIn R S ⊆ radicalIn R {g} := by
  let I : Ideal R := (Ideal.span {(⟨g, hg⟩ : R)}).radical
  have key : ∀ x : R, (x : K) ∈ radicalIn R {g} ↔ x ∈ I := by
    intro x
    constructor
    · rintro ⟨-, n, hn⟩
      obtain ⟨a, ha, e⟩ := mem_spanIn_singleton_iff.1 hn
      refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, Subtype.ext ?_⟩⟩
      simp [e]
    · rintro ⟨n, hn⟩
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hn
      refine ⟨x.2, n, mem_spanIn_singleton_iff.2 ⟨a, a.2, ?_⟩⟩
      have := congrArg Subtype.val ha
      simpa using this.symm
  intro f hf
  refine Submodule.span_induction (p := fun x _ => x ∈ radicalIn R {g}) (fun y hy => h hy) ?_ ?_ ?_ hf
  · exact (key 0).2 I.zero_mem
  · rintro a b _ _ ha hb
    have := (key (⟨a, ha.1⟩ + ⟨b, hb.1⟩)).2 (I.add_mem ((key ⟨a, ha.1⟩).1 ha) ((key ⟨b, hb.1⟩).1 hb))
    simpa using this
  · rintro a b _ hb
    have := (key (a * ⟨b, hb.1⟩)).2 (I.mul_mem_left a ((key ⟨b, hb.1⟩).1 hb))
    simpa [Subalgebra.smul_def] using this

theorem mem_radical_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {g f : K} (h : f ∈ radicalIn R {g}) : f ∈ radicalIn R' {g} := by
  obtain ⟨hf, n, hn⟩ := h
  obtain ⟨a, ha, e⟩ := mem_spanIn_singleton_iff.1 hn
  exact ⟨hle hf, n, mem_spanIn_singleton_iff.2 ⟨a, hle ha, e⟩⟩

theorem isLogRegularPrincipal_of_isStrictNormalCrossingsPrincipal {π : IdealSheaf k K} {R : Subalgebra k K} (h : IsStrictNormalCrossingsPrincipal π R) : IsLogRegularPrincipal π R := by
  obtain ⟨⟨C, -⟩, hp⟩ := h
  exact ⟨⟨C⟩, hp⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
