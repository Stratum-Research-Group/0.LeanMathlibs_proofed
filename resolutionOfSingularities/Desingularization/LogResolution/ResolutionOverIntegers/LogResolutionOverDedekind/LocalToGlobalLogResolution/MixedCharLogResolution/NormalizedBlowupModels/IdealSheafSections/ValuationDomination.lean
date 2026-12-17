import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalizedBlowupConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.RegularStalk
import Mathlib.RingTheory.Valuation.LocalSubring
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace LocalPointDomination

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spec_self (A : Subalgebra k K) [IsLocalRing A] : A ∈ spec A := by
  refine ⟨IsLocalRing.maximalIdeal A, inferInstance, le_antisymm ?_ ?_⟩
  · intro a ha
    exact Algebra.subset_adjoin (Or.inl ha)
  · refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hz
    · have hu : IsUnit b := by
        by_contra h
        exact hb ((IsLocalRing.mem_maximalIdeal b).mpr h)
      obtain ⟨u, rfl⟩ := hu
      have h1 : ((u : A) : K) * ((↑u⁻¹ : A) : K) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [inv_eq_of_mul_eq_one_right h1]
      exact (↑u⁻¹ : A).2

theorem isLocalRing_of_mem_spec_self (O : Subalgebra k K) (h : O ∈ spec O) : IsLocalRing O := by
  obtain ⟨p, hp, hO⟩ := h
  have hunit : ∀ b : O, b ∉ p → IsUnit b := by
    intro b hb
    have hb0 : (b : K) ≠ 0 := by
      intro h0
      apply hb
      have hb' : b = 0 := Subtype.ext h0
      rw [hb']
      exact p.zero_mem
    have hinv : (b : K)⁻¹ ∈ O := by
      have hl : (b : K)⁻¹ ∈ localizationAt O p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      exact (SetLike.ext_iff.mp hO _).mpr hl
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : O) ?_
    apply Subtype.ext
    simp [hb0]
  have hsub : ∀ a : O, ¬ IsUnit a → a ∈ p := fun a ha => by
    by_contra h'
    exact ha (hunit a h')
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb hu
  exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p (p.add_mem (hsub a ha) (hsub b hb)) hu)

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates C B) (h2 : Dominates B A) :
    Dominates C A :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (A : Subalgebra k K) : Dominates A A := ⟨le_rfl, subset_rfl⟩

theorem exists_valuationSubalgebra_dominates (O : Subalgebra k K) [IsLocalRing O] :
    ∃ V : Subalgebra k K, (∀ z : K, z ∈ V ∨ z⁻¹ ∈ V) ∧ Dominates V O := by
  let L : LocalSubring K := @LocalSubring.mk K _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : K, z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) :=
    IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K) = 1 := by
    have hwm := congrArg Subtype.val w.mul_inv
    rw [hw] at hwm
    simpa using hwm
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

end

end LocalPointDomination

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel
