import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FunctionFieldModels.DominationByValuationRing
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace SectionsSubalgebra

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem genericPoint_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

theorem stalkToFunctionField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom a) = (S.presheaf.germ U (genericPoint S) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx)).hom a := by
  rw [Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField, ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
end

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom

noncomputable def sectionsToField (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) hη).hom

theorem stalkToField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x ((S.presheaf.germ U x hx).hom a) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx) a := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField, RingHom.comp_apply]; rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToFunctionField_germ]

theorem sectionsToField_injective (U : S.Opens) (hη : genericPoint S ∈ U) : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ hη)

theorem sectionsToField_restrict {U V : S.Opens} (h : V ≤ U) (hη : genericPoint S ∈ V) (a : Γ(S, U)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M V hη ((S.presheaf.map (homOfLE h).op).hom a) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (h hη) a := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField, RingHom.comp_apply]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

theorem algebraMap_mem_range_sectionsToField (U : S.Opens) (hη : genericPoint S ∈ U) (c : k) :
    algebraMap k K c ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη).range := by
  obtain ⟨a, ha⟩ := M.kinG c
  rw [← ha]
  refine ⟨(S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom a, ?_⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_restrict M le_top hη]; rfl

noncomputable def sectionsSubalgebra (U : S.Opens) (hη : genericPoint S ∈ U) : Subalgebra k K :=
  { (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη).range with algebraMap_mem' := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.algebraMap_mem_range_sectionsToField M U hη }

theorem mem_stalkSubalgebra_iff {x : S} {y : K} : y ∈ M.stalkSubalgebra x ↔ ∃ z, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M x z = y := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨z, rfl⟩ := hy; exact ⟨z, rfl⟩
    | algebraMap c => exact M.kin x c
    | add a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z + w, map_add _ _ _⟩
    | mul a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z * w, map_mul _ _ _⟩
  · rintro ⟨z, rfl⟩; exact Algebra.subset_adjoin ⟨z, rfl⟩

theorem sectionsToField_mem_stalkSubalgebra {U : S.Opens} {x : S} (hx : x ∈ U) (a : Γ(S, U)) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx) a ∈ M.stalkSubalgebra x :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).2 ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ M x U hx a⟩

theorem sectionsSubalgebra_le_stalkSubalgebra {U : S.Opens} {x : S} (hx : x ∈ U) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx) ≤ M.stalkSubalgebra x := by
  rintro y ⟨a, rfl⟩; exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_mem_stalkSubalgebra M hx a

end SectionsSubalgebra

namespace SectionsSubalgebra
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

theorem sectionsToField_ne_zero {U : S.Opens} (hη : genericPoint S ∈ U) {b : Γ(S, U)} (hb : b ≠ 0) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b ≠ 0 :=
  fun h => hb (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_injective M U hη (h.trans (map_zero _).symm))

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem fromSpec_mem (y : PrimeSpectrum Γ(S, U)) : hU.fromSpec y ∈ U :=
  hU.range_fromSpec.subset ⟨y, rfl⟩

theorem exists_mul_eq_of_mem_stalkSubalgebra_fromSpec (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {r : K}
    (hr : r ∈ M.stalkSubalgebra (hU.fromSpec y)) :
    ∃ a b, b ∉ y.asIdeal ∧ r * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy) b = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy) a := by
  obtain ⟨z, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).1 hr
  have hL := hU.isLocalization_stalk' y hy
  obtain ⟨⟨a, b⟩, e⟩ := hL.toIsLocalizationMap.surj z
  have e' : z * (S.presheaf.germ U _ hy).hom b = (S.presheaf.germ U _ hy).hom a := e
  refine ⟨a, b, b.2, ?_⟩
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ M _ U hy, ← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ M _ U hy, ← map_mul, e']

theorem inv_mem_stalkSubalgebra (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {b : Γ(S, U)} (hb : b ∉ y.asIdeal) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy) b)⁻¹ ∈ M.stalkSubalgebra (hU.fromSpec y) := by
  have hL := hU.isLocalization_stalk' y hy
  have hu : IsUnit ((S.presheaf.germ U _ hy).hom b) := hL.toIsLocalizationMap.map_units ⟨b, hb⟩
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).2 ⟨w, ?_⟩
  have := congrArg (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M _) hw
  rw [map_mul, map_one, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ] at this
  exact (inv_eq_of_mul_eq_one_right this).symm

theorem mem_span_of_forall_mem_spanIn (hη : genericPoint S ∈ U) {T : Set K} {r : K}
    (h : ∀ x (hx : x ∈ U), r ∈ Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) T) : r ∈ Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) T := by
  set N := Submodule.span (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) T
  let c : Ideal Γ(S, U) :=
    { carrier := {b | sectionsToField M U hη b * r ∈ N}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add, add_mul] at *; exact N.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] at *
        exact N.smul_mem (⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη a, ⟨a, rfl⟩⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) hb }
  by_contra hr
  have hc : c ≠ ⊤ := fun e => hr (by
    have h1 : (1 : Γ(S, U)) ∈ c := e ▸ Submodule.mem_top
    simpa [c] using h1)
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal c hc
  let y : PrimeSpectrum Γ(S, U) := ⟨m, hm.isPrime⟩
  have hy : hU.fromSpec y ∈ U := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.fromSpec_mem hU y
  have h1m : (1 : Γ(S, U)) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have key : ∀ w ∈ Submodule.span (M.stalkSubalgebra (hU.fromSpec y)) T, ∃ b ∉ m, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b * w ∈ N := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem t ht => exact ⟨1, h1m, by simpa using Submodule.subset_span ht⟩
    | zero => exact ⟨1, h1m, by simp⟩
    | add w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨b₁, hb₁, e₁⟩ := ih₁; obtain ⟨b₂, hb₂, e₂⟩ := ih₂
      refine ⟨b₁ * b₂, fun h => (hm.isPrime.mem_or_mem h).elim hb₁ hb₂, ?_⟩
      have : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (b₁ * b₂) * (w₁ + w₂) =
          Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b₂ * (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b₁ * w₁) + Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b₁ * (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b₂ * w₂) := by rw [map_mul]; ring
      rw [this]
      exact N.add_mem (N.smul_mem (⟨_, ⟨b₂, rfl⟩⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) e₁) (N.smul_mem (⟨_, ⟨b₁, rfl⟩⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) e₂)
    | smul s w _ ih =>
      obtain ⟨b, hb, e⟩ := ih
      obtain ⟨a', b', hb', e'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU y hy s.2
      refine ⟨b' * b, fun h => (hm.isPrime.mem_or_mem h).elim hb' hb, ?_⟩
      have : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (b' * b) * (s • w) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη a' * (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη b * w) := by
        rw [map_mul, ← e', Subalgebra.smul_def]; ring
      rw [this]
      exact N.smul_mem (⟨_, ⟨a', rfl⟩⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) e
  obtain ⟨b, hb, hbr⟩ := key r (h _ hy)
  exact hb (hcm hbr)

end
end SectionsSubalgebra
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
