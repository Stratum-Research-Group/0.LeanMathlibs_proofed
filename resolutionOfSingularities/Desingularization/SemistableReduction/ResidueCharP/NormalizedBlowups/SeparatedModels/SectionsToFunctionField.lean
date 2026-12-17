import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.FunctionFieldModels.DominationByValuationRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace SectionsImage

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem genericPoint_mem_of_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

theorem stalkToFunctionField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    (stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom a) = (S.presheaf.germ U (genericPoint S) (genericPoint_mem_of_mem hx)).hom a := by
  rw [stalkToFunctionField, ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
end

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (stalkToFunctionField x).hom

noncomputable def sectionsToField (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) hη).hom

theorem stalkToField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    stalkToField M x ((S.presheaf.germ U x hx).hom a) = sectionsToField M U (genericPoint_mem_of_mem hx) a := by
  simp only [stalkToField, sectionsToField, RingHom.comp_apply]; rw [stalkToFunctionField_germ]

theorem sectionsToField_injective (U : S.Opens) (hη : genericPoint S ∈ U) : Function.Injective (sectionsToField M U hη) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ hη)

theorem sectionsToField_restrict {U V : S.Opens} (h : V ≤ U) (hη : genericPoint S ∈ V) (a : Γ(S, U)) :
    sectionsToField M V hη ((S.presheaf.map (homOfLE h).op).hom a) = sectionsToField M U (h hη) a := by
  simp only [sectionsToField, RingHom.comp_apply]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

theorem algebraMap_mem_range_sectionsToField (U : S.Opens) (hη : genericPoint S ∈ U) (c : vk.integer) :
    algebraMap k K c ∈ (sectionsToField M U hη).range := by
  obtain ⟨a, ha⟩ := M.kinG c
  rw [← ha]
  refine ⟨(S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom a, ?_⟩
  rw [sectionsToField_restrict M le_top hη]; rfl

noncomputable def sectionsImage (U : S.Opens) (hη : genericPoint S ∈ U) : Subalgebra vk.integer K :=
  { (sectionsToField M U hη).range with algebraMap_mem' := algebraMap_mem_range_sectionsToField M U hη }

theorem mem_sectionsImage_iff {U : S.Opens} {hη : genericPoint S ∈ U} {y : K} : y ∈ sectionsImage M U hη ↔ ∃ a, sectionsToField M U hη a = y := Iff.rfl

theorem mem_stalkSubalgebra_iff {x : S} {y : K} : y ∈ M.stalkSubalgebra x ↔ ∃ z, stalkToField M x z = y := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨z, rfl⟩ := hy; exact ⟨z, rfl⟩
    | algebraMap c => exact M.kin x c
    | add a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z + w, map_add _ _ _⟩
    | mul a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z * w, map_mul _ _ _⟩
  · rintro ⟨z, rfl⟩; exact Algebra.subset_adjoin ⟨z, rfl⟩

theorem sectionsToField_mem_stalkSubalgebra {U : S.Opens} {x : S} (hx : x ∈ U) (a : Γ(S, U)) : sectionsToField M U (genericPoint_mem_of_mem hx) a ∈ M.stalkSubalgebra x :=
  (mem_stalkSubalgebra_iff M).2 ⟨_, stalkToField_germ M x U hx a⟩

theorem sectionsImage_le_stalkSubalgebra {U : S.Opens} {x : S} (hx : x ∈ U) : sectionsImage M U (genericPoint_mem_of_mem hx) ≤ M.stalkSubalgebra x := by
  rintro y ⟨a, rfl⟩; exact sectionsToField_mem_stalkSubalgebra M hx a

end SectionsImage

namespace SectionsImage
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

theorem sectionsToField_ne_zero {U : S.Opens} (hη : genericPoint S ∈ U) {b : Γ(S, U)} (hb : b ≠ 0) : sectionsToField M U hη b ≠ 0 :=
  fun h => hb (sectionsToField_injective M U hη (h.trans (map_zero _).symm))

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem fromSpec_mem (y : PrimeSpectrum Γ(S, U)) : hU.fromSpec y ∈ U :=
  hU.range_fromSpec.subset ⟨y, rfl⟩

theorem exists_mul_eq_of_mem_stalkSubalgebra_fromSpec (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {r : K}
    (hr : r ∈ M.stalkSubalgebra (hU.fromSpec y)) :
    ∃ a b, b ∉ y.asIdeal ∧ r * sectionsToField M U (genericPoint_mem_of_mem hy) b = sectionsToField M U (genericPoint_mem_of_mem hy) a := by
  obtain ⟨z, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hr
  have hL := hU.isLocalization_stalk' y hy
  obtain ⟨⟨a, b⟩, e⟩ := hL.toIsLocalizationMap.surj z
  have e' : z * (S.presheaf.germ U _ hy).hom b = (S.presheaf.germ U _ hy).hom a := e
  refine ⟨a, b, b.2, ?_⟩
  rw [← stalkToField_germ M _ U hy, ← stalkToField_germ M _ U hy, ← map_mul, e']

theorem inv_mem_stalkSubalgebra_fromSpec (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {b : Γ(S, U)} (hb : b ∉ y.asIdeal) :
    (sectionsToField M U (genericPoint_mem_of_mem hy) b)⁻¹ ∈ M.stalkSubalgebra (hU.fromSpec y) := by
  have hL := hU.isLocalization_stalk' y hy
  have hu : IsUnit ((S.presheaf.germ U _ hy).hom b) := hL.toIsLocalizationMap.map_units ⟨b, hb⟩
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine (mem_stalkSubalgebra_iff M).2 ⟨w, ?_⟩
  have := congrArg (stalkToField M _) hw
  rw [map_mul, map_one, stalkToField_germ] at this
  exact (inv_eq_of_mul_eq_one_right this).symm

theorem mem_span_sectionsImage_of_forall (hη : genericPoint S ∈ U) {T : Set K} {r : K}
    (h : ∀ x (hx : x ∈ U), r ∈ span (M.stalkSubalgebra x) T) : r ∈ Submodule.span (sectionsImage M U hη) T := by
  set N := Submodule.span (sectionsImage M U hη) T
  let c : Ideal Γ(S, U) :=
    { carrier := {b | sectionsToField M U hη b * r ∈ N}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add, add_mul] at *; exact N.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] at *
        exact N.smul_mem (⟨sectionsToField M U hη a, ⟨a, rfl⟩⟩ : sectionsImage M U hη) hb }
  by_contra hr
  have hc : c ≠ ⊤ := fun e => hr (by
    have h1 : (1 : Γ(S, U)) ∈ c := e ▸ Submodule.mem_top
    simpa [c] using h1)
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal c hc
  let y : PrimeSpectrum Γ(S, U) := ⟨m, hm.isPrime⟩
  have hy : hU.fromSpec y ∈ U := fromSpec_mem hU y
  have h1m : (1 : Γ(S, U)) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have key : ∀ w ∈ Submodule.span (M.stalkSubalgebra (hU.fromSpec y)) T, ∃ b ∉ m, sectionsToField M U hη b * w ∈ N := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem t ht => exact ⟨1, h1m, by simpa using Submodule.subset_span ht⟩
    | zero => exact ⟨1, h1m, by simp⟩
    | add w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨b₁, hb₁, e₁⟩ := ih₁; obtain ⟨b₂, hb₂, e₂⟩ := ih₂
      refine ⟨b₁ * b₂, fun h => (hm.isPrime.mem_or_mem h).elim hb₁ hb₂, ?_⟩
      have : sectionsToField M U hη (b₁ * b₂) * (w₁ + w₂) =
          sectionsToField M U hη b₂ * (sectionsToField M U hη b₁ * w₁) + sectionsToField M U hη b₁ * (sectionsToField M U hη b₂ * w₂) := by rw [map_mul]; ring
      rw [this]
      exact N.add_mem (N.smul_mem (⟨_, ⟨b₂, rfl⟩⟩ : sectionsImage M U hη) e₁) (N.smul_mem (⟨_, ⟨b₁, rfl⟩⟩ : sectionsImage M U hη) e₂)
    | smul s w _ ih =>
      obtain ⟨b, hb, e⟩ := ih
      obtain ⟨a', b', hb', e'⟩ := exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU y hy s.2
      refine ⟨b' * b, fun h => (hm.isPrime.mem_or_mem h).elim hb' hb, ?_⟩
      have : sectionsToField M U hη (b' * b) * (s • w) = sectionsToField M U hη a' * (sectionsToField M U hη b * w) := by
        rw [map_mul, ← e', Subalgebra.smul_def]; ring
      rw [this]
      exact N.smul_mem (⟨_, ⟨a', rfl⟩⟩ : sectionsImage M U hη) e
  obtain ⟨b, hb, hbr⟩ := key r (h _ hy)
  exact hb (hcm hbr)

end
end SectionsImage
end Desingularization.SemistableReduction.BlowupModels
