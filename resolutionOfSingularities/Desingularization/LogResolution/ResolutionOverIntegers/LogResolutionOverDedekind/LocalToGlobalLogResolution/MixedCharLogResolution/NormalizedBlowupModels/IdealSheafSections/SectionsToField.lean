import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DominatedPointDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalizedBlowupBlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.NormalizedBlowupPropositions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
universe u

namespace IdealOfSections

section
variable {S : Scheme.{u}} [IsIntegral S]

theorem genericPoint_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

theorem stalkToFunctionField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    (stalkToFunctionField x).hom ((S.presheaf.germ U x hx).hom a) = (S.presheaf.germ U (genericPoint S) (genericPoint_mem hx)).hom a := by
  rw [stalkToFunctionField, ← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
end

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (stalkToFunctionField x).hom

noncomputable def sectionsToField (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) hη).hom

theorem stalkToField_germ (x : S) (U : S.Opens) (hx : x ∈ U) (a : Γ(S, U)) :
    stalkToField M x ((S.presheaf.germ U x hx).hom a) = sectionsToField M U (genericPoint_mem hx) a := by
  simp only [stalkToField, sectionsToField, RingHom.comp_apply]; rw [stalkToFunctionField_germ]

theorem sectionsToField_injective (U : S.Opens) (hη : genericPoint S ∈ U) : Function.Injective (sectionsToField M U hη) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ hη)

theorem sectionsToField_map {U V : S.Opens} (h : V ≤ U) (hη : genericPoint S ∈ V) (a : Γ(S, U)) :
    sectionsToField M V hη ((S.presheaf.map (homOfLE h).op).hom a) = sectionsToField M U (h hη) a := by
  simp only [sectionsToField, RingHom.comp_apply]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

theorem algebraMap_mem_range_sectionsToField (U : S.Opens) (hη : genericPoint S ∈ U) (c : k) :
    algebraMap k K c ∈ (sectionsToField M U hη).range := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom
    (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  rw [sectionsToField_map M le_top hη]; rfl

noncomputable def sectionImageSubalgebra (U : S.Opens) (hη : genericPoint S ∈ U) : Subalgebra k K :=
  { (sectionsToField M U hη).range with algebraMap_mem' := algebraMap_mem_range_sectionsToField M U hη }

theorem mem_point_iff {x : S} {y : K} : y ∈ M.point x ↔ ∃ z, stalkToField M x z = y := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨z, rfl⟩ := hy; exact ⟨z, rfl⟩
    | algebraMap c =>
      rw [← M.kcomp c]
      exact ⟨(S.presheaf.germ ⊤ x (show x ∈ (⊤ : S.Opens) from trivial)).hom
        (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)),
        (stalkToField_germ M x ⊤ (show x ∈ (⊤ : S.Opens) from trivial) _).trans rfl⟩
    | add a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z + w, map_add _ _ _⟩
    | mul a b _ _ ha hb => obtain ⟨z, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; exact ⟨z * w, map_mul _ _ _⟩
  · rintro ⟨z, rfl⟩; exact Algebra.subset_adjoin ⟨z, rfl⟩

theorem sectionsToField_mem_point {U : S.Opens} {x : S} (hx : x ∈ U) (a : Γ(S, U)) : sectionsToField M U (genericPoint_mem hx) a ∈ M.point x :=
  (mem_point_iff M).2 ⟨_, stalkToField_germ M x U hx a⟩

theorem sectionImageSubalgebra_le_point {U : S.Opens} {x : S} (hx : x ∈ U) : sectionImageSubalgebra M U (genericPoint_mem hx) ≤ M.point x := by
  rintro y ⟨a, rfl⟩; exact sectionsToField_mem_point M hx a

end IdealOfSections

namespace IdealOfSections
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem sectionsToField_ne_zero {U : S.Opens} (hη : genericPoint S ∈ U) {b : Γ(S, U)} (hb : b ≠ 0) : sectionsToField M U hη b ≠ 0 :=
  fun h => hb (sectionsToField_injective M U hη (h.trans (map_zero _).symm))

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem fromSpec_mem (y : PrimeSpectrum Γ(S, U)) : hU.fromSpec y ∈ U :=
  hU.range_fromSpec.subset ⟨y, rfl⟩

theorem exists_fraction_not_mem_prime_of_mem_point (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {r : K}
    (hr : r ∈ M.point (hU.fromSpec y)) :
    ∃ a b, b ∉ y.asIdeal ∧ r * sectionsToField M U (genericPoint_mem hy) b = sectionsToField M U (genericPoint_mem hy) a := by
  obtain ⟨z, rfl⟩ := (mem_point_iff M).1 hr
  have hL := hU.isLocalization_stalk' y hy
  obtain ⟨⟨a, b⟩, e⟩ := hL.toIsLocalizationMap.surj z
  have e' : z * (S.presheaf.germ U _ hy).hom b = (S.presheaf.germ U _ hy).hom a := e
  refine ⟨a, b, b.2, ?_⟩
  rw [← stalkToField_germ M _ U hy, ← stalkToField_germ M _ U hy, ← map_mul, e']

theorem inv_sectionsToField_mem_point_of_not_mem (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) {b : Γ(S, U)} (hb : b ∉ y.asIdeal) :
    (sectionsToField M U (genericPoint_mem hy) b)⁻¹ ∈ M.point (hU.fromSpec y) := by
  have hL := hU.isLocalization_stalk' y hy
  have hu : IsUnit ((S.presheaf.germ U _ hy).hom b) := hL.toIsLocalizationMap.map_units ⟨b, hb⟩
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine (mem_point_iff M).2 ⟨w, ?_⟩
  have := congrArg (stalkToField M _) hw
  rw [map_mul, map_one, stalkToField_germ] at this
  exact (inv_eq_of_mul_eq_one_right this).symm

theorem mem_span_of_forall_mem_spanIn (hη : genericPoint S ∈ U) {T : Set K} {r : K}
    (h : ∀ x (hx : x ∈ U), r ∈ spanIn (M.point x) T) : r ∈ Submodule.span (sectionImageSubalgebra M U hη) T := by
  set N := Submodule.span (sectionImageSubalgebra M U hη) T
  let c : Ideal Γ(S, U) :=
    { carrier := {b | sectionsToField M U hη b * r ∈ N}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add, add_mul] at *; exact N.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] at *
        exact N.smul_mem (⟨sectionsToField M U hη a, ⟨a, rfl⟩⟩ : sectionImageSubalgebra M U hη) hb }
  by_contra hr
  have hc : c ≠ ⊤ := fun e => hr (by
    have h1 : (1 : Γ(S, U)) ∈ c := e ▸ Submodule.mem_top
    simpa [c] using h1)
  obtain ⟨m, hm, hcm⟩ := Ideal.exists_le_maximal c hc
  let y : PrimeSpectrum Γ(S, U) := ⟨m, hm.isPrime⟩
  have hy : hU.fromSpec y ∈ U := fromSpec_mem hU y
  have h1m : (1 : Γ(S, U)) ∉ m := fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have key : ∀ w ∈ Submodule.span (M.point (hU.fromSpec y)) T, ∃ b ∉ m, sectionsToField M U hη b * w ∈ N := by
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
      exact N.add_mem (N.smul_mem (⟨_, ⟨b₂, rfl⟩⟩ : sectionImageSubalgebra M U hη) e₁) (N.smul_mem (⟨_, ⟨b₁, rfl⟩⟩ : sectionImageSubalgebra M U hη) e₂)
    | smul s w _ ih =>
      obtain ⟨b, hb, e⟩ := ih
      obtain ⟨a', b', hb', e'⟩ := exists_fraction_not_mem_prime_of_mem_point M hU y hy s.2
      refine ⟨b' * b, fun h => (hm.isPrime.mem_or_mem h).elim hb' hb, ?_⟩
      have : sectionsToField M U hη (b' * b) * (s • w) = sectionsToField M U hη a' * (sectionsToField M U hη b * w) := by
        rw [map_mul, ← e', Subalgebra.smul_def]; ring
      rw [this]
      exact N.smul_mem (⟨_, ⟨a', rfl⟩⟩ : sectionImageSubalgebra M U hη) e
  obtain ⟨b, hb, hbr⟩ := key r (h _ hy)
  exact hb (hcm hbr)

end
end IdealOfSections
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
