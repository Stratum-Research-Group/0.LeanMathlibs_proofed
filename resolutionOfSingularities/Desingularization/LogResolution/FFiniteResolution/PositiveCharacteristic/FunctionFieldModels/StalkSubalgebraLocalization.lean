import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SectionsSubalgebra
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def sectionsEquivSubalgebra (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) ≃+* sectionsSubalgebra M U hη :=
  RingEquiv.ofBijective ((sectionsToField M U hη).codRestrict (sectionsSubalgebra M U hη) (fun a => ⟨a, rfl⟩))
    ⟨fun a b h => sectionsToField_injective M U hη (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

theorem coe_sectionsEquivSubalgebra (U : S.Opens) (hη : genericPoint S ∈ U) (a : Γ(S, U)) :
    ((sectionsEquivSubalgebra M U hη a : sectionsSubalgebra M U hη) : K) = sectionsToField M U hη a := rfl

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem stalkSubalgebra_eq_localizationAt (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) :
    M.stalkSubalgebra (hU.fromSpec y) = localizationAt (sectionsSubalgebra M U (genericPoint_mem_of_mem hy)) (y.asIdeal.comap (sectionsEquivSubalgebra M U (genericPoint_mem_of_mem hy)).symm) := by
  ext r
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_localizationAt (Ideal.comap_isPrime _ _)]
  constructor
  · intro hr
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU y hy hr
    refine ⟨sectionsEquivSubalgebra M U _ a, sectionsEquivSubalgebra M U _ b, by simpa [Ideal.mem_comap] using hb, ?_⟩
    have hb0 : b ≠ 0 := fun h => hb (h ▸ y.asIdeal.zero_mem)
    rw [coe_sectionsEquivSubalgebra, coe_sectionsEquivSubalgebra, ← e, mul_div_cancel_right₀ _ (sectionsToField_ne_zero M _ hb0)]
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : (sectionsEquivSubalgebra M U (genericPoint_mem_of_mem hy)).symm b ∉ y.asIdeal := hb
    have h1 : ((b : sectionsSubalgebra M U (genericPoint_mem_of_mem hy)) : K) = sectionsToField M U (genericPoint_mem_of_mem hy) ((sectionsEquivSubalgebra M U (genericPoint_mem_of_mem hy)).symm b) := by
      rw [← coe_sectionsEquivSubalgebra, RingEquiv.apply_symm_apply]
    rw [div_eq_mul_inv, h1]
    exact mul_mem (sectionsSubalgebra_le_stalkSubalgebra M (fromSpec_mem hU y) a.2) (inv_sectionsToField_mem_stalkSubalgebra M hU y hy hb')

theorem stalkSubalgebra_mem_spec {x : S} (hx : x ∈ U) : M.stalkSubalgebra x ∈ spec (sectionsSubalgebra M U (genericPoint_mem_of_mem hx)) := by
  have key : ∀ z (hz : z ∈ U), z = x → M.stalkSubalgebra z ∈ spec (sectionsSubalgebra M U (genericPoint_mem_of_mem hz)) →
      M.stalkSubalgebra x ∈ spec (sectionsSubalgebra M U (genericPoint_mem_of_mem hx)) := by rintro z hz rfl h; exact h
  have hy := fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  exact key _ hy (hU.fromSpec_primeIdealOf ⟨x, hx⟩) ⟨_, Ideal.comap_isPrime _ _, stalkSubalgebra_eq_localizationAt M hU _ hy⟩

theorem exists_stalkSubalgebra_eq_of_mem_spec (hη : genericPoint S ∈ U) {R : Subalgebra k K} (hR : R ∈ spec (sectionsSubalgebra M U hη)) :
    ∃ x ∈ U, M.stalkSubalgebra x = R := by
  obtain ⟨P, hP, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨P.comap (sectionsEquivSubalgebra M U hη), Ideal.comap_isPrime _ _⟩
  refine ⟨hU.fromSpec y, fromSpec_mem hU y, ?_⟩
  rw [stalkSubalgebra_eq_localizationAt M hU y (fromSpec_mem hU y)]
  have : y.asIdeal.comap (sectionsEquivSubalgebra M U hη).symm = P := by
    ext b
    show (sectionsEquivSubalgebra M U hη).symm b ∈ P.comap (sectionsEquivSubalgebra M U hη) ↔ b ∈ P
    rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
  exact congrArg _ this

theorem exists_mul_eq_of_mem_stalkSubalgebra {x : S} (hx : x ∈ U) {r : K} (hr : r ∈ M.stalkSubalgebra x) :
    ∃ a b, b ≠ 0 ∧ r * sectionsToField M U (genericPoint_mem_of_mem hx) b = sectionsToField M U (genericPoint_mem_of_mem hx) a := by
  have key : ∀ z (hz : z ∈ U), z = x → r ∈ M.stalkSubalgebra z →
      (∃ a b, b ≠ 0 ∧ r * sectionsToField M U (genericPoint_mem_of_mem hz) b = sectionsToField M U (genericPoint_mem_of_mem hz) a) →
      ∃ a b, b ≠ 0 ∧ r * sectionsToField M U (genericPoint_mem_of_mem hx) b = sectionsToField M U (genericPoint_mem_of_mem hx) a := by rintro z hz rfl _ h; exact h
  have e := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have hy := fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  have hr' : r ∈ M.stalkSubalgebra (hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩)) := by rw [e]; exact hr
  refine key _ hy e hr' ?_
  obtain ⟨a, b, hb, e'⟩ := exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU _ hy hr'
  exact ⟨a, b, fun h => hb (h ▸ Ideal.zero_mem _), e'⟩

end
end SectionSubalgebras

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem functionFieldHom_mem_stalkSubalgebra_genericPoint (w : S.functionField) : M.φ w ∈ M.stalkSubalgebra (genericPoint S) := by
  have h : stalkToFunctionField (genericPoint S) = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  refine (mem_stalkSubalgebra M).2 ⟨w, ?_⟩
  simp only [stalkToField, RingHom.comp_apply, h]; rfl

theorem le_preimage_structureMorphism_top (U : S.Opens) : U ≤ M.s ⁻¹ᵁ ⊤ := fun _ _ => trivial

theorem sectionsToField_structureMorphism_appLE (U : S.Opens) (hη : genericPoint S ∈ U) (c : k) :
    sectionsToField M U hη ((M.s.appLE ⊤ U (le_preimage_structureMorphism_top M U)).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
      algebraMap k K c := by
  rw [← M.kcomp c, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, sectionsToField_map]
  rfl

theorem isIntegral_mono {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  letI : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.tower_top

theorem isAffineChart_sectionsSubalgebra {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U)
    (hN : ∀ x : S, ∀ z : K, IsIntegral (M.stalkSubalgebra x) z → z ∈ M.stalkSubalgebra x) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (sectionsSubalgebra M U hη) := by
  refine ⟨?_, ?_, ?_⟩
  · have hft : (M.s.appLE ⊤ U (le_preimage_structureMorphism_top M U)).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (le_preimage_structureMorphism_top M U)
    let ι : k →+* Γ(S, U) := (M.s.appLE ⊤ U (le_preimage_structureMorphism_top M U)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := fun t =>
      ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom t, by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl⟩
    have hι : ι.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ hsurj)
    letI : Algebra k Γ(S, U) := ι.toAlgebra
    haveI : Algebra.FiniteType k Γ(S, U) := hι
    let f : Γ(S, U) →ₐ[k] K := { sectionsToField M U hη with commutes' := fun c => sectionsToField_structureMorphism_appLE M U hη c }
    have hA : sectionsSubalgebra M U hη = f.range := by ext z; exact Iff.rfl
    rw [hA, ← Algebra.map_top]
    exact (Algebra.FiniteType.out).map f
  · intro z
    obtain ⟨w, rfl⟩ := M.bij.2 z
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_stalkSubalgebra M hU hη (functionFieldHom_mem_stalkSubalgebra_genericPoint M w)
    exact ⟨sectionsToField M U hη a, ⟨a, rfl⟩, sectionsToField M U hη b, ⟨b, rfl⟩, sectionsToField_ne_zero M _ hb,
      by rw [← e, mul_div_cancel_right₀ _ (sectionsToField_ne_zero M _ hb)]⟩
  · intro z hz
    have h1 : ∀ x (hx : x ∈ U), z ∈ spanIn (M.stalkSubalgebra x) {1} := fun x hx => by
      have hzx : z ∈ M.stalkSubalgebra x := hN x z (isIntegral_mono (sectionsSubalgebra_le_stalkSubalgebra M hx) hz)
      exact Submodule.mem_span_singleton.2 ⟨⟨z, hzx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (mem_span_sectionsSubalgebra_of_forall_mem_spanIn M hU hη h1)
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_one]; exact a.2

end SectionSubalgebras
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
