import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.SectionsToField
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
universe u

namespace IdealOfSections
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def sectionsEquivImage (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) ≃+* sectionImageSubalgebra M U hη :=
  RingEquiv.ofBijective ((sectionsToField M U hη).codRestrict (sectionImageSubalgebra M U hη) (fun a => ⟨a, rfl⟩))
    ⟨fun a b h => sectionsToField_injective M U hη (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

theorem coe_sectionsEquivImage_apply (U : S.Opens) (hη : genericPoint S ∈ U) (a : Γ(S, U)) :
    ((sectionsEquivImage M U hη a : sectionImageSubalgebra M U hη) : K) = sectionsToField M U hη a := rfl

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem point_fromSpec_eq_localizationAt (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) :
    M.point (hU.fromSpec y) = localizationAt (sectionImageSubalgebra M U (genericPoint_mem hy)) (y.asIdeal.comap (sectionsEquivImage M U (genericPoint_mem hy)).symm) := by
  ext r
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_localizationAt (Ideal.comap_isPrime _ _)]
  constructor
  · intro hr
    obtain ⟨a, b, hb, e⟩ := exists_fraction_not_mem_prime_of_mem_point M hU y hy hr
    refine ⟨sectionsEquivImage M U _ a, sectionsEquivImage M U _ b, by simpa [Ideal.mem_comap] using hb, ?_⟩
    have hb0 : b ≠ 0 := fun h => hb (h ▸ y.asIdeal.zero_mem)
    rw [coe_sectionsEquivImage_apply, coe_sectionsEquivImage_apply, ← e, mul_div_cancel_right₀ _ (sectionsToField_ne_zero M _ hb0)]
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : (sectionsEquivImage M U (genericPoint_mem hy)).symm b ∉ y.asIdeal := hb
    have h1 : ((b : sectionImageSubalgebra M U (genericPoint_mem hy)) : K) = sectionsToField M U (genericPoint_mem hy) ((sectionsEquivImage M U (genericPoint_mem hy)).symm b) := by
      rw [← coe_sectionsEquivImage_apply, RingEquiv.apply_symm_apply]
    rw [div_eq_mul_inv, h1]
    exact mul_mem (sectionImageSubalgebra_le_point M (fromSpec_mem hU y) a.2) (inv_sectionsToField_mem_point_of_not_mem M hU y hy hb')

theorem point_mem_spec_sectionImageSubalgebra {x : S} (hx : x ∈ U) : M.point x ∈ spec (sectionImageSubalgebra M U (genericPoint_mem hx)) := by
  have key : ∀ z (hz : z ∈ U), z = x → M.point z ∈ spec (sectionImageSubalgebra M U (genericPoint_mem hz)) →
      M.point x ∈ spec (sectionImageSubalgebra M U (genericPoint_mem hx)) := by rintro z hz rfl h; exact h
  have hy := fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  exact key _ hy (hU.fromSpec_primeIdealOf ⟨x, hx⟩) ⟨_, Ideal.comap_isPrime _ _, point_fromSpec_eq_localizationAt M hU _ hy⟩

theorem exists_point_eq_of_mem_spec (hη : genericPoint S ∈ U) {R : Subalgebra k K} (hR : R ∈ spec (sectionImageSubalgebra M U hη)) :
    ∃ x ∈ U, M.point x = R := by
  obtain ⟨P, hP, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨P.comap (sectionsEquivImage M U hη), Ideal.comap_isPrime _ _⟩
  refine ⟨hU.fromSpec y, fromSpec_mem hU y, ?_⟩
  rw [point_fromSpec_eq_localizationAt M hU y (fromSpec_mem hU y)]
  have : y.asIdeal.comap (sectionsEquivImage M U hη).symm = P := by
    ext b
    show (sectionsEquivImage M U hη).symm b ∈ P.comap (sectionsEquivImage M U hη) ↔ b ∈ P
    rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
  exact congrArg _ this

theorem exists_fraction_ne_zero_of_mem_point {x : S} (hx : x ∈ U) {r : K} (hr : r ∈ M.point x) :
    ∃ a b, b ≠ 0 ∧ r * sectionsToField M U (genericPoint_mem hx) b = sectionsToField M U (genericPoint_mem hx) a := by
  have key : ∀ z (hz : z ∈ U), z = x → r ∈ M.point z →
      (∃ a b, b ≠ 0 ∧ r * sectionsToField M U (genericPoint_mem hz) b = sectionsToField M U (genericPoint_mem hz) a) →
      ∃ a b, b ≠ 0 ∧ r * sectionsToField M U (genericPoint_mem hx) b = sectionsToField M U (genericPoint_mem hx) a := by rintro z hz rfl _ h; exact h
  have e := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have hy := fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  have hr' : r ∈ M.point (hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩)) := by rw [e]; exact hr
  refine key _ hy e hr' ?_
  obtain ⟨a, b, hb, e'⟩ := exists_fraction_not_mem_prime_of_mem_point M hU _ hy hr'
  exact ⟨a, b, fun h => hb (h ▸ Ideal.zero_mem _), e'⟩

end
end IdealOfSections

namespace IdealOfSections
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem functionFieldHom_mem_point_genericPoint (w : S.functionField) : M.φ w ∈ M.point (genericPoint S) := by
  have h : stalkToFunctionField (genericPoint S) = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  refine (mem_point_iff M).2 ⟨w, ?_⟩
  simp only [stalkToField, RingHom.comp_apply, h]; rfl

theorem le_structureMorphism_preimage_top (U : S.Opens) : U ≤ M.s ⁻¹ᵁ ⊤ := fun _ _ => trivial

theorem sectionsToField_algebraMap (U : S.Opens) (hη : genericPoint S ∈ U) (c : k) :
    sectionsToField M U hη ((M.s.appLE ⊤ U (le_structureMorphism_preimage_top M U)).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
      algebraMap k K c := by
  rw [← M.kcomp c, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, sectionsToField_map]
  rfl

theorem isIntegral_of_le {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  letI : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.tower_top

theorem isNormalAffineChart_sectionImageSubalgebra {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U)
    (hN : ∀ x : S, ∀ z : K, IsIntegral (M.point x) z → z ∈ M.point x) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (sectionImageSubalgebra M U hη) := by
  refine ⟨?_, ?_, ?_⟩
  · have hft : (M.s.appLE ⊤ U (le_structureMorphism_preimage_top M U)).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (le_structureMorphism_preimage_top M U)
    let ι : k →+* Γ(S, U) := (M.s.appLE ⊤ U (le_structureMorphism_preimage_top M U)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := fun t =>
      ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom t, by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl⟩
    have hι : ι.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ hsurj)
    letI : Algebra k Γ(S, U) := ι.toAlgebra
    haveI : Algebra.FiniteType k Γ(S, U) := hι
    let f : Γ(S, U) →ₐ[k] K := { sectionsToField M U hη with commutes' := fun c => sectionsToField_algebraMap M U hη c }
    have hA : sectionImageSubalgebra M U hη = f.range := by ext z; exact Iff.rfl
    rw [hA, ← Algebra.map_top]
    exact (Algebra.FiniteType.out).map f
  · intro z
    obtain ⟨w, rfl⟩ := M.bij.2 z
    obtain ⟨a, b, hb, e⟩ := exists_fraction_ne_zero_of_mem_point M hU hη (functionFieldHom_mem_point_genericPoint M w)
    exact ⟨sectionsToField M U hη a, ⟨a, rfl⟩, sectionsToField M U hη b, ⟨b, rfl⟩, sectionsToField_ne_zero M _ hb,
      by rw [← e, mul_div_cancel_right₀ _ (sectionsToField_ne_zero M _ hb)]⟩
  · intro z hz
    have h1 : ∀ x (hx : x ∈ U), z ∈ spanIn (M.point x) {1} := fun x hx => by
      have hzx : z ∈ M.point x := hN x z (isIntegral_of_le (sectionImageSubalgebra_le_point M hx) hz)
      exact Submodule.mem_span_singleton.2 ⟨⟨z, hzx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (mem_span_of_forall_mem_spanIn M hU hη h1)
    rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_one]; exact a.2

end IdealOfSections
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
