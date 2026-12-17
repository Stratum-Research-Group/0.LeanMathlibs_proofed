import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SectionsSubalgebra
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace SectionsSubalgebra
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

noncomputable def sectionsEquivSubalgebra (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) ≃+* Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη :=
  RingEquiv.ofBijective ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη).codRestrict (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) (fun a => ⟨a, rfl⟩))
    ⟨fun a b h => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_injective M U hη (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

theorem coe_sectionsEquivSubalgebra (U : S.Opens) (hη : genericPoint S ∈ U) (a : Γ(S, U)) :
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U hη a : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) : K) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη a := rfl

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem stalkSubalgebra_fromSpec_eq_localizationAt (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) :
    M.stalkSubalgebra (hU.fromSpec y) = Desingularization.LogRegularModels.localizationAt (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy)) (y.asIdeal.comap (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy)).symm) := by
  ext r
  rw [Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff (Ideal.comap_isPrime _ _)]
  constructor
  · intro hr
    obtain ⟨a, b, hb, e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU y hy hr
    refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U _ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U _ b, by simpa [Ideal.mem_comap] using hb, ?_⟩
    have hb0 : b ≠ 0 := fun h => hb (h ▸ y.asIdeal.zero_mem)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.coe_sectionsEquivSubalgebra, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.coe_sectionsEquivSubalgebra, ← e, mul_div_cancel_right₀ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_ne_zero M _ hb0)]
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy)).symm b ∉ y.asIdeal := hb
    have h1 : ((b : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy)) : K) = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy) ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy)).symm b) := by
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.coe_sectionsEquivSubalgebra, RingEquiv.apply_symm_apply]
    rw [div_eq_mul_inv, h1]
    exact mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra_le_stalkSubalgebra M (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.fromSpec_mem hU y) a.2) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.inv_mem_stalkSubalgebra M hU y hy hb')

theorem stalkSubalgebra_mem_spec {x : S} (hx : x ∈ U) : M.stalkSubalgebra x ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx)) := by
  have key : ∀ z (hz : z ∈ U), z = x → M.stalkSubalgebra z ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hz)) →
      M.stalkSubalgebra x ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx)) := by rintro z hz rfl h; exact h
  have hy := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  exact key _ hy (hU.fromSpec_primeIdealOf ⟨x, hx⟩) ⟨_, Ideal.comap_isPrime _ _, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkSubalgebra_fromSpec_eq_localizationAt M hU _ hy⟩

theorem exists_stalkSubalgebra_eq_of_mem_spec (hη : genericPoint S ∈ U) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη)) :
    ∃ x ∈ U, M.stalkSubalgebra x = R := by
  obtain ⟨P, hP, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨P.comap (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U hη), Ideal.comap_isPrime _ _⟩
  refine ⟨hU.fromSpec y, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.fromSpec_mem hU y, ?_⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkSubalgebra_fromSpec_eq_localizationAt M hU y (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.fromSpec_mem hU y)]
  have : y.asIdeal.comap (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U hη).symm = P := by
    ext b
    show (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U hη).symm b ∈ P.comap (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsEquivSubalgebra M U hη) ↔ b ∈ P
    rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]
  exact congrArg _ this

theorem exists_ne_zero_mul_eq_of_mem_stalkSubalgebra {x : S} (hx : x ∈ U) {r : K} (hr : r ∈ M.stalkSubalgebra x) :
    ∃ a b, b ≠ 0 ∧ r * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx) b = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx) a := by
  have key : ∀ z (hz : z ∈ U), z = x → r ∈ M.stalkSubalgebra z →
      (∃ a b, b ≠ 0 ∧ r * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hz) b = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hz) a) →
      ∃ a b, b ≠ 0 ∧ r * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx) b = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx) a := by rintro z hz rfl _ h; exact h
  have e := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have hy := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  have hr' : r ∈ M.stalkSubalgebra (hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩)) := by rw [e]; exact hr
  refine key _ hy e hr' ?_
  obtain ⟨a, b, hb, e'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU _ hy hr'
  exact ⟨a, b, fun h => hb (h ▸ Ideal.zero_mem _), e'⟩

end
end SectionsSubalgebra

namespace SectionsSubalgebra
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

theorem functionFieldMap_mem_stalkSubalgebra_genericPoint (w : S.functionField) : M.φ w ∈ M.stalkSubalgebra (genericPoint S) := by
  have h : Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField (genericPoint S) = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  refine (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_stalkSubalgebra_iff M).2 ⟨w, ?_⟩
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField, RingHom.comp_apply, h]; rfl

theorem isIntegral_mono {A B : Subalgebra k K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  letI : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.tower_top

end SectionsSubalgebra
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
