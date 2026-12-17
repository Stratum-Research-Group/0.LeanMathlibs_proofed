import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SectionsToFunctionField
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace SectionsImage
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

noncomputable def sectionsEquivImage (U : S.Opens) (hη : genericPoint S ∈ U) : Γ(S, U) ≃+* sectionsImage M U hη :=
  RingEquiv.ofBijective ((sectionsToField M U hη).codRestrict (sectionsImage M U hη) (fun a => ⟨a, rfl⟩))
    ⟨fun a b h => sectionsToField_injective M U hη (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

theorem coe_sectionsEquivImage (U : S.Opens) (hη : genericPoint S ∈ U) (a : Γ(S, U)) :
    ((sectionsEquivImage M U hη a : sectionsImage M U hη) : K) = sectionsToField M U hη a := rfl

section
variable {U : S.Opens} (hU : IsAffineOpen U)
include hU

theorem stalkSubalgebra_fromSpec_eq_localizationAt (y : PrimeSpectrum Γ(S, U)) (hy : hU.fromSpec y ∈ U) :
    M.stalkSubalgebra (hU.fromSpec y) = localizationAt (sectionsImage M U (genericPoint_mem_of_mem hy)) (y.asIdeal.comap (sectionsEquivImage M U (genericPoint_mem_of_mem hy)).symm) := by
  ext r
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_localizationAt_iff (Ideal.comap_isPrime _ _)]
  constructor
  · intro hr
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_stalkSubalgebra_fromSpec M hU y hy hr
    refine ⟨sectionsEquivImage M U _ a, sectionsEquivImage M U _ b, by simpa [Ideal.mem_comap] using hb, ?_⟩
    have hb0 : b ≠ 0 := fun h => hb (h ▸ y.asIdeal.zero_mem)
    rw [coe_sectionsEquivImage, coe_sectionsEquivImage, ← e, mul_div_cancel_right₀ _ (sectionsToField_ne_zero M _ hb0)]
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : (sectionsEquivImage M U (genericPoint_mem_of_mem hy)).symm b ∉ y.asIdeal := hb
    have h1 : ((b : sectionsImage M U (genericPoint_mem_of_mem hy)) : K) = sectionsToField M U (genericPoint_mem_of_mem hy) ((sectionsEquivImage M U (genericPoint_mem_of_mem hy)).symm b) := by
      rw [← coe_sectionsEquivImage, RingEquiv.apply_symm_apply]
    rw [div_eq_mul_inv, h1]
    exact mul_mem (sectionsImage_le_stalkSubalgebra M (fromSpec_mem hU y) a.2) (inv_mem_stalkSubalgebra_fromSpec M hU y hy hb')

theorem stalkSubalgebra_mem_spec {x : S} (hx : x ∈ U) : M.stalkSubalgebra x ∈ spec (sectionsImage M U (genericPoint_mem_of_mem hx)) := by
  have key : ∀ z (hz : z ∈ U), z = x → M.stalkSubalgebra z ∈ spec (sectionsImage M U (genericPoint_mem_of_mem hz)) →
      M.stalkSubalgebra x ∈ spec (sectionsImage M U (genericPoint_mem_of_mem hx)) := by rintro z hz rfl h; exact h
  have hy := fromSpec_mem hU (hU.primeIdealOf ⟨x, hx⟩)
  exact key _ hy (hU.fromSpec_primeIdealOf ⟨x, hx⟩) ⟨_, Ideal.comap_isPrime _ _, stalkSubalgebra_fromSpec_eq_localizationAt M hU _ hy⟩

theorem exists_stalkSubalgebra_eq_of_mem_spec (hη : genericPoint S ∈ U) {R : Subalgebra vk.integer K} (hR : R ∈ spec (sectionsImage M U hη)) :
    ∃ x ∈ U, M.stalkSubalgebra x = R := by
  obtain ⟨P, hP, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨P.comap (sectionsEquivImage M U hη), Ideal.comap_isPrime _ _⟩
  refine ⟨hU.fromSpec y, fromSpec_mem hU y, ?_⟩
  rw [stalkSubalgebra_fromSpec_eq_localizationAt M hU y (fromSpec_mem hU y)]
  have : y.asIdeal.comap (sectionsEquivImage M U hη).symm = P := by
    ext b
    show (sectionsEquivImage M U hη).symm b ∈ P.comap (sectionsEquivImage M U hη) ↔ b ∈ P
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
end SectionsImage

namespace SectionsImage
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

theorem functionFieldMap_mem_stalkSubalgebra_genericPoint (w : S.functionField) : M.φ w ∈ M.stalkSubalgebra (genericPoint S) := by
  have h : stalkToFunctionField (genericPoint S) = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  refine (mem_stalkSubalgebra_iff M).2 ⟨w, ?_⟩
  simp only [stalkToField, RingHom.comp_apply, h]; rfl

theorem isIntegral_mono {A B : Subalgebra vk.integer K} (h : A ≤ B) {z : K} (hz : IsIntegral A z) : IsIntegral B z := by
  letI : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hz.tower_top

end SectionsImage
end Desingularization.SemistableReduction.BlowupModels
