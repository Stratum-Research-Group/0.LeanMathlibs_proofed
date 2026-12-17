import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
import Together.Embedded.Statement
import Together.Embedded.ELeaves
import Together.Embedded.ThirdBlowup.Basic
import Together.Embedded.ThirdBlowup.OverZ

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization ThirdBlowup

theorem isIso_restrict_of_disjoint_support {Y W : Scheme.{u}} (p : W ⟶ Y) (d : Y.IdealSheafData)
    (hp : IsBlowup p d) (V : Y.Opens) (hV : ∀ y ∈ V, y ∉ (d.support : Set Y)) : IsIso (p ∣_ V) := by
  have h1 : Desingularization.Blowup.IsBlowupAlongIdealSheaf (p ∣_ V) (d.comap V.ι) :=
    Desingularization.Blowup.IsBlowupAlongIdealSheaf.restrict hp V
  have h2 : d.comap V.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    ext x
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, TopologicalSpace.Closeds.coe_bot,
      Set.mem_empty_iff_false, iff_false]
    exact hV _ x.2
  rw [h2] at h1
  exact Desingularization.Blowup.IsBlowupAlongIdealSheaf.isIso_of_top h1

theorem dilatationBlowupGood : DilatationBlowupGood.{u} := by
  intro _ _ hBC _ M E X Z hset M₂ π hM₂ hiso hcart K H hready M₃ p₃ hblow
  have hsupp := thirdCentre_support_subset X Z π (K + H + 2) (by omega)
  have hiso₃ : IsIso ((p₃ ≫ π) ∣_ complOpens Z) := by
    rw [morphismRestrict_comp]
    have : IsIso (p₃ ∣_ π ⁻¹ᵁ complOpens Z) :=
      isIso_restrict_of_disjoint_support p₃ _ hblow _ (fun y hy hyd => hy (hsupp hyd))
    exact IsIso.comp_isIso' this hiso
  refine ⟨hsupp, hiso₃, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf
      hblow hcart
  · intro z hz
    by_cases hzZ : (p₃ ≫ π).base z ∈ (Z : Set M)
    · exact goodAt_of_mem_Z M E X Z hset M₂ π hM₂ hiso hcart K H hready M₃ p₃ hblow z hz hzZ
    · have hzV : z ∈ (p₃ ≫ π) ⁻¹ᵁ complOpens Z := hzZ
      refine goodAt_transport (p₃ ≫ π) (complOpens Z) _ _ E X ?_ ?_ z hzV ?_
      · intro y hy
        have hy' : π.base (p₃.base y) ∉ (Z : Set M) := hy
        change (p₃ ≫ π).base y ∈ ((Z ⊔ E : Closeds M) : Set M) ↔ _
        simp [hy']
      · intro y hy
        have hy' : (p₃ ≫ π).base y ∉ (Z : Set M) := hy
        constructor
        · intro hyX
          have hc : (p₃ ≫ π).base y ∈ closure ((X : Set M) \ (Z : Set M)) :=
            map_mem_closure (p₃ ≫ π).base.hom.continuous hyX (fun a ha => ha)
          exact closure_minimal Set.sdiff_subset X.2 hc
        · intro hyX
          exact subset_closure (show y ∈ (p₃ ≫ π).base ⁻¹' ((X : Set M) \ (Z : Set M)) from ⟨hyX, hy'⟩)
      · obtain ⟨-, -, -, -, -, hgood⟩ := hset
        have hzX : (p₃ ≫ π).base z ∈ (X : Set M) := by
          have hc : (p₃ ≫ π).base z ∈ closure ((X : Set M) \ (Z : Set M)) :=
            map_mem_closure (p₃ ≫ π).base.hom.continuous hz (fun a ha => ha)
          exact closure_minimal Set.sdiff_subset X.2 hc
        exact hgood _ hzX hzZ

end Together.Embedded
