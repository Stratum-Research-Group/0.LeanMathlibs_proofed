import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.ELeaves
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Together.Embedded.ThirdBlowup.Package
import Together.Embedded.ThirdBlowup.Chart
import Together.Embedded.ThirdBlowup.Finish

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded.ThirdBlowup

open Desingularization

theorem goodAt_of_mem_Z (M : Scheme.{u}) (E X Z : Closeds M) (_hset : EmbeddedSetting M E X Z)
    (M₂ : Scheme.{u}) (π : M₂ ⟶ M) (hM₂ : IsLocallyNoetherian M₂) (_hiso : IsIso (π ∣_ complOpens Z))
    (hcart : IsEffectiveCartier ((Scheme.IdealSheafData.vanishingIdeal Z).comap π)) (K H : ℕ)
    (hready : ∀ w ∈ (strictTransformCloseds π X Z : Set M₂), π.base w ∈ (Z : Set M) →
      DilatationReadyAt E X Z π K H w)
    (M₃ : Scheme.{u}) (p₃ : M₃ ⟶ M₂)
    (hblow : IsBlowup p₃ ((Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
      ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ (K + H + 2)))
    (z : M₃) (hz : z ∈ (strictTransformCloseds (p₃ ≫ π) X Z : Set M₃)) (hzZ : (p₃ ≫ π).base z ∈ (Z : Set M)) :
    GoodAt (preimageCloseds (p₃ ≫ π) (Z ⊔ E)) (strictTransformCloseds (p₃ ≫ π) X Z) z := by
  have := hM₂
  have : LocallyOfFiniteType p₃ :=
    Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hblow
  have : IsLocallyNoetherian M₃ := LocallyOfFiniteType.isLocallyNoetherian p₃
  set w := p₃.base z with hw
  have hwX : w ∈ (strictTransformCloseds π X Z : Set M₂) := by
    have : p₃.base z ∈ closure (p₃.base '' ((p₃ ≫ π).base ⁻¹' ((X : Set M) \ (Z : Set M)))) :=
      map_mem_closure p₃.base.hom.continuous hz (fun a ha => Set.mem_image_of_mem _ ha)
    refine closure_mono ?_ this
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  have hwZ : π.base w ∈ (Z : Set M) := hzZ
  obtain ⟨pk⟩ := exists_sectionPackage E X Z π hcart K H (K + H + 2) (by omega) w (hready w hwX hwZ)
  obtain ⟨W, hzW, hWU, θ, hθ⟩ := exists_chart E X Z π K H (K + H + 2) (by omega) w pk p₃ hblow z rfl hz
  exact goodAt_of_chart E X Z π K H (K + H + 2) (by omega) w pk p₃ z rfl hz hzZ W hzW hWU θ hθ

end Together.Embedded.ThirdBlowup
