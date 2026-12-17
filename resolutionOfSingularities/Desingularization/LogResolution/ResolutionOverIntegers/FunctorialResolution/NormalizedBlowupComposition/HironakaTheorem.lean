import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ReducedBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

namespace HironakaTheorem

namespace DensePreimageBlowup

theorem dense_preimage_of_isBlowupAlongIdealSheaf {X Z : Scheme.{u}} (π : Z ⟶ X) (I : X.IdealSheafData)
    (hbl : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) (hX : IsReduced X) (D : Set X) (hD : Dense D) : Dense (π.base ⁻¹' D) := by
  have hdense := (blowupReducedAndDense X Z π I hbl hX).2
  have hiso := Desingularization.Blowup.blowupIsIsoOffCenter X Z π I hbl
  have hg : IsOpenImmersion ((π ⁻¹ᵁ I.support.compl).ι ≫ π) := by
    rw [← morphismRestrict_ι]; infer_instance
  rw [dense_iff_inter_open] at hdense hD ⊢
  intro W hW hWne
  obtain ⟨w, hwW, hwO⟩ := hdense W hW hWne
  have hwO' : w ∈ (π ⁻¹ᵁ I.support.compl : Z.Opens) := hwO
  set O : Z.Opens := π ⁻¹ᵁ I.support.compl with hO
  obtain ⟨p, hp⟩ : ∃ p : O, O.ι.base p = w := ⟨⟨w, hwO'⟩, rfl⟩
  set W' : Set O := O.ι.base ⁻¹' W with hW'
  have hW'o : IsOpen W' := hW.preimage O.ι.base.hom.continuous
  have himo : IsOpen ((O.ι ≫ π).base '' W') := (O.ι ≫ π).isOpenEmbedding.isOpenMap _ hW'o
  have hpW : p ∈ W' := by
    show O.ι p ∈ W
    rw [hp]; exact hwW
  obtain ⟨x, ⟨q, hqW, rfl⟩, hxD⟩ := hD _ himo ⟨_, p, hpW, rfl⟩
  refine ⟨O.ι.base q, hqW, ?_⟩
  show π.base (O.ι.base q) ∈ D
  have : (O.ι ≫ π).base q = π.base (O.ι.base q) := rfl
  rw [← this]
  exact hxD

end DensePreimageBlowup

end HironakaTheorem

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
