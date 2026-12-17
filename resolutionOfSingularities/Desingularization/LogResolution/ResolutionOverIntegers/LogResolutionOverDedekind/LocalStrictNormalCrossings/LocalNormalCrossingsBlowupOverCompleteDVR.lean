import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BaseChangeToDVRDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalCrossingsBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjIsProper
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ResolutionOfFrobeniusFiniteResidues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.SpecIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.StalkIdealOpenImmersion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace StalkVanishingIdeal

theorem interior_preimage_eq_empty_of_isNormalizationFamily (Y : Scheme.{u}) (ι : Type u) (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y)
    (hnorm : CohenStructureAndGRings.IsNormalizationFamily ν) (Z : TopologicalSpace.Closeds Y) (hint : interior (Z : Set Y) = ∅) (i : ι) :
    interior ((ν i).base ⁻¹' (Z : Set Y)) = ∅ := by
  obtain ⟨hXint, -, -⟩ := hnorm.1 i
  obtain ⟨V, -, hVd, hiso⟩ := hnorm.2
  by_contra hne
  have hne' : (interior ((ν i).base ⁻¹' (Z : Set Y))).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hall : ∀ x : X i, (ν i).base x ∈ (Z : Set Y) := by
    have hd : Dense (interior ((ν i).base ⁻¹' (Z : Set Y))) := isOpen_interior.dense hne'
    have hc : IsClosed ((ν i).base ⁻¹' (Z : Set Y)) := Z.2.preimage (ν i).base.hom.continuous
    intro x
    have : x ∈ closure (interior ((ν i).base ⁻¹' (Z : Set Y))) := hd.closure_eq ▸ Set.mem_univ x
    exact (closure_minimal interior_subset hc) this
  set q := Sigma.desc ν with hq
  haveI := hiso
  have hφ : IsOpenImmersion ((q ⁻¹ᵁ V).ι ≫ q) := by
    rw [← morphismRestrict_ι]
    infer_instance
  set S : Set ↥(∐ X : Scheme.{u}) := Set.range (fun x : X i => (Sigma.ι X i).base x) with hS
  have hSo : IsOpen S := (Sigma.ι X i).isOpenEmbedding.isOpen_range
  obtain ⟨x0⟩ : Nonempty (X i) := inferInstance
  obtain ⟨z, hzS, hzV⟩ := hVd.inter_open_nonempty S hSo ⟨(Sigma.ι X i).base x0, x0, rfl⟩
  have hzr : z ∈ Set.range (q ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι]; exact hzV
  obtain ⟨s0, hs0⟩ := hzr
  set S' : Set (q ⁻¹ᵁ V).toScheme := (q ⁻¹ᵁ V).ι ⁻¹' S
  have hS'o : IsOpen S' := hSo.preimage (q ⁻¹ᵁ V).ι.continuous
  have hopen : IsOpen (((q ⁻¹ᵁ V).ι ≫ q) '' S') :=
    ((q ⁻¹ᵁ V).ι ≫ q).isOpenEmbedding.isOpenMap _ hS'o
  have hsub : ((q ⁻¹ᵁ V).ι ≫ q) '' S' ⊆ (Z : Set Y) := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨x, hx⟩ := hs
    have h1 : ((q ⁻¹ᵁ V).ι ≫ q).base s = q.base ((q ⁻¹ᵁ V).ι.base s) := rfl
    rw [h1, ← hx]
    have h2 : q.base ((Sigma.ι X i).base x) = (Sigma.ι X i ≫ q).base x := rfl
    rw [h2, hq, Sigma.ι_desc]
    exact hall x
  have hmem : ((q ⁻¹ᵁ V).ι ≫ q).base s0 ∈ interior (Z : Set Y) :=
    interior_maximal hsub hopen ⟨s0, show (q ⁻¹ᵁ V).ι s0 ∈ S from hs0 ▸ hzS, rfl⟩
  rw [hint] at hmem
  exact hmem

end StalkVanishingIdeal

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
