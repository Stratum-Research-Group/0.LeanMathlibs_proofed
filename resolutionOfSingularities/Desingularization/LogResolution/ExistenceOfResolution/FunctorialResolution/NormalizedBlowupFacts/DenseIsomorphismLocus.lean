import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NormalSubschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.GlobalNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ReducedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DenseIsomorphismLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.exists_dense_open_stalkMap_isIso {S W : Scheme.{u}} [IsReduced S] {ν : W ⟶ S} {K : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) :
    ∃ D : W.Opens, Dense (D : Set W) ∧ ∀ w ∈ D, IsIso (ν.stalkMap w) ∧ ν.base w ∉ (K.support : Set S) := by
  obtain ⟨B, b, ν', hb, rfl, -, -, U, hUd, hUi, hUd'⟩ := h
  have hbd : Dense (b.base ⁻¹' (K.support : Set S)ᶜ) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowupReducedAndDense S B b K hb inferInstance).2
  let O : B.Opens := U ⊓ b ⁻¹ᵁ K.support.compl
  have hOd : Dense (O : Set B) := hUd.inter_of_isOpen_left hbd U.isOpen
  refine ⟨ν' ⁻¹ᵁ O, ?_, fun w hw => ⟨?_, ?_⟩⟩
  · rw [dense_iff_inter_open]
    rintro G hG ⟨w, hw⟩
    obtain ⟨w1, hw1G, hw1U⟩ := hUd'.inter_open_nonempty G hG ⟨w, hw⟩
    have hoi : IsOpenImmersion ((ν' ⁻¹ᵁ U).ι ≫ ν') := by
      rw [← morphismRestrict_ι]
      infer_instance
    let G' : Set (ν' ⁻¹ᵁ U) := (ν' ⁻¹ᵁ U).ι.base ⁻¹' G
    have hG'o : IsOpen (((ν' ⁻¹ᵁ U).ι ≫ ν').base '' G') :=
      ((ν' ⁻¹ᵁ U).ι ≫ ν').isOpenEmbedding.isOpenMap _ (hG.preimage (Scheme.Hom.continuous _))
    have hne : (((ν' ⁻¹ᵁ U).ι ≫ ν').base '' G').Nonempty := ⟨_, ⟨⟨w1, hw1U⟩, hw1G, rfl⟩⟩
    obtain ⟨_, ⟨y, hyG, rfl⟩, hyO⟩ := hOd.inter_open_nonempty _ hG'o hne
    exact ⟨y.1, hyG, hyO⟩
  · have hw' : ν'.base w ∈ O := hw
    have h1 : IsIso (ν'.stalkMap w) := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.isIso_stalkMap_of_isIso_restrict ν' U w hw'.1
    have hbi : IsIso (b ∣_ K.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter S B b K hb
    have h2 : IsIso (b.stalkMap (ν'.base w)) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.isIso_stalkMap_of_isIso_restrict b K.support.compl _ hw'.2
    rw [Scheme.Hom.stalkMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h1
  · have hw' : ν'.base w ∈ O := hw
    have h3 := hw'.2
    simpa using h3

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DenseIsomorphismLocus
