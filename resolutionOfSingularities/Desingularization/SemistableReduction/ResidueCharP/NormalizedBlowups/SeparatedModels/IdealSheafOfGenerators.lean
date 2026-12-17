import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.LocallyFinitelyGeneratedIdeal
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace SectionsImage
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

noncomputable def idealGenerators (I : S.IdealSheafData) (y : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : y ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField y).hom ((S.presheaf.germ (U : S.Opens) y h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem mem_idealOfIdealSheaf_iff (I : S.IdealSheafData) (R : Subalgebra vk.integer K) (f : K) :
    f ∈ M.idealOfIdealSheaf I R ↔ ∃ y, M.stalkSubalgebra y = R ∧ f ∈ span R (idealGenerators M I y) := Iff.rfl

theorem mem_idealGenerators_iff (I : S.IdealSheafData) (y : S) (z : K) :
    z ∈ idealGenerators M I y ↔ ∃ U : S.affineOpens, ∃ h : y ∈ (U : S.Opens), ∃ a ∈ I.ideal U,
      stalkToField M y ((S.presheaf.germ (U : S.Opens) y h).hom a) = z := by
  simp only [idealGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]; rfl

theorem isPointwiseSpan_of_isLocallyFinitelyGenerated (J : IdealSheaf vk K) (hJ : IsLocallyFinitelyGenerated M J) : IsPointwiseSpan M J := fun x => by
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  obtain ⟨T, -, -, -, hT⟩ := exists_finite_generators M J hJ hU (genericPoint_mem_of_mem hx)
  exact ⟨T, hT x hx⟩

variable {J : IdealSheaf vk K} (hJ : IsLocallyFinitelyGenerated M J)

theorem sectionsIdeal_map_basicOpen (U : S.affineOpens) (f : Γ(S, U)) :
    (sectionsIdeal M (isPointwiseSpan_of_isLocallyFinitelyGenerated M J hJ) U).map (S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom =
      sectionsIdeal M (isPointwiseSpan_of_isLocallyFinitelyGenerated M J hJ) (S.affineBasicOpen f) := by
  by_cases hη : genericPoint S ∈ S.basicOpen f
  · have hηU : genericPoint S ∈ (U : S.Opens) := S.basicOpen_le f hη
    obtain ⟨T, -, hTA, -, hTJ⟩ := exists_finite_generators M J hJ U.2 hηU
    have hV' : IsAffineOpen (S.basicOpen f) := U.2.basicOpen f
    have hTA' : T ⊆ sectionsImage M (S.basicOpen f) hη := fun t ht => by
      obtain ⟨a, rfl⟩ := hTA ht
      exact ⟨_, sectionsToField_restrict M (S.basicOpen_le f) hη a⟩
    rw [sectionsIdeal_eq_span_preimage M _ U.2 hηU hTA hTJ, Ideal.map_span]
    show _ = sectionsIdeal M _ (S.basicOpen f)
    rw [sectionsIdeal_eq_span_preimage M _ hV' hη hTA' (fun x hx => hTJ x (S.basicOpen_le f hx))]
    congr 1
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      show sectionsToField M _ hη _ ∈ T
      rw [sectionsToField_restrict M (S.basicOpen_le f) hη a]; exact ha
    · intro hb
      obtain ⟨a, ha⟩ := hTA hb
      refine ⟨a, show sectionsToField M _ hηU a ∈ T from ha ▸ hb, sectionsToField_injective M _ hη ?_⟩
      rw [sectionsToField_restrict M (S.basicOpen_le f) hη a]; exact ha
  · have hb : S.basicOpen f = ⊥ := eq_bot_iff.2 fun x hx => (hη (genericPoint_mem_of_mem hx)).elim
    have hf : f = 0 := (basicOpen_eq_bot_iff f).1 hb
    have h0 : f ∈ sectionsIdeal M (isPointwiseSpan_of_isLocallyFinitelyGenerated M J hJ) U := hf ▸ zero_mem _
    have hu : IsUnit ((S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom f) :=
      S.toRingedSpace.isUnit_res_basicOpen f
    show _ = sectionsIdeal M _ (S.basicOpen f)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h0) hu]
    exact (eq_top_iff.2 fun a _ x hx => (hη (genericPoint_mem_of_mem hx)).elim).symm

def idealSheaf : S.IdealSheafData where
  ideal U := sectionsIdeal M (isPointwiseSpan_of_isLocallyFinitelyGenerated M J hJ) U
  map_ideal_basicOpen U f := sectionsIdeal_map_basicOpen M hJ U f

theorem span_idealGenerators_idealSheaf (y : S) : span (M.stalkSubalgebra y) (idealGenerators M (idealSheaf M hJ) y) = J (M.stalkSubalgebra y) := by
  obtain ⟨U, hU, hy⟩ := exists_isAffineOpen_mem y
  obtain ⟨T, -, hTA, -, hTJ⟩ := exists_finite_generators M J hJ hU (genericPoint_mem_of_mem hy)
  rw [hTJ y hy]
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨W, hW, a, ha, rfl⟩ := (mem_idealGenerators_iff M _ y z).1 hz
    have := ha y hW
    rw [hTJ y hy] at this
    exact this
  · rw [Submodule.span_le]
    intro t ht
    obtain ⟨a, rfl⟩ := hTA ht
    refine Submodule.subset_span ((mem_idealGenerators_iff M _ y _).2 ⟨⟨U, hU⟩, hy, a, ?_, stalkToField_germ M y U hy a⟩)
    show a ∈ sectionsIdeal M (isPointwiseSpan_of_isLocallyFinitelyGenerated M J hJ) U
    rw [sectionsIdeal_eq_span_preimage M (isPointwiseSpan_of_isLocallyFinitelyGenerated M J hJ) hU (genericPoint_mem_of_mem hy) hTA hTJ]
    exact Ideal.subset_span ht

theorem idealOfIdealSheaf_idealSheaf (x : S) : M.idealOfIdealSheaf (idealSheaf M hJ) (M.stalkSubalgebra x) = J (M.stalkSubalgebra x) := by
  ext f
  rw [mem_idealOfIdealSheaf_iff]
  constructor
  · rintro ⟨y, e, hf⟩
    rw [← e, span_idealGenerators_idealSheaf M hJ y] at hf
    rwa [← e]
  · intro hf
    exact ⟨x, rfl, by rw [span_idealGenerators_idealSheaf M hJ x]; exact hf⟩

end SectionsImage

end Desingularization.SemistableReduction.BlowupModels
