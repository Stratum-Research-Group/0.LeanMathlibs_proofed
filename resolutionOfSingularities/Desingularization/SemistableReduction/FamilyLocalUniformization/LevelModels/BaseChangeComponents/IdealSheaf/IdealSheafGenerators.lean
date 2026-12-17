import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SectionsIdeal
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace SectionsSubalgebra
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

noncomputable def idealGenerators (I : S.IdealSheafData) (y : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : y ∈ (U : S.Opens),
    (fun a => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField y).hom ((S.presheaf.germ (U : S.Opens) y h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem mem_toIdealSheaf_iff (I : S.IdealSheafData) (R : Subalgebra k K) (f : K) :
    f ∈ M.toIdealSheaf I R ↔ ∃ y, M.stalkSubalgebra y = R ∧ f ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealGenerators M I y) := Iff.rfl

theorem mem_idealGenerators_iff (I : S.IdealSheafData) (y : S) (z : K) :
    z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealGenerators M I y ↔ ∃ U : S.affineOpens, ∃ h : y ∈ (U : S.Opens), ∃ a ∈ I.ideal U,
      Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField M y ((S.presheaf.germ (U : S.Opens) y h).hom a) = z := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]; rfl

theorem isSpanAtPoints_of_isFinitelyGeneratedOnAffines (J : Desingularization.LogRegularModels.IdealSheaf k K) (hJ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsFinitelyGeneratedOnAffines M J) : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsSpanAtPoints M J := fun x => by
  obtain ⟨U, hU, hx⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_isAffineOpen_mem x
  obtain ⟨T, -, -, -, hT⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_finite_generators_of_isFinitelyGeneratedOnAffines M J hJ hU (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx)
  exact ⟨T, hT x hx⟩

variable {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsFinitelyGeneratedOnAffines M J)

theorem sectionsIdeal_map_basicOpen (U : S.affineOpens) (f : Γ(S, U)) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal M (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isSpanAtPoints_of_isFinitelyGeneratedOnAffines M J hJ) U).map (S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom =
      Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal M (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isSpanAtPoints_of_isFinitelyGeneratedOnAffines M J hJ) (S.affineBasicOpen f) := by
  by_cases hη : genericPoint S ∈ S.basicOpen f
  · have hηU : genericPoint S ∈ (U : S.Opens) := S.basicOpen_le f hη
    obtain ⟨T, -, hTA, -, hJEqSpan⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_finite_generators_of_isFinitelyGeneratedOnAffines M J hJ U.2 hηU
    have hV' : IsAffineOpen (S.basicOpen f) := U.2.basicOpen f
    have hTA' : T ⊆ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M (S.basicOpen f) hη := fun t ht => by
      obtain ⟨a, rfl⟩ := hTA ht
      exact ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_restrict M (S.basicOpen_le f) hη a⟩
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal_eq_span_preimage M _ U.2 hηU hTA hJEqSpan, Ideal.map_span]
    show _ = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal M _ (S.basicOpen f)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal_eq_span_preimage M _ hV' hη hTA' (fun x hx => hJEqSpan x (S.basicOpen_le f hx))]
    congr 1
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      show Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M _ hη _ ∈ T
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_restrict M (S.basicOpen_le f) hη a]; exact ha
    · intro hb
      obtain ⟨a, ha⟩ := hTA hb
      refine ⟨a, show Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M _ hηU a ∈ T from ha ▸ hb, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_injective M _ hη ?_⟩
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField_restrict M (S.basicOpen_le f) hη a]; exact ha
  · have hb : S.basicOpen f = ⊥ := eq_bot_iff.2 fun x hx => (hη (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx)).elim
    have hf : f = 0 := (basicOpen_eq_bot_iff f).1 hb
    have h0 : f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal M (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isSpanAtPoints_of_isFinitelyGeneratedOnAffines M J hJ) U := hf ▸ zero_mem _
    have hu : IsUnit ((S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom f) :=
      S.toRingedSpace.isUnit_res_basicOpen f
    show _ = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal M _ (S.basicOpen f)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h0) hu]
    exact (eq_top_iff.2 fun a _ x hx => (hη (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx)).elim).symm

def idealSheaf : S.IdealSheafData where
  ideal U := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal M (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isSpanAtPoints_of_isFinitelyGeneratedOnAffines M J hJ) U
  map_ideal_basicOpen U f := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal_map_basicOpen M hJ U f

theorem spanIn_idealGenerators_idealSheaf (y : S) : Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra y) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealGenerators M (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealSheaf M hJ) y) = J (M.stalkSubalgebra y) := by
  obtain ⟨U, hU, hy⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_isAffineOpen_mem y
  obtain ⟨T, -, hTA, -, hJEqSpan⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_finite_generators_of_isFinitelyGeneratedOnAffines M J hJ hU (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy)
  rw [hJEqSpan y hy]
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨W, hW, a, ha, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_idealGenerators_iff M _ y z).1 hz
    have := ha y hW
    rw [hJEqSpan y hy] at this
    exact this
  · rw [Submodule.span_le]
    intro t ht
    obtain ⟨a, rfl⟩ := hTA ht
    refine Submodule.subset_span ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_idealGenerators_iff M _ y _).2 ⟨⟨U, hU⟩, hy, a, ?_, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkToField_germ M y U hy a⟩)
    show a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal M (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isSpanAtPoints_of_isFinitelyGeneratedOnAffines M J hJ) U
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsIdeal_eq_span_preimage M (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isSpanAtPoints_of_isFinitelyGeneratedOnAffines M J hJ) hU (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hy) hTA hJEqSpan]
    exact Ideal.subset_span ht

theorem toIdealSheaf_idealSheaf (x : S) : M.toIdealSheaf (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealSheaf M hJ) (M.stalkSubalgebra x) = J (M.stalkSubalgebra x) := by
  ext f
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.mem_toIdealSheaf_iff]
  constructor
  · rintro ⟨y, e, hf⟩
    rw [← e, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.spanIn_idealGenerators_idealSheaf M hJ y] at hf
    rwa [← e]
  · intro hf
    exact ⟨x, rfl, by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.spanIn_idealGenerators_idealSheaf M hJ x]; exact hf⟩

end SectionsSubalgebra

end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
