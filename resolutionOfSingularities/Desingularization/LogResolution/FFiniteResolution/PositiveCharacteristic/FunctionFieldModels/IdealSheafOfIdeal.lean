import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SectionIdeal
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def idealGenerators (I : S.IdealSheafData) (y : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : y ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField y).hom ((S.presheaf.germ (U : S.Opens) y h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem mem_idealOfSheaf (I : S.IdealSheafData) (R : Subalgebra k K) (f : K) :
    f ∈ M.idealOfSheaf I R ↔ ∃ y, M.stalkSubalgebra y = R ∧ f ∈ spanIn R (idealGenerators M I y) := Iff.rfl

theorem mem_idealGenerators (I : S.IdealSheafData) (y : S) (z : K) :
    z ∈ idealGenerators M I y ↔ ∃ U : S.affineOpens, ∃ h : y ∈ (U : S.Opens), ∃ a ∈ I.ideal U,
      stalkToField M y ((S.presheaf.germ (U : S.Opens) y h).hom a) = z := by
  simp only [idealGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]; rfl

theorem isSpanAtEveryPoint_of_isCoherentIdeal (J : IdealSheaf k K) (hV : IsNormalSeparatedVariety M.space) (hJ : IsCoherentIdeal M.space J) : IsSpanAtEveryPoint M J := fun x => by
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  obtain ⟨T, -, -, -, hT⟩ := exists_finite_generators_sectionsSubalgebra M J hV hJ hU (genericPoint_mem_of_mem hx)
  exact ⟨T, hT x hx⟩

variable {J : IdealSheaf k K} (hV : IsNormalSeparatedVariety M.space) (hJ : IsCoherentIdeal M.space J)

theorem sectionIdeal_map_basicOpen (U : S.affineOpens) (f : Γ(S, U)) :
    (sectionIdeal M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U).map (S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom =
      sectionIdeal M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) (S.affineBasicOpen f) := by
  by_cases hη : genericPoint S ∈ S.basicOpen f
  · have hηU : genericPoint S ∈ (U : S.Opens) := S.basicOpen_le f hη
    obtain ⟨T, -, hTA, -, hTJ⟩ := exists_finite_generators_sectionsSubalgebra M J hV hJ U.2 hηU
    have hV' : IsAffineOpen (S.basicOpen f) := U.2.basicOpen f
    have hTA' : T ⊆ sectionsSubalgebra M (S.basicOpen f) hη := fun t ht => by
      obtain ⟨a, rfl⟩ := hTA ht
      exact ⟨_, sectionsToField_map M (S.basicOpen_le f) hη a⟩
    rw [sectionIdeal_eq_span M _ U.2 hηU hTA hTJ, Ideal.map_span]
    show _ = sectionIdeal M _ (S.basicOpen f)
    rw [sectionIdeal_eq_span M _ hV' hη hTA' (fun x hx => hTJ x (S.basicOpen_le f hx))]
    congr 1
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      show sectionsToField M _ hη _ ∈ T
      rw [sectionsToField_map M (S.basicOpen_le f) hη a]; exact ha
    · intro hb
      obtain ⟨a, ha⟩ := hTA hb
      refine ⟨a, show sectionsToField M _ hηU a ∈ T from ha ▸ hb, sectionsToField_injective M _ hη ?_⟩
      rw [sectionsToField_map M (S.basicOpen_le f) hη a]; exact ha
  · have hb : S.basicOpen f = ⊥ := eq_bot_iff.2 fun x hx => (hη (genericPoint_mem_of_mem hx)).elim
    have hf : f = 0 := (basicOpen_eq_bot_iff f).1 hb
    have h0 : f ∈ sectionIdeal M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U := hf ▸ zero_mem _
    have hu : IsUnit ((S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom f) :=
      S.toRingedSpace.isUnit_res_basicOpen f
    show _ = sectionIdeal M _ (S.basicOpen f)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h0) hu]
    exact (eq_top_iff.2 fun a _ x hx => (hη (genericPoint_mem_of_mem hx)).elim).symm

def idealSheaf : S.IdealSheafData where
  ideal U := sectionIdeal M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U
  map_ideal_basicOpen U f := sectionIdeal_map_basicOpen M hV hJ U f

end SectionSubalgebras

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
