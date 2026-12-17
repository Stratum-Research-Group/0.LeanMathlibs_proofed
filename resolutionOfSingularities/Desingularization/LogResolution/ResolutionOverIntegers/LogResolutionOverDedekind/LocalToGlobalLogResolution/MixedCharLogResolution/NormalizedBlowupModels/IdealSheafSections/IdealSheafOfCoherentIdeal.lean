import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IdealOfSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
universe u

namespace IdealOfSections
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def germGenerators (I : S.IdealSheafData) (y : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : y ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField y).hom ((S.presheaf.germ (U : S.Opens) y h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem mem_idealOfSheaf_iff (I : S.IdealSheafData) (R : Subalgebra k K) (f : K) :
    f ∈ M.idealOfSheaf I R ↔ ∃ y, M.point y = R ∧ f ∈ spanIn R (germGenerators M I y) := Iff.rfl

theorem mem_germGenerators_iff (I : S.IdealSheafData) (y : S) (z : K) :
    z ∈ germGenerators M I y ↔ ∃ U : S.affineOpens, ∃ h : y ∈ (U : S.Opens), ∃ a ∈ I.ideal U,
      stalkToField M y ((S.presheaf.germ (U : S.Opens) y h).hom a) = z := by
  simp only [germGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]; rfl

theorem isSpanAtEveryPoint_of_isCoherentIdeal (J : IdealSheaf k K) (hV : IsNormalVariety M.pointSpace) (hJ : IsCoherentIdeal M.pointSpace J) : IsSpanAtEveryPoint M J := fun x => by
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  obtain ⟨T, -, -, -, hT⟩ := exists_finite_generators_of_isCoherentIdeal M J hV hJ hU (genericPoint_mem hx)
  exact ⟨T, hT x hx⟩

variable {J : IdealSheaf k K} (hV : IsNormalVariety M.pointSpace) (hJ : IsCoherentIdeal M.pointSpace J)

theorem idealOfSections_map_basicOpen (U : S.affineOpens) (f : Γ(S, U)) :
    (idealOfSections M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U).map (S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom =
      idealOfSections M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) (S.affineBasicOpen f) := by
  by_cases hη : genericPoint S ∈ S.basicOpen f
  · have hηU : genericPoint S ∈ (U : S.Opens) := S.basicOpen_le f hη
    obtain ⟨T, -, hTA, -, hJEqSpan⟩ := exists_finite_generators_of_isCoherentIdeal M J hV hJ U.2 hηU
    have hV' : IsAffineOpen (S.basicOpen f) := U.2.basicOpen f
    have hTA' : T ⊆ sectionImageSubalgebra M (S.basicOpen f) hη := fun t ht => by
      obtain ⟨a, rfl⟩ := hTA ht
      exact ⟨_, sectionsToField_map M (S.basicOpen_le f) hη a⟩
    rw [idealOfSections_eq_span M _ U.2 hηU hTA hJEqSpan, Ideal.map_span]
    show _ = idealOfSections M _ (S.basicOpen f)
    rw [idealOfSections_eq_span M _ hV' hη hTA' (fun x hx => hJEqSpan x (S.basicOpen_le f hx))]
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
  · have hb : S.basicOpen f = ⊥ := eq_bot_iff.2 fun x hx => (hη (genericPoint_mem hx)).elim
    have hf : f = 0 := (basicOpen_eq_bot_iff f).1 hb
    have h0 : f ∈ idealOfSections M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U := hf ▸ zero_mem _
    have hu : IsUnit ((S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom f) :=
      S.toRingedSpace.isUnit_res_basicOpen f
    show _ = idealOfSections M _ (S.basicOpen f)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ h0) hu]
    exact (eq_top_iff.2 fun a _ x hx => (hη (genericPoint_mem hx)).elim).symm

def idealSheafData : S.IdealSheafData where
  ideal U := idealOfSections M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U
  map_ideal_basicOpen U f := idealOfSections_map_basicOpen M hV hJ U f

theorem idealSheafData_ne_bot : idealSheafData M hV hJ ≠ ⊥ := by
  intro h
  obtain ⟨U, hU, hη⟩ := exists_isAffineOpen_mem (genericPoint S)
  obtain ⟨T, -, hTA, ⟨t, ht, ht0⟩, hJEqSpan⟩ := exists_finite_generators_of_isCoherentIdeal M J hV hJ hU hη
  obtain ⟨a, rfl⟩ := hTA ht
  have ha : a ∈ (idealSheafData M hV hJ).ideal ⟨U, hU⟩ := by
    show a ∈ idealOfSections M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U
    rw [idealOfSections_eq_span M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) hU hη hTA hJEqSpan]
    exact Ideal.subset_span ht
  rw [h] at ha
  have : a = 0 := ha
  exact ht0 (by rw [this, map_zero])

theorem spanIn_germGenerators (y : S) : spanIn (M.point y) (germGenerators M (idealSheafData M hV hJ) y) = J (M.point y) := by
  obtain ⟨U, hU, hy⟩ := exists_isAffineOpen_mem y
  obtain ⟨T, -, hTA, -, hJEqSpan⟩ := exists_finite_generators_of_isCoherentIdeal M J hV hJ hU (genericPoint_mem hy)
  rw [hJEqSpan y hy]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨W, hW, a, ha, rfl⟩ := (mem_germGenerators_iff M _ y z).1 hz
    have := ha y hW
    rw [hJEqSpan y hy] at this
    exact this
  · rw [Submodule.span_le]
    intro t ht
    obtain ⟨a, rfl⟩ := hTA ht
    refine Submodule.subset_span ((mem_germGenerators_iff M _ y _).2 ⟨⟨U, hU⟩, hy, a, ?_, stalkToField_germ M y U hy a⟩)
    show a ∈ idealOfSections M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) U
    rw [idealOfSections_eq_span M (isSpanAtEveryPoint_of_isCoherentIdeal M J hV hJ) hU (genericPoint_mem hy) hTA hJEqSpan]
    exact Ideal.subset_span ht

theorem idealOfSheaf_idealSheafData (x : S) : M.idealOfSheaf (idealSheafData M hV hJ) (M.point x) = J (M.point x) := by
  ext f
  rw [mem_idealOfSheaf_iff]
  constructor
  · rintro ⟨y, e, hf⟩
    rw [← e, spanIn_germGenerators M hV hJ y] at hf
    rwa [← e]
  · intro hf
    exact ⟨x, rfl, by rw [spanIn_germGenerators M hV hJ x]; exact hf⟩

end IdealOfSections

theorem existsIdealSheafOfCoherentIdeal (k : Type u) [CommRing k] : ExistsIdealSheafOfCoherentIdeal k := by
  intro K _ _ S _ M J hV hJ
  exact ⟨IdealOfSections.idealSheafData M hV hJ, IdealOfSections.idealSheafData_ne_bot M hV hJ, IdealOfSections.idealOfSheaf_idealSheafData M hV hJ⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
