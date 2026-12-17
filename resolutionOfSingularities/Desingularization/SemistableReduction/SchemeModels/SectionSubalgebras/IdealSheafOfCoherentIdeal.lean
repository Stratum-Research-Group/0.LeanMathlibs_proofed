import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealOfSections
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

namespace SectionSubalgebras
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

noncomputable def germGenerators (I : S.IdealSheafData) (y : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : y ∈ (U : S.Opens),
    (fun a => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField y).hom ((S.presheaf.germ (U : S.Opens) y h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem mem_idealOfIdealSheaf_iff (I : S.IdealSheafData) (R : Subalgebra k K) (f : K) :
    f ∈ M.idealOfIdealSheaf I R ↔ ∃ y, M.stalkSubalgebra y = R ∧ f ∈ _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germGenerators M I y) := by
  exact Iff.rfl

theorem mem_germGenerators_iff (I : S.IdealSheafData) (y : S) (z : K) :
    z ∈ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germGenerators M I y ↔ ∃ U : S.affineOpens, ∃ h : y ∈ (U : S.Opens), ∃ a ∈ I.ideal U,
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.stalkToField M y ((S.presheaf.germ (U : S.Opens) y h).hom a) = z := by
  simp only [germGenerators, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨U, h, a, ha, rfl⟩
    exact ⟨U, h, a, ha, rfl⟩
  · rintro ⟨U, h, a, ha, rfl⟩
    exact ⟨U, h, a, ha, rfl⟩

theorem isPointwiseSubmodule_of_isCoherentIdeal (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks J) : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IsPointwiseSubmodule M J := by
  intro x
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  obtain ⟨T, -, -, -, hT⟩ :=
    exists_finite_generators_of_isCoherentIdeal M J hV hJ hU (genericPoint_mem hx)
  exact ⟨T, hT x hx⟩

variable {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks J)

theorem idealOfSections_map_basicOpen (U : S.affineOpens) (f : Γ(S, U)) :
    (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealOfSections M (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.isPointwiseSubmodule_of_isCoherentIdeal M J hV hJ) U).map (S.presheaf.map (homOfLE <| S.basicOpen_le f).op).hom =
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealOfSections M (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.isPointwiseSubmodule_of_isCoherentIdeal M J hV hJ) (S.affineBasicOpen f) := by
  change _ = idealOfSections M (isPointwiseSubmodule_of_isCoherentIdeal M J hV hJ) (S.basicOpen f)
  by_cases hη : genericPoint S ∈ S.basicOpen f
  · have hηU : genericPoint S ∈ (U : S.Opens) := S.basicOpen_le f hη
    have hD : IsAffineOpen (S.basicOpen f) := U.2.basicOpen f
    obtain ⟨T, -, hTsub, -, hT⟩ :=
      exists_finite_generators_of_isCoherentIdeal M J hV hJ U.2 hηU
    have hTsub' : T ⊆ sectionsSubalgebra M (S.basicOpen f) hη := by
      intro t ht
      obtain ⟨a, rfl⟩ : ∃ a, sectionsToField M U hηU a = t := hTsub ht
      exact ⟨_, sectionsToField_restrict M (S.basicOpen_le f) hη a⟩
    rw [idealOfSections_eq_span M _ U.2 hηU hTsub hT,
      idealOfSections_eq_span M _ hD hη hTsub' (fun x hx => hT x (S.basicOpen_le f hx)),
      Ideal.map_span]
    congr 1
    ext b
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [sectionsToField_restrict]
      exact ha
    · intro hb
      obtain ⟨a, ha⟩ : ∃ a, sectionsToField M U hηU a = sectionsToField M (S.basicOpen f) hη b :=
        hTsub hb
      refine ⟨a, ?_, ?_⟩
      · rw [ha]
        exact hb
      · apply sectionsToField_injective M _ hη
        rw [sectionsToField_restrict]
        exact ha
  · have hD : S.basicOpen f = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      exact absurd (genericPoint_mem hx) hη
    have : Subsingleton Γ(S, S.basicOpen f) :=
      CommRingCat.subsingleton_of_isTerminal (S.sheaf.isTerminalOfEqEmpty hD)
    ext b
    rw [Subsingleton.elim b 0]
    constructor <;> intro _ <;> exact Ideal.zero_mem _

def idealSheafOfCoherentIdeal : S.IdealSheafData where
  ideal U := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealOfSections M (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.isPointwiseSubmodule_of_isCoherentIdeal M J hV hJ) U
  map_ideal_basicOpen U f := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealOfSections_map_basicOpen M hV hJ U f

theorem idealSheafOfCoherentIdeal_ne_bot : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealSheafOfCoherentIdeal M hV hJ ≠ ⊥ := by
  intro h
  obtain ⟨U, hU, hηU⟩ := exists_isAffineOpen_mem (genericPoint S)
  obtain ⟨T, -, hTsub, ⟨t, htT, ht0⟩, hT⟩ :=
    exists_finite_generators_of_isCoherentIdeal M J hV hJ hU hηU
  obtain ⟨a, rfl⟩ : ∃ a, sectionsToField M U hηU a = t := hTsub htT
  have ha : a ∈ (idealSheafOfCoherentIdeal M hV hJ).ideal ⟨U, hU⟩ := by
    change a ∈ idealOfSections M (isPointwiseSubmodule_of_isCoherentIdeal M J hV hJ) U
    rw [idealOfSections_eq_span M _ hU hηU hTsub hT]
    exact Ideal.subset_span htT
  rw [h, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at ha
  exact ht0 (by rw [ha, map_zero])

theorem spanIn_germGenerators_idealSheafOfCoherentIdeal (y : S) : _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra y) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germGenerators M (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealSheafOfCoherentIdeal M hV hJ) y) = J (M.stalkSubalgebra y) := by
  apply Set.Subset.antisymm
  · obtain ⟨T, hT⟩ := isPointwiseSubmodule_of_isCoherentIdeal M J hV hJ y
    rw [hT]
    unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro z hz
    rw [mem_germGenerators_iff] at hz
    obtain ⟨U, hyU, a, ha, rfl⟩ := hz
    have h1 : stalkToField M y ((S.presheaf.germ (U : S.Opens) y hyU).hom a) ∈
        J (M.stalkSubalgebra y) := ha y hyU
    rw [hT] at h1
    exact h1
  · obtain ⟨U, hU, hyU⟩ := exists_isAffineOpen_mem y
    have hηU := genericPoint_mem hyU
    obtain ⟨T, -, hTsub, -, hT⟩ :=
      exists_finite_generators_of_isCoherentIdeal M J hV hJ hU hηU
    rw [hT y hyU]
    unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe]
    apply Submodule.span_mono
    intro t ht
    obtain ⟨a, rfl⟩ : ∃ a, sectionsToField M U hηU a = t := hTsub ht
    rw [mem_germGenerators_iff]
    refine ⟨⟨U, hU⟩, hyU, a, ?_, ?_⟩
    · change a ∈ idealOfSections M (isPointwiseSubmodule_of_isCoherentIdeal M J hV hJ) U
      rw [idealOfSections_eq_span M _ hU hηU hTsub hT]
      exact Ideal.subset_span ht
    · change M.φ ((stalkToFunctionField y).hom ((S.presheaf.germ U y hyU).hom a)) =
        M.φ ((S.presheaf.germ U (genericPoint S) hηU).hom a)
      rw [stalkToFunctionField_germ]

theorem idealOfIdealSheaf_idealSheafOfCoherentIdeal (x : S) : M.idealOfIdealSheaf (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.idealSheafOfCoherentIdeal M hV hJ) (M.stalkSubalgebra x) = J (M.stalkSubalgebra x) := by
  ext f
  rw [mem_idealOfIdealSheaf_iff]
  constructor
  · rintro ⟨y, hy, hf⟩
    rw [← hy, spanIn_germGenerators_idealSheafOfCoherentIdeal M hV hJ y, hy] at hf
    exact hf
  · intro hf
    refine ⟨x, rfl, ?_⟩
    rw [spanIn_germGenerators_idealSheafOfCoherentIdeal M hV hJ x]
    exact hf

end SectionSubalgebras

theorem idealSheafOfCoherentIdeal (k : Type u) [Field k] : Desingularization.SemistableReduction.SchemeModels.IdealSheafOfCoherentIdeal k := by
  intro K _ _ S _ M J hV hJ
  exact ⟨SectionSubalgebras.idealSheafOfCoherentIdeal M hV hJ,
    SectionSubalgebras.idealSheafOfCoherentIdeal_ne_bot M hV hJ,
    fun x => SectionSubalgebras.idealOfIdealSheaf_idealSheafOfCoherentIdeal M hV hJ x⟩

end Desingularization.SemistableReduction.SchemeModels
