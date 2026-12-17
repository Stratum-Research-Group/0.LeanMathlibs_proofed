import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SemistableUnitIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.GoodAndSemistableLociOpen
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem one_mem_complement_iff_of_isOpenSubspace (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) (P : Subalgebra vk.integer A.K → Prop)
    (hO : IsOpenSubspace {R ∈ A.variety | P R} A.variety) (hne : ({R ∈ A.variety | P R} : ModelSpace vk A.K).Nonempty) :
    ∀ R ∈ A.variety, (1 : A.K) ∈ complementIdeal A.variety {R ∈ A.variety | P R} R ↔ P R := by
  intro R hR
  have h := (hI.compl A.F.var hO hne).2.1 R hR
  exact h.trans ⟨fun h => h.2, fun h => ⟨hR, h⟩⟩

theorem top_mem_variety_and_good (hI : IdealSheafProperties vk) (hV : VarietyProperties vk) (A : LocalizedFrame vk) :
    ⊤ ∈ A.variety ∧ (1 : A.K) ∈ A.boundaryIdeal ⊤ ∧ HasLogCoordinates A.boundaryIdeal ⊤ := by
  have htop : (⊤ : Subalgebra vk.integer A.K) ∈ A.variety := hV.top A.F.var
  have h1 : (1 : A.K) ∈ A.F.π ⊤ := by
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := (hI.at_pt (ModelProperties.isOpenSubspace_self_of_isSeparatedVariety A.F.var) A.F.idl htop).2.2
    rw [hT, ← inv_mul_cancel₀ hf0]
    exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup.mul_mem_span Algebra.mem_top (Submodule.subset_span hfT)
  have e : A.boundaryIdeal ⊤ = A.F.π ⊤ := hI.pull_self A.F.var A.F.idl htop
  refine ⟨htop, e ▸ h1, ?_⟩
  show Nonempty (LogCoordinates ⊤ (A.boundaryIdeal ⊤))
  rw [e]
  exact A.F.reg ⊤ htop h1

theorem exists_isStableIdeal_one_mem_iff_good_and_snc (hI : IdealSheafProperties vk) (hV : VarietyProperties vk) (hM : ModelProperties vk) (hGO : GoodLocusIsOpen vk) (hGI : GoodLocusInvariant vk) (A : LocalizedFrame vk) :
    (∃ φ, A.IsStableIdeal φ ∧ ∀ R ∈ A.variety, (1 : A.K) ∈ φ R ↔ HasLogCoordinates A.F.π R) ∧
    ∃ φ, A.IsStableIdeal φ ∧ ∀ R ∈ A.variety, (1 : A.K) ∈ φ R ↔ IsSemistableAt A.F.π R := by
  have hmod : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hOX : IsOpenSubspace A.variety A.variety := ModelProperties.isOpenSubspace_self_of_isSeparatedVariety A.F.var
  obtain ⟨htop, h1top, hgtop⟩ := top_mem_variety_and_good hI hV A
  have hGI' := hGI A.F A.F.X A.F.X A.c hmod hOX ⟨⊤, htop⟩ A.F.inv
  have hGO' := hGO A.K A.j A.F A.F.X hmod
  have hps : ∀ R ∈ A.variety, A.boundaryIdeal R = A.F.π R := fun R hR => hI.pull_self A.F.var A.F.idl hR
  obtain ⟨⟨J1, hJ1, -, hr1⟩, ⟨J2, hJ2, -, hr2⟩, -⟩ := hGI'
  have key : ∀ J : IdealSheaf vk A.K, A.IsStableIdeal J → ∀ R ∈ A.variety, ((1 : A.K) ∈ J R ↔ (1 : A.K) ∈ radical R (J R)) := fun J hJ R hR => by
    obtain ⟨-, hsp, -⟩ := hI.at_pt hOX hJ.1.1 hR
    refine ⟨fun h => ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h⟩, ?_⟩
    rintro ⟨-, n, hn⟩
    rw [one_pow, hsp] at hn
    exact hn
  refine ⟨⟨J1, hJ1, fun R hR => ?_⟩, ⟨J2, hJ2, fun R hR => ?_⟩⟩
  · rw [key J1 hJ1 R hR, hr1 R hR, one_mem_complement_iff_of_isOpenSubspace hI A (HasLogCoordinates A.boundaryIdeal) hGO'.1 ⟨⊤, htop, hgtop⟩ R hR]
    show Nonempty (LogCoordinates R (A.boundaryIdeal R)) ↔ Nonempty (LogCoordinates R (A.F.π R))
    rw [hps R hR]
  · have hstop : IsSemistableAt A.boundaryIdeal ⊤ := by
      obtain ⟨C⟩ := hgtop
      exact ⟨C, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup.isSemistable_of_one_mem C h1top⟩
    rw [key J2 hJ2 R hR, hr2 R hR, one_mem_complement_iff_of_isOpenSubspace hI A (IsSemistableAt A.boundaryIdeal) hGO'.2.2 ⟨⊤, htop, hstop⟩ R hR]
    show (∃ C : LogCoordinates R (A.boundaryIdeal R), _) ↔ ∃ C : LogCoordinates R (A.F.π R), _
    rw [hps R hR]

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.GoodAndSemistableLociOpen

namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
theorem goodLocus_and_sncLocus_eq_zeroLoci {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hI : CommutativeAlgebra.IdealSheafProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) (hM : CommutativeAlgebra.ModelProperties vk)
    (hGO : GlobalPrincipalization.GoodLocusIsOpen vk) (hGI : BallFamilies.GoodLocusInvariant vk) : GoodAndSemistableLociOpen vk :=
  fun A => GoodAndSemistableLociOpen.exists_isStableIdeal_one_mem_iff_good_and_snc hI hV hM hGO hGI A
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
