import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.AdmissibleIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadicalInUnits
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogRegularAndSncLociAreOpen
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem one_mem_complementIdeal_iff (hI : IdealSheafProperties k) (A : LocalizedFrame k) (P : Subalgebra k A.K → Prop)
    (hO : IsOpenIn {R ∈ A.space | P R} A.space) (hne : ({R ∈ A.space | P R} : BirationalSpace k A.K).Nonempty) :
    ∀ R ∈ A.space, (1 : A.K) ∈ complementIdeal A.space {R ∈ A.space | P R} R ↔ P R := by
  intro R hR
  have h := (hI.compl A.F.var hO hne).2.1 R hR
  exact h.trans ⟨fun h => h.2, fun h => ⟨hR, h⟩⟩

theorem top_mem_and_isLogRegular_top (hI : IdealSheafProperties k) (hV : VarietyProperties k) (A : LocalizedFrame k) :
    ⊤ ∈ A.space ∧ (1 : A.K) ∈ A.boundaryIdeal ⊤ ∧ IsLogRegular A.boundaryIdeal ⊤ := by
  have htop : (⊤ : Subalgebra k A.K) ∈ A.space := hV.top A.F.var
  have h1 : (1 : A.K) ∈ A.F.π ⊤ := by
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := (hI.at_pt (ModelProperties.isOpenIn_self A.F.var) A.F.idl htop).2.2
    rw [hT, ← inv_mul_cancel₀ hf0]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting.mul_mem_spanIn Algebra.mem_top (Submodule.subset_span hfT)
  have e : A.boundaryIdeal ⊤ = A.F.π ⊤ := hI.pull_self A.F.var A.F.idl htop
  refine ⟨htop, e ▸ h1, ?_⟩
  show Nonempty (LogCoordinates ⊤ (A.boundaryIdeal ⊤))
  rw [e]
  exact A.F.reg ⊤ htop h1

theorem exists_isStable_one_mem_iff_isLogRegular_and_snc (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hM : ModelProperties k) (hGO : GoodLocusIsOpen k) (hGI : GoodSncLocusInvariant k) (A : LocalizedFrame k) :
    (∃ φ, A.IsStable φ ∧ ∀ R ∈ A.space, (1 : A.K) ∈ φ R ↔ IsLogRegular A.F.π R) ∧
    ∃ φ, A.IsStable φ ∧ ∀ R ∈ A.space, (1 : A.K) ∈ φ R ↔ IsSimpleNormalCrossingsAt A.F.π R := by
  have hmod : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hOX : IsOpenIn A.space A.space := ModelProperties.isOpenIn_self A.F.var
  obtain ⟨htop, h1top, hgtop⟩ := top_mem_and_isLogRegular_top hI hV A
  have hGI' := hGI A.F A.F.X A.F.X A.c hmod hOX ⟨⊤, htop⟩ A.F.inv
  have hGO' := hGO A.K A.j A.F A.F.X hmod
  have hps : ∀ R ∈ A.space, A.boundaryIdeal R = A.F.π R := fun R hR => hI.pull_self A.F.var A.F.idl hR
  refine ⟨⟨_, hGI'.1.1, fun R hR => ?_⟩, ⟨_, hGI'.2.1.1, fun R hR => ?_⟩⟩
  · rw [one_mem_complementIdeal_iff hI A (IsLogRegular A.boundaryIdeal) hGO'.1 ⟨⊤, htop, hgtop⟩ R hR]
    show Nonempty (LogCoordinates R (A.boundaryIdeal R)) ↔ Nonempty (LogCoordinates R (A.F.π R))
    rw [hps R hR]
  · have hstop : IsSimpleNormalCrossingsAt A.boundaryIdeal ⊤ := by
      obtain ⟨C⟩ := hgtop
      exact ⟨C, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting.mem_monoid_iff_nonneg_of_one_mem C h1top⟩
    rw [one_mem_complementIdeal_iff hI A (IsSimpleNormalCrossingsAt A.boundaryIdeal) hGO'.2.2 ⟨⊤, htop, hstop⟩ R hR]
    show (∃ C : LogCoordinates R (A.boundaryIdeal R), _) ↔ ∃ C : LogCoordinates R (A.F.π R), _
    rw [hps R hR]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LogRegularAndSncLociAreOpen

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
theorem logRegularAndSncLociAreOpen_of_modelProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hI : BirationalSubalgebras.IdealSheafProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hM : BirationalSubalgebras.ModelProperties k)
    (hGO : GlobalPresentations.GoodLocusIsOpen k) (hGI : BallFamilies.GoodSncLocusInvariant k) : LogRegularAndSncLociAreOpen k :=
  fun A => LogRegularAndSncLociAreOpen.exists_isStable_one_mem_iff_isLogRegular_and_snc hI hV hM hGO hGI A
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
