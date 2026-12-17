import Desingularization.SemistableReduction.SncBlowups.GoodSncLociIdeals
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.GoodSncLociStableIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals.one_mem_complementIdeal_iff (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (P : Subalgebra k A.K → Prop)
    (hO : Desingularization.LogRegularModels.IsOpenSubspace {R ∈ A.space | P R} A.space) (hne : ({R ∈ A.space | P R} : Desingularization.LogRegularModels.Model k A.K).Nonempty) :
    ∀ R ∈ A.space, (1 : A.K) ∈ complementIdeal A.space {R ∈ A.space | P R} R ↔ P R := by
  intro R hR
  have h := (hI.compl A.F.var hO hne).2.1 R hR
  exact h.trans ⟨fun h => h.2, fun h => ⟨hR, h⟩⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals.top_mem_and_isLogRegular_top (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) :
    ⊤ ∈ A.space ∧ (1 : A.K) ∈ A.uniformizerIdeal ⊤ ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal ⊤ := by
  have htop : (⊤ : Subalgebra k A.K) ∈ A.space := hV.top A.F.var
  have h1 : (1 : A.K) ∈ A.F.π ⊤ := by
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := (hI.at_pt (NormalizedBlowupModelProperties.isOpenSubspace_self A.F.var) A.F.idl htop).2.2
    rw [hT, ← inv_mul_cancel₀ hf0]
    exact Desingularization.SemistableReduction.BallFamilies.BlowupLifts.mul_mem_spanIn Algebra.mem_top (Submodule.subset_span hfT)
  have e : A.uniformizerIdeal ⊤ = A.F.π ⊤ := hI.pull_self A.F.var A.F.idl htop
  refine ⟨htop, e ▸ h1, ?_⟩
  show Nonempty (Desingularization.LogRegularModels.LogCoordinates ⊤ (A.uniformizerIdeal ⊤))
  rw [e]
  exact A.F.reg ⊤ htop h1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals.exists_isStable_one_mem_iff_isLogRegular_and_snc (hI : CoherentIdealProperties k) (hV : NormalVarietyProperties k) (hM : NormalizedBlowupModelProperties k) (hGO : GoodLocusIsOpen k) (hGI : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) :
    (∃ φ, A.IsStable φ ∧ ∀ R ∈ A.space, (1 : A.K) ∈ φ R ↔ Desingularization.LogRegularModels.IsLogRegular A.F.π R) ∧
    ∃ φ, A.IsStable φ ∧ ∀ R ∈ A.space, (1 : A.K) ∈ φ R ↔ Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R := by
  have hmod : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hOX : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := NormalizedBlowupModelProperties.isOpenSubspace_self A.F.var
  obtain ⟨htop, h1top, hgtop⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals.top_mem_and_isLogRegular_top hI hV A
  have hGI' := hGI A.F A.F.X A.F.X A.c hmod hOX ⟨⊤, htop⟩ A.F.inv
  have hGO' := hGO A.K A.j A.F A.F.X hmod
  have hps : ∀ R ∈ A.space, A.uniformizerIdeal R = A.F.π R := fun R hR => hI.pull_self A.F.var A.F.idl hR
  refine ⟨⟨_, hGI'.1.1, fun R hR => ?_⟩, ⟨_, hGI'.2.1.1, fun R hR => ?_⟩⟩
  · rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals.one_mem_complementIdeal_iff hI A (Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal) hGO'.1 ⟨⊤, htop, hgtop⟩ R hR]
    show Nonempty (Desingularization.LogRegularModels.LogCoordinates R (A.uniformizerIdeal R)) ↔ Nonempty (Desingularization.LogRegularModels.LogCoordinates R (A.F.π R))
    rw [hps R hR]
  · have hstop : Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal ⊤ := by
      obtain ⟨C⟩ := hgtop
      exact ⟨C, Desingularization.SemistableReduction.BallFamilies.BlowupLifts.mem_monoid_iff_nonneg_of_one_mem C h1top⟩
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals.one_mem_complementIdeal_iff hI A (Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal) hGO'.2.2 ⟨⊤, htop, hstop⟩ R hR]
    show (∃ C : Desingularization.LogRegularModels.LogCoordinates R (A.uniformizerIdeal R), _) ↔ ∃ C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R), _
    rw [hps R hR]

end Desingularization.SemistableReduction.SingularLocusIdeals.GoodSncLociStableIdeals

namespace Desingularization.SemistableReduction.SingularLocusIdeals
universe u
theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.goodSncLociStableIdeals {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hI : BirationalAlgebra.CoherentIdealProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k)
    (hGO : BallPresentations.GoodLocusIsOpen k) (hGI : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals k :=
  fun A => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.GoodSncLociStableIdeals.exists_isStable_one_mem_iff_isLogRegular_and_snc hI hV hM hGO hGI A
end Desingularization.SemistableReduction.SingularLocusIdeals
