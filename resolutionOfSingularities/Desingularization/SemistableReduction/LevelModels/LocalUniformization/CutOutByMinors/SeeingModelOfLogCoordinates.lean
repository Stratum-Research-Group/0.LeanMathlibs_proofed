import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LocallyGeneratedIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SeeingModelOfCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

namespace NormalizedBlowupCharts
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isOpenSubspace_self (hV : CommutativeAlgebra.VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    (h : IsSeparatedVariety W) : IsOpenSubspace W W :=
  ⟨le_rfl, fun _ hR => hV.pt h hR⟩

theorem isSeparatedVariety_normalizedBlowup (hN : NormalizedBlowupProperties vk) (A : LocalizedFrame vk) {I : IdealSheaf vk A.K} (hI : A.IsStableIdeal I) : IsSeparatedVariety (normalizedBlowup A.variety I) :=
  (hN.var A.F.var hI.1.1).1

theorem isPrincipalAt_pullback_of_mem_normalizedBlowup_idealMul (hV : CommutativeAlgebra.VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk)
    (A : LocalizedFrame vk) {I₂ Ψ : IdealSheaf vk A.K} (h2 : A.IsStableIdeal I₂) (hΨ : A.IsStableIdeal Ψ) {R₃ : Subalgebra vk.integer A.K}
    (hR₃ : R₃ ∈ normalizedBlowup A.variety (idealMul I₂ Ψ)) (hloc : CommutativeAlgebra.IsLocalSubalgebra R₃) : IsPrincipalAt (pullback A.variety Ψ) R₃ := by
  have hv2 := isSeparatedVariety_normalizedBlowup hN A h2
  have hov2 : CommutativeAlgebra.IsOver (normalizedBlowup A.variety I₂) A.variety := (hN.var A.F.var h2.1.1).2.1.1
  have hidl : IsCoherentIdealSheaf (normalizedBlowup A.variety I₂) (pullback A.variety Ψ) :=
    (hI.pull_idl A.F.var (isOpenSubspace_self hV hv2) hov2 hΨ.1.1).1
  rw [(hN2.mul A.F.var h2.1.1 hΨ.1.1).1] at hR₃
  have hvar := hN.var hv2 hidl
  obtain ⟨R₂, hR₂, hd⟩ := hvar.2.1.1 R₃ hR₃
  have e := hI.pull_pull (J := Ψ) A.F.var hv2 hov2 hloc ⟨R₂, hR₂, hd⟩
  obtain ⟨g, hg⟩ := hvar.2.2.1 R₃ hR₃
  exact ⟨g, by rw [← e]; exact hg⟩

theorem mem_normalizedBlowup_idealMul_of_isPrincipalAt (hV : CommutativeAlgebra.VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk)
    (A : LocalizedFrame vk) {I₂ Ψ : IdealSheaf vk A.K} (h2 : A.IsStableIdeal I₂) (hΨ : A.IsStableIdeal Ψ) {R : Subalgebra vk.integer A.K}
    (hR : R ∈ normalizedBlowup A.variety I₂) (hpr : IsPrincipalAt (pullback A.variety Ψ) R) : R ∈ normalizedBlowup A.variety (idealMul I₂ Ψ) := by
  have hv2 := isSeparatedVariety_normalizedBlowup hN A h2
  have hov2 : CommutativeAlgebra.IsOver (normalizedBlowup A.variety I₂) A.variety := (hN.var A.F.var h2.1.1).2.1.1
  have hidl : IsCoherentIdealSheaf (normalizedBlowup A.variety I₂) (pullback A.variety Ψ) :=
    (hI.pull_idl A.F.var (isOpenSubspace_self hV hv2) hov2 hΨ.1.1).1
  rw [(hN2.mul A.F.var h2.1.1 hΨ.1.1).1]
  exact (hN.of_princ hv2 hidl hR).2 hpr

end NormalizedBlowupCharts
open Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedBlowupCharts

theorem existsSeeingModelOfLogCoordinates {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hSS : CubeTowers.ExistsNearbyBoundingIdealForAllFrames vk) (hLI : GoodAndSemistableLociOpen vk) (hStableIdealDescends : StableIdealOnModelDescends vk)
    (hPrincipalizationRelation : PrincipalizationRelationProperties vk) (hLK : LocalizationPreservesStructure vk) (hSO : StableUnderIdealOperations vk) (hLE : CubeTowers.ExistsLocalization vk)
    (hV : CommutativeAlgebra.VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk) (hP : ValuationPointProperties vk) (hM : ModelProperties vk) : ExistsSeeingModelOfLogCoordinates vk := by
  intro A w _ η hηc J hJ h
  obtain ⟨I, hIs, ξ, hξ, hηξ, hgood, hprξ⟩ := h
  have h3 : A.IsStableIdeal (idealMul I J) := ((hSO A.K A.j A.F A.c).2 I J hIs hJ).2.1
  have hv3 := isSeparatedVariety_normalizedBlowup hN A h3
  obtain ⟨F', c', hX', hloc, pp⟩ := hLE A (idealMul I J) (normalizedBlowup A.variety (idealMul I J)) h3 (isOpenSubspace_self hV hv3)
    ⟨⊤, hV.top hv3⟩ ((hN.var A.F.var h3.1.1).2.2.2 A.F.G A.F.inv h3.1.2.1)
  have hk := hLK A (idealMul I J) F' c' pp hloc
  obtain ⟨φ, hφ, hφi⟩ := (hLI (withFrame A F' c' pp)).1
  obtain ⟨_, hcl⟩ := hStableIdealDescends A (idealMul I J) F' c' hloc hX' φ hφ
  have hξ3 : ξ ∈ F'.X := hX' ▸ mem_normalizedBlowup_idealMul_of_isPrincipalAt hV hI hN hN2 A hIs hJ hξ hprξ
  have hηL : η ∈ A.F.normalizedTube := hηc.1
  have hvF := F'.var
  have hφI : IsCoherentIdealSheaf F'.X φ := hφ.1.1
  have hη1 : idealNorm F'.X φ η = 1 := by
    have hno := hP.norm_ops hvF hφI hφI ⟨ξ, hξ3, hηξ⟩
    refine (hno.2.2.2.2.2.2 ξ hξ3 hηξ).2 ((hφi ξ hξ3).2 ?_)
    unfold HasLogCoordinates
    rw [hk.2.2.2.1 ξ hξ3]
    exact hgood
  have hmod : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety (idealMul I J)) := ⟨idealMul I J, h3.1, rfl⟩
  have hcen : ∀ z ∈ A.levelSet w, ∃ R', IsCenterOnModel A.F (idealMul I J) z R' ∧ HasLogCoordinates A.boundaryIdeal R' := by
    intro z hz
    have hzL : z ∈ A.F.normalizedTube := hz.1
    have hzη : z ∈ A.levelSet η := ⟨hzL, fun J' hJ' => (hz.2 J' hJ').trans (hηc.2 J' hJ').symm⟩
    obtain ⟨R', ⟨hR', hcR'⟩, _⟩ := hM.centre hmod hzL.1
    have hR'3 : R' ∈ F'.X := hX' ▸ hR'
    have hz1 : idealNorm F'.X φ z = 1 := (hcl η hηL z hzη).trans hη1
    have hno := hP.norm_ops hvF hφI hφI ⟨R', hR'3, hcR'⟩
    have hgd : HasLogCoordinates F'.π R' := (hφi R' hR'3).1 ((hno.2.2.2.2.2.2 R' hR'3 hcR').1 hz1)
    refine ⟨R', ⟨hR', hcR'⟩, ?_⟩
    unfold HasLogCoordinates at hgd ⊢
    rw [← hk.2.2.2.1 R' hR'3]
    exact hgd
  have hsee : ∀ z ∈ A.levelSet w, A.BoundsIdealAt (idealMul I J) J z := by
    intro z hz
    obtain ⟨R', hCn, hgd⟩ := hcen z hz
    exact (hPrincipalizationRelation A z hz.1 (idealMul I J) (idealMul I J) J h3 h3 hJ).2.2.2.1 R' hCn hgd
      (isPrincipalAt_pullback_of_mem_normalizedBlowup_idealMul hV hI hN hN2 A hIs hJ hCn.1 (hP.cen_loc hCn.2))
  obtain ⟨Z', hZ', h2⟩ := hSS A (idealMul I J) J h3 hJ
  exact ⟨Z', hZ', fun z hz => (h2 z hz.1 (hsee z hz)).1⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
