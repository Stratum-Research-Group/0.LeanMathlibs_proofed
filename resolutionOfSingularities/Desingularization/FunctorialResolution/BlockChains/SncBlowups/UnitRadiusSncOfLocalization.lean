import Desingularization.SemistableReduction.SncBlowups.UnitRadiusSncOfLocalization
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.UnitRadiusSncDefs
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.unitRadiusSncOfLocalization_of_existsLocalization {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hLE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.UnitRadiusSncOfLocalization k := by
  refine ⟨?_, ?_⟩
  · intro A I I' F' c' pp hIst hloc hover hsnc R hR m' hm' q hq hu
    obtain ⟨m, hm, hmm⟩ := exists_mem_of_forall₂_right hloc.lifts m' hm'
    have hq' : q ∈ m.presentationsAt R := hmm R hR ▸ hq
    have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
    have hRn : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I' := hloc.op.1 hR
    obtain ⟨R1, hR1, hdom⟩ := hover R hRn
    have hR1' := hR1
    obtain ⟨R₀', hR₀', -, -, -, -, -, -, hd1⟩ := hR1'
    obtain ⟨i, rfl, R₀, hR₀, hd0⟩ := hq'
    have hR₀X : R₀ ∈ A.space := (m.chart i).2.1 hR₀
    have hlocR := isLocalSubalgebra_of_mem hB hV F'.var hR
    have he : R₀ = R₀' := hV.dom_eq hX hR₀X hR₀' hlocR hd0 (dominates_trans hdom hd1)
    subst he
    have hT0 : (m.p i).T ∈ R₀ := (hB.spec_iff.1 hR₀).2.1 (m.chart i).2.2.1.1
    have hU1 : Desingularization.LogRegularModels.IsUnitIn R1 (m.p i).T := isUnitIn_of_dominates hdom (hd1.1 hT0) hu
    have hvar := hN.var hX hIst.1.1
    obtain ⟨F1, c1, hX1, hloc1, pp1⟩ := hLE A I (Desingularization.LogRegularModels.normalizedBlowup A.space I) hIst (isOpenSubspace_self hV hvar.1) ⟨R1, hR1⟩
      (hvar.2.2.2 A.F.G A.F.inv hIst.1.2.1)
    obtain ⟨m1, hm1, hmm1⟩ := exists_mem_of_forall₂_left hloc1.lifts m hm
    have hR1F : R1 ∈ F1.X := hX1 ▸ hR1
    have hq1 : m.p i ∈ m1.presentationsAt R1 := by
      rw [hmm1 R1 hR1F]; exact ⟨i, rfl, R₀, hR₀, hd1⟩
    obtain ⟨C, -⟩ := c1.unit m1 hm1 R1 hR1F _ hq1 hU1
    have e : Desingularization.LogRegularModels.pullback F1.X F1.π R1 = A.uniformizerIdeal R1 := by
      rw [pullback_apply_of_mem hI F1.var F1.idl hR1F, hloc1.π_eq R1 hR1F]
    have hgood : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R1 := ⟨e ▸ C⟩
    have hS := hsnc R hRn R1 hR1 hdom hgood
    show Desingularization.LogRegularModels.IsRegularWithNormalCrossings F'.π R
    unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hS ⊢
    rw [hloc.π_eq R hR]
    exact hS
  · intro A F' c' pp hU hloc R hR m' hm' q hq hu
    obtain ⟨m, hm, hmm⟩ := exists_mem_of_forall₂_right hloc.lifts m' hm'
    have hq' : q ∈ m.presentationsAt R := hmm R hR ▸ hq
    have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
    have h1 : Desingularization.LogRegularModels.IsCoherentIdeal A.space BirationalAlgebra.oneIdeal := (hI.ops A.F.idl A.F.idl).2.2.2.2
    have hRX : R ∈ A.space := mem_of_mem_normalizedBlowup_oneIdeal hB hV hN hX h1 (hloc.op.1 hR)
    have hS := hU R hRX m hm q hq' hu
    show Desingularization.LogRegularModels.IsRegularWithNormalCrossings F'.π R
    unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hS ⊢
    rw [hloc.π_eq R hR, pullback_apply_of_mem hI hX A.F.idl hRX]
    exact hS
end Desingularization.SemistableReduction.SingularLocusIdeals
