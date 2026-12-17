import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleBlowup
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TubeCenter
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdeals
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.AdmissibleBlowup
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem isAdmissibleIdeal_pullback_normalizedBlowup (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K) (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) {J J' : IdealSheaf vk K}
    (hJ : F.IsAdmissibleIdeal F.X J) (hJ' : F.IsAdmissibleIdeal F.X J') : F.IsAdmissibleIdeal (normalizedBlowup F.X J) (pullback F.X J') :=
  pullbackIdealQuasiCoherent_of_normalizedBlowupIdentities hB hV hI hN hN2 j F (normalizedBlowup F.X J) (normalizedBlowup F.X J) J' ⟨J, hJ, rfl⟩
    (isOpenSubspace_self_of_isSeparatedVariety (normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ).1) hJ'

theorem blowupOfBlowupIsBlowup_of_iteratedBlowupEqBlowup (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hII : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureGradingInvariant vk K) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K)
    (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) (hPt : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.RealPointProperties vk K) (hCG : ExtendByClosureProperties vk) (hBC : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IteratedBlowupEqBlowup vk K) : Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup.BlowupOfBlowupIsBlowup vk K := by
  intro j F J J' hJ hJ'
  obtain ⟨v1, v2, md, -, te, -⟩ := normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  obtain ⟨d0, hd⟩ := hBC F.var hJ.1 hJ'.1
  obtain ⟨e1, e2⟩ := hd d0 le_rfl
  have hP := isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ hJ
  have hPow := (isAdmissibleIdeal_mul_add_pow_integralClosure hI hIc hII (isOpenSubspace_self_of_isSeparatedVariety v1) hP hP).2.2.1 d0
  have hM := (isAdmissibleIdeal_mul_add_pow_integralClosure hI hIc hII (isOpenSubspace_self_of_isSeparatedVariety v1) hPow hJ').1
  obtain ⟨a, -, c, d⟩ := hCG F.var v1 hM.1
  have cπ := c F.π F.idl hM.2.2
  refine ⟨_, d0, ⟨a, d F.G F.inv v2 hM.2.1, fun R hR => ?_⟩, e2, fun w hw => ?_⟩
  · rw [hI.pull_self F.var F.idl hR]; exact cπ R hR
  · rw [← te] at hw
    have cY := hw.2.2
    rw [← hPt.norm_pull F.var v1 md.1 a cY, idealNorm_congr e1,
      (hPt.norm_ops v1 hPow.1 hJ'.1 cY).1, (hPt.norm_ops v1 hP.1 hP.1 cY).2.2.1 d0,
      hPt.norm_pull F.var v1 md.1 hJ.1 cY]

theorem isAdmissibleBlowup_normalizedBlowup (bb : Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup.BlowupOfBlowupIsBlowup vk K) {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : F.IsAdmissibleBlowup W) (hJ : F.IsAdmissibleIdeal W J) :
    F.IsAdmissibleBlowup (normalizedBlowup W J) := by
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨J'', d, q, e, -⟩ := bb j F J0 J hJ0 hJ
  exact ⟨J'', q, e.symm⟩

theorem exists_common_isAdmissibleBlowup (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hII : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureGradingInvariant vk K) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts vk K)
    (hN2 : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupIdentities vk K) {W W' : ModelSpace vk K} (hW : F.IsAdmissibleBlowup W) (hW' : F.IsAdmissibleBlowup W') :
    ∃ W'', F.IsAdmissibleBlowup W'' ∧ IsModification W'' W ∧ IsModification W'' W' := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨J', hJ', rfl⟩ := hW'
  have hm := (isAdmissibleIdeal_mul_add_pow_integralClosure hI hIc hII (isOpenSubspace_self_of_isSeparatedVariety F.var) hJ hJ').1
  refine ⟨normalizedBlowup F.X (idealMul J J'), ⟨_, hm, rfl⟩, ?_, ?_⟩
  · rw [(hN2.mul F.var hJ.1 hJ'.1).1]
    exact (hN.var (normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ).1 (isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ hJ').1).2.1
  · rw [(hN2.mul F.var hJ.1 hJ'.1).2, (hN2.mul F.var hJ'.1 hJ.1).1]
    exact (hN.var (normalizedBlowup_isSeparatedVariety_of_isAdmissibleIdeal hB hV hI hN hN2 hJ').1 (isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ' hJ).1).2.1

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.AdmissibleBlowup
