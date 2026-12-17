import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleIdealPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem idealNorm_congr {W : ModelSpace vk K} {I J : IdealSheaf vk K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint vk K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rw [h R hR]; exact hf, rfl⟩

theorem isAdmissibleIdeal_pullback_normalizedBlowup (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk) {J J' : IdealSheaf vk K}
    (hJ : F.IsAdmissibleIdeal F.X J) (hJ' : F.IsAdmissibleIdeal F.X J') : F.IsAdmissibleIdeal (normalizedBlowup F.X J) (pullback F.X J') :=
  pullbackIsAdmissibleIdeal hB hV hI hN hN2 K j F (normalizedBlowup F.X J) (normalizedBlowup F.X J) J' ⟨J, hJ, rfl⟩
    (isOpenSubspace_self_of_isSeparatedVariety (normalizedBlowup_isSeparatedVariety_and_isModification hB hV hI hN hN2 hJ).1) hJ'

theorem blowupOfBlowupIsBlowup (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hII : IntegralClosureIdealInvariant vk) (hN : NormalizedBlowupProperties vk)
    (hN2 : NormalizedBlowupUniversalProperty vk) (hPt : ValuationPointProperties vk) (hCG : ExtendByClosureProperties vk) (hBC : NormalizedBlowupCompEq vk) : BlowupOfBlowupIsBlowup vk := by
  intro K _ _ j F J J' hJ hJ'
  obtain ⟨v1, v2, md, -, te, -⟩ := normalizedBlowup_isSeparatedVariety_and_isModification hB hV hI hN hN2 hJ
  obtain ⟨d0, hd⟩ := hBC F.var hJ.1 hJ'.1
  obtain ⟨e1, e2⟩ := hd d0 le_rfl
  have hP := isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ hJ
  have hPow := (isAdmissibleIdeal_mul_add_pow_integralClosure hI hIc hII (isOpenSubspace_self_of_isSeparatedVariety v1) hP hP).2.2.1 d0
  have hM := (isAdmissibleIdeal_mul_add_pow_integralClosure hI hIc hII (isOpenSubspace_self_of_isSeparatedVariety v1) hPow hJ').1
  obtain ⟨a, -, c, d⟩ := hCG F.var v1 hM.1
  have cπ := c F.π F.idl hM.2.2
  refine ⟨_, d0, ⟨a, d F.G F.inv v2 hM.2.1, fun R hR => ?_⟩, e2, fun w hw => ?_⟩
  · rw [hI.pull_self F.var F.idl hR]
    exact cπ R hR
  · rw [← te] at hw
    have cY := hw.2.2
    rw [← hPt.norm_pull F.var v1 md.1 a cY, idealNorm_congr e1,
      (hPt.norm_ops v1 hPow.1 hJ'.1 cY).1, (hPt.norm_ops v1 hP.1 hP.1 cY).2.2.1 d0,
      hPt.norm_pull F.var v1 md.1 hJ.1 cY]

theorem isAdmissibleBlowup_normalizedBlowup (bb : BlowupOfBlowupIsBlowup vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : F.IsAdmissibleBlowup W) (hJ : F.IsAdmissibleIdeal W J) :
    F.IsAdmissibleBlowup (normalizedBlowup W J) := by
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨J'', d, q, e, -⟩ := bb K j F J0 J hJ0 hJ
  exact ⟨J'', q, e.symm⟩

theorem exists_common_isModification (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hII : IntegralClosureIdealInvariant vk) (hN : NormalizedBlowupProperties vk)
    (hN2 : NormalizedBlowupUniversalProperty vk) {W W' : ModelSpace vk K} (hW : F.IsAdmissibleBlowup W) (hW' : F.IsAdmissibleBlowup W') :
    ∃ W'', F.IsAdmissibleBlowup W'' ∧ IsModification W'' W ∧ IsModification W'' W' := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨J', hJ', rfl⟩ := hW'
  have hm := (isAdmissibleIdeal_mul_add_pow_integralClosure hI hIc hII (isOpenSubspace_self_of_isSeparatedVariety F.var) hJ hJ').1
  refine ⟨normalizedBlowup F.X (idealMul J J'), ⟨_, hm, rfl⟩, ?_, ?_⟩
  · rw [(hN2.mul F.var hJ.1 hJ'.1).1]
    exact (hN.var (normalizedBlowup_isSeparatedVariety_and_isModification hB hV hI hN hN2 hJ).1 (isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ hJ').1).2.1
  · rw [(hN2.mul F.var hJ.1 hJ'.1).2, (hN2.mul F.var hJ'.1 hJ.1).1]
    exact (hN.var (normalizedBlowup_isSeparatedVariety_and_isModification hB hV hI hN hN2 hJ').1 (isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ' hJ).1).2.1

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
