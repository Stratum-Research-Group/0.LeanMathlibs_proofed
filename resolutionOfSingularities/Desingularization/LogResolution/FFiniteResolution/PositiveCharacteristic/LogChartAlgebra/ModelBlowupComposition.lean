import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.AdmissibleIdealPullback
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem idealNorm_congr {W : BirationalSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rw [h R hR]; exact hf, rfl⟩

theorem isAdmissibleIdeal_pullback_normalizedBlowup (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) {J J' : IdealSheaf k K}
    (hJ : F.IsAdmissibleIdeal F.X J) (hJ' : F.IsAdmissibleIdeal F.X J') : F.IsAdmissibleIdeal (normalizedBlowup F.X J) (pullback F.X J') :=
  pullbackIsAdmissible_of_normalizedBlowupProperties hB hV hI hN hN2 K j F (normalizedBlowup F.X J) (normalizedBlowup F.X J) J' ⟨J, hJ, rfl⟩
    (isOpenIn_self (isNormalSeparatedVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ).1) hJ'

theorem blowupCompExists_of_normalizedBlowupCompEqBlowupMul (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosurePreservesInvariance k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupUniversalProperties k) (hPt : ValuativePointProperties k) (hCG : ClosureExtensionOfIdeal k) (hBC : NormalizedBlowupCompEqBlowupMul k) : BlowupCompExists k := by
  intro K _ _ j F J J' hJ hJ'
  obtain ⟨v1, v2, md, -, te, -⟩ := isNormalSeparatedVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  obtain ⟨d0, hd⟩ := hBC F.var hJ.1 hJ'.1
  obtain ⟨e1, e2⟩ := hd d0 le_rfl
  have hP := isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ hJ
  have hPow := (isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII (isOpenIn_self v1) hP hP).2.2.1 d0
  have hM := (isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII (isOpenIn_self v1) hPow hJ').1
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

theorem isNormalizedBlowup_normalizedBlowup (bb : BlowupCompExists k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : F.IsNormalizedBlowup W) (hJ : F.IsAdmissibleIdeal W J) :
    F.IsNormalizedBlowup (normalizedBlowup W J) := by
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨J'', d, q, e, -⟩ := bb K j F J0 J hJ0 hJ
  exact ⟨J'', q, e.symm⟩

theorem exists_common_isModification (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosurePreservesInvariance k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupUniversalProperties k) {W W' : BirationalSpace k K} (hW : F.IsNormalizedBlowup W) (hW' : F.IsNormalizedBlowup W') :
    ∃ W'', F.IsNormalizedBlowup W'' ∧ IsModification W'' W ∧ IsModification W'' W' := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨J', hJ', rfl⟩ := hW'
  have hm := (isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII (isOpenIn_self F.var) hJ hJ').1
  refine ⟨normalizedBlowup F.X (mulIdeal J J'), ⟨_, hm, rfl⟩, ?_, ?_⟩
  · rw [(hN2.mul F.var hJ.1 hJ'.1).1]
    exact (hN.var (isNormalSeparatedVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ).1 (isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ hJ').1).2.1
  · rw [(hN2.mul F.var hJ.1 hJ'.1).2, (hN2.mul F.var hJ'.1 hJ.1).1]
    exact (hN.var (isNormalSeparatedVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ').1 (isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ' hJ).1).2.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties
