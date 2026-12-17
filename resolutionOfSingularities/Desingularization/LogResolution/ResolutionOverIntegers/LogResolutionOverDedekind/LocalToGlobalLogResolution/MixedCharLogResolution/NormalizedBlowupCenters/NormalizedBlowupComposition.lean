import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.AdmissibleIdealCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.BlowupModelProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Submodule
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j}

theorem idealNorm_congr {W : PointSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : LocalSeminorm k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rw [h R hR]; exact hf, rfl⟩

theorem isAdmissibleIdeal_pullback_normalizedBlowup (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) {J J' : IdealSheaf k K}
    (hJ : F.IsAdmissibleIdeal F.X J) (hJ' : F.IsAdmissibleIdeal F.X J') : F.IsAdmissibleIdeal (normalizedBlowup F.X J) (pullback F.X J') :=
  pullbackToOpenIsAdmissibleIdeal_of_specAxioms hB hV hI hN hN2 K j F (normalizedBlowup F.X J) (normalizedBlowup F.X J) J' ⟨J, hJ, rfl⟩
    (isOpenSubspace_self_of_isNormalVariety (isNormalVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ).1) hJ'

theorem normalizedBlowupComp_of_normalizedBlowupOfNormalizedBlowup (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hIc : IntegralClosureAxioms k) (hII : IntegralClosureIdealIsHomogeneous k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupUniversalProperties k) (hPt : LocalSeminormProperties k) (hCG : ExtendByClosureIsCoherent k) (hBC : NormalizedBlowupOfNormalizedBlowup k) : NormalizedBlowupComp k := by
  intro K _ _ j F J J' hJ hJ'
  obtain ⟨v1, v2, md, -, te, -⟩ := isNormalVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ
  obtain ⟨d0, hd⟩ := hBC F.var hJ.1 hJ'.1
  obtain ⟨e1, e2⟩ := hd d0 le_rfl
  have hP := isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ hJ
  have hPow := (isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII (isOpenSubspace_self_of_isNormalVariety v1) hP hP).2.2.1 d0
  have hM := (isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII (isOpenSubspace_self_of_isNormalVariety v1) hPow hJ').1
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

theorem isBlowupModel_normalizedBlowup_of_normalizedBlowupComp (bb : NormalizedBlowupComp k) {W : PointSpace k K} {J : IdealSheaf k K} (hW : F.IsBlowupModel W) (hJ : F.IsAdmissibleIdeal W J) :
    F.IsBlowupModel (normalizedBlowup W J) := by
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨J'', d, q, e, -⟩ := bb K j F J0 J hJ0 hJ
  exact ⟨J'', q, e.symm⟩

theorem exists_isBlowupModel_common_isModification (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hIc : IntegralClosureAxioms k) (hII : IntegralClosureIdealIsHomogeneous k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupUniversalProperties k) {W W' : PointSpace k K} (hW : F.IsBlowupModel W) (hW' : F.IsBlowupModel W') :
    ∃ W'', F.IsBlowupModel W'' ∧ IsModification W'' W ∧ IsModification W'' W' := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨J', hJ', rfl⟩ := hW'
  have hm := (isAdmissibleIdeal_mul_add_pow_integralClosure_radical hI hIc hII (isOpenSubspace_self_of_isNormalVariety F.var) hJ hJ').1
  refine ⟨normalizedBlowup F.X (idealMul J J'), ⟨_, hm, rfl⟩, ?_, ?_⟩
  · rw [(hN2.mul F.var hJ.1 hJ'.1).1]
    exact (hN.var (isNormalVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ).1 (isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ hJ').1).2.1
  · rw [(hN2.mul F.var hJ.1 hJ'.1).2, (hN2.mul F.var hJ'.1 hJ.1).1]
    exact (hN.var (isNormalVariety_normalizedBlowup_of_isAdmissibleIdeal hB hV hI hN hN2 hJ').1 (isAdmissibleIdeal_pullback_normalizedBlowup hB hV hI hN hN2 hJ' hJ).1).2.1

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.BlowupModelProperties
