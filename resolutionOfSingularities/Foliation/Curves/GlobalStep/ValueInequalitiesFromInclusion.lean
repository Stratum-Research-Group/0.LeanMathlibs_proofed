import Foliation.Curves.GlobalStep.JoinOverNonnegLocusSetup

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

def TauIdealIntegralInclusion : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingDivisorData D X W β, ∀ R ∈ G.blowupData.pairData.chiNonnegPart₀, G.twistedTauBracket R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (powIdeal G.tauBracket G.twistExp R)

theorem GluingBlowupData.isCosupportedIn_of_powIdeal_subset {k K : Type u} [Field k] [Field K] [Algebra k K] {V : Model k K} {a c π : IdealSheaf k K} {m : ℕ}
    (ha : IsCosupportedIn V a π) (hsub : ∀ R ∈ V, powIdeal a m R ⊆ c R) : IsCosupportedIn V c π := by
  intro R hR x hx
  obtain ⟨hxR, n, hn⟩ := ha R hR hx
  refine ⟨hxR, n * m, ?_⟩
  rw [pow_mul]
  apply Submodule.subset_span
  apply hsub R hR
  exact Submodule.pow_mem_pow _ hn m

theorem bracketPushforwardIntegralClosureBound_of_tauIdealIntegralInclusion (hI : TauIdealIntegralInclusion.{u}) : BracketPushforwardIntegralClosureBound.{u} := by
  intro k K _ _ _ _ D X W β hX hF G
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨hI k K D X W β hX hF G, ?_⟩
  intro w hw
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have E := GluingBlowupData.modificationFacts hX hF G.blowupData.pairData
  have hW₀B : IsFrameBlowupModel W β G.blowupData.pairData.normalizedBlowup₀ := ⟨G.blowupData.pairData.modelIdeal₀, G.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1, rfl⟩
  have hwt : w ∈ tube W β G.blowupData.pairData.chiNonnegPart₀ := by rw [E.tube_nonnegPart₀]; exact hw
  obtain ⟨R, hR, hcw⟩ := hwt
  have hVχv : IsNormalVariety G.blowupData.pairData.chiNonnegPart₀ := GluingBlowupData.isVariety_of_isOpenIn E.isVariety_blowup₀ E.Vχ₀o ⟨R, hR⟩
  have hcw' : ∃ R ∈ G.blowupData.pairData.chiNonnegPart₀, w.pt.HasCenter R := ⟨R, hR, hcw⟩
  obtain ⟨haTI, haTsub, -⟩ := G.isTwistedBracketPower_centre
  obtain ⟨haTpI, haTpsub, -⟩ := G.isTwistedBracketPower_twisted
  obtain ⟨-, hacos, -, -⟩ := G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  obtain ⟨hM0, -, -, -, haPc⟩ := G.twistedPowIdeal_spec
  have hcT : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.tauBracket (pullback W β) := GluingBlowupData.isCosupportedIn_of_powIdeal_subset hacos haTsub
  have hcTp : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.twistedTauBracket (pullback W β) := GluingBlowupData.isCosupportedIn_of_powIdeal_subset haPc haTpsub
  have pos : ∀ {J : IdealSheaf k K}, IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ J → IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ J (pullback W β) →
      0 < idealNorm G.blowupData.pairData.chiNonnegPart₀ J w.pt := fun hJ hc =>
    (modelProperties k).idealNorm_pos (FrameOfVariety.isModel_of_isFrameBlowupModel hWv hβ hW₀B) E.Vχ₀o hJ hc ⟨w.2.1.1, w.2.1.2.1, R, hR, hcw⟩
  have pT := pos haTI hcT
  have pTp := pos haTpI hcTp

  have hpow : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ (powIdeal G.tauBracket G.twistExp) := ((ChartProperties.idealSheafAxioms k).ops haTI haTI).2.2.1 G.twistExp
  have hicl : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (powIdeal G.tauBracket G.twistExp)) := (ChartProperties.integralClosureAxioms k).idl hpow
  have hle : idealNorm G.blowupData.pairData.chiNonnegPart₀ G.twistedTauBracket w.pt ≤ idealNorm G.blowupData.pairData.chiNonnegPart₀ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (powIdeal G.tauBracket G.twistExp)) w.pt :=
    FrameOfVariety.inorm_mono hVχv haTpI hicl (fun R' hR' => hI k K D X W β hX hF G R' hR') hcw'
  have hno := (ChartProperties.valuationPointAxioms k).norm_ops hVχv hpow hpow hcw'
  have hno' := (ChartProperties.valuationPointAxioms k).norm_ops hVχv haTI haTI hcw'
  rw [hno.2.2.2.1, hno'.2.2.1] at hle
  have hlog : Real.log (idealNorm G.blowupData.pairData.chiNonnegPart₀ G.twistedTauBracket w.pt) ≤ G.twistExp * Real.log (idealNorm G.blowupData.pairData.chiNonnegPart₀ G.tauBracket w.pt) := by
    rw [← Real.log_pow]; exact Real.log_le_log pTp hle
  have hA : (G.twistExp : ℝ) * G.tauBracketVal w ≤ G.twistedTauBracketVal w := by
    unfold GluingDivisorData.tauBracketVal GluingDivisorData.twistedTauBracketVal negLogIdealNorm
    have hm : (0 : ℝ) ≤ G.tauMult := Nat.cast_nonneg _
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hm
    linarith
  have hM0' : (0 : ℝ) ≤ G.twistExp := Nat.cast_nonneg _
  have hAb : (G.twistExp : ℝ) * G.tauBracketValMin w ≤ G.twistedTauBracketValMin w := by
    unfold GluingDivisorData.tauBracketValMin GluingDivisorData.twistedTauBracketValMin
    rw [mul_min_of_nonneg _ _ hM0']
    exact min_le_min hA le_rfl
  refine ⟨hA, hAb, ?_⟩
  unfold GluingDivisorData.defectFun
  apply div_nonneg (by linarith) (Nat.cast_nonneg _)

end Foliation.Curves.GlobalStep
