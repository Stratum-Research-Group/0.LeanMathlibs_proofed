import Foliation.Curves.GlobalStep.CompactUnionStructureStatements
import Foliation.Curves.GlobalStep.PiecewiseRationalLattice
import Foliation.Curves.GlobalStep.IdealExtensionToModel
import Foliation.Curves.GlobalStep.StrongSeeingNeg

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem principal_pull_powIdeal_on_open_of_bModel {W W' V : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hW' : IsFrameBlowupModel W β W')
    (hV : IsOpenSubspace V W') {I : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ V) (hI : IsPrincipalAt (pullback W I) R) (n : ℕ) :
    IsPrincipalAt (pullback W (powIdeal I n)) R := by
  obtain ⟨J₀, hJ₀, rfl⟩ := hW'
  have hR' : R ∈ normalizedBlowup W J₀ := hV.1 hR
  have hvar : IsNormalVariety (normalizedBlowup W J₀) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).1
  obtain ⟨R₀, hR₀, hd⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).2.1.1 R hR'
  obtain ⟨a, ha⟩ := hI
  refine ⟨a ^ n, ?_⟩
  rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := I) (J := I) hW (FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hvar hR') ⟨R₀, hR₀, hd⟩).2.2 n]
  exact IdealExtension.powIdeal_eq_spanIn_pow ha n

end

end

theorem gluingIdealsExist : GluingIdealsExist.{u} := by
  intro k K _ _ _ _ D X W β hX hF
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hq19 : (19/5 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.2.2.2.2
  have hq16 : (16/5 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.2.2.2.1
  refine ⟨fun G G' _ => ?_, fun E => ?_⟩
  · obtain ⟨N₁, hN₁⟩ := FrameOfVariety.negLogIdealNormOnLocus_bounded hW hβ G.secondBlowupOpenInModel.1
    obtain ⟨N₂, hN₂⟩ := FrameOfVariety.negLogIdealNormOnLocus_bounded hW hβ G'.secondBlowupOpenInModel.1
    have ha := (G.pairData.seeψ₀ _ hq19).1.1.2.2
    have hb := (G.pairData.seeψ₀ _ hq16).1.1.2.2
    refine ⟨5 * (N₁ + N₂ + 1), (G.pairData.pψ (19/5)).N * (G.pairData.pψ (16/5)).N, by omega, Nat.mul_pos ha hb,
      ⟨(G.pairData.pψ (16/5)).N * (5 * (N₁ + N₂ + 1)), by ring⟩,
      ⟨(G.pairData.pψ (19/5)).N * (5 * (N₁ + N₂ + 1)), by ring⟩, fun w => ⟨?_, ?_⟩⟩
    · have h1 := (hN₁ w).2
      have h2 := (hN₂ w).1
      have h2' := (hN₂ w).2
      have h3 : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg _
      show negLogIdealNormOnLocus W β W G.secondModelIdeal w < _
      push_cast
      linarith
    · have h1 := (hN₁ w).1
      have h2 := (hN₂ w).2
      have h3 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
      show negLogIdealNormOnLocus W β W G'.secondModelIdeal w < _
      push_cast
      linarith
  ·
    set A := E.pairData with hA
    have s19 := A.seeψ₀ _ hq19
    have s16 := A.seeψ₀ _ hq16
    have t19 := A.seeψ₁ _ hq19
    have t16 := A.seeψ₁ _ hq16
    have pB := s19.1.1
    have pmB := s19.2.1.1
    have qB := s16.1.1
    have qmB := s16.2.1.1
    have hn₀ : IsFrameSupportedIdeal W β E.numIdeal₀ := FrameOfVariety.isFrameSupportedIdeal_powIdeal hW pmB.2.1 _
    have hd₀ : IsFrameSupportedIdeal W β E.denIdeal₀ := FrameOfVariety.isFrameSupportedIdeal_powIdeal hW pmB.1 _
    have hn₁ : IsFrameSupportedIdeal W β E.numIdeal₁ := FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW qB.1 qmB.2.1) _
    have hd₁ : IsFrameSupportedIdeal W β E.denIdeal₁ := FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW qB.2.1 qmB.1) _
    have hJ'0 := E.side.secondBlowupOpenInModel.1
    have hJ'1 := E.mirrorSide.secondBlowupOpenInModel.1
    have hI₀ : IsFrameSupportedIdeal W β E.sumIdeal₀ := FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ'0 _) hd₀) hn₀
    have hI₁ : IsFrameSupportedIdeal W β E.sumIdeal₁ := FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ'1 _) hd₁) hn₁
    refine ⟨hn₀, hd₀, hn₁, hd₁, ?_, fun w => ⟨?_, ?_⟩,
      FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hI₀ hI₁) hn₀) hd₀) hn₁) hd₁⟩
    ·
      have hp : ∀ (J' V : Model k K), IsFrameBlowupModel W β J' → IsOpenSubspace V J' →
          (∀ q ∈ psiThresholds, SeesPresentationStrongly W β V (A.pψ q) (A.pψm q)) → ∀ R ∈ V,
          IsPrincipalAt (pullback W E.numIdeal₀) R ∧ IsPrincipalAt (pullback W E.denIdeal₀) R ∧ IsPrincipalAt (pullback W E.numIdeal₁) R ∧
            IsPrincipalAt (pullback W E.denIdeal₁) R := by
        intro J' V hJ' hV hs R hR
        have a19 := (hs _ hq19).2.1.2 R hR
        have a16 := (hs _ hq16).1.2 R hR
        have b16 := (hs _ hq16).2.1.2 R hR
        exact ⟨principal_pull_powIdeal_on_open_of_bModel hW hJ' hV hR a19.2 _, principal_pull_powIdeal_on_open_of_bModel hW hJ' hV hR a19.1 _,
          principal_pull_powIdeal_on_open_of_bModel hW hJ' hV hR (principal_pull_mulIdeal hW hJ' hV hR a16.1 b16.2) _,
          principal_pull_powIdeal_on_open_of_bModel hW hJ' hV hR (principal_pull_mulIdeal hW hJ' hV hR a16.2 b16.1) _⟩
      rintro R (hR | hR)
      · exact hp _ _ ⟨A.modelIdeal₀, A.isFrameSupportedIdeal_isStructure₀.1, rfl⟩ A.isFrameSupportedIdeal_isStructure₀.2.2.1.1 A.seeψ₀ R hR
      · exact hp _ _ ⟨A.modelIdeal₁, A.isFrameSupportedIdeal_isStructure₁.1, rfl⟩ A.isFrameSupportedIdeal_isStructure₁.2.2.1.1 A.seeψ₁ R hR
    ·
      have hdiv : (A.pψ (19/5)).N ∣ E.gluingExponent * E.modelIdealValBound := E.mirrorGluingConstants.2.2.1
      have hNpos : (0 : ℝ) < (A.pψ (19/5)).N := by exact_mod_cast pB.2.2
      have he : ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) = (E.expHigh : ℝ) * (A.pψ (19/5)).N := by
        show ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) = ((E.gluingExponent * E.modelIdealValBound / (A.pψ (19/5)).N : ℕ) : ℝ) * (A.pψ (19/5)).N
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
      have hfn := congrFun s19.2.2 w
      rw [A.ψ_fn _ hq19] at hfn
      simp only [IdealQuotientPresentation.toFun] at hfn
      rw [A.ψ_N _ hq19] at hfn
      show _ = negLogIdealNorm W (powIdeal (A.pψm (19/5)).J₂ E.expHigh) w.pt - negLogIdealNorm W (powIdeal (A.pψm (19/5)).J₁ E.expHigh) w.pt
      rw [FrameOfVariety.negLogIdealNorm_powIdeal hW hβ pmB.2.1, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ pmB.1, he]
      have key : negLogIdealNorm W (A.pψm (19/5)).J₁ w.pt - negLogIdealNorm W (A.pψm (19/5)).J₂ w.pt =
          (A.pψ (19/5)).N * min (A.ψ w - ((19/5 : ℚ) : ℝ)) 0 := by
        rw [← hfn]; field_simp
      push_cast at key
      have : max 0 (19/5 - A.ψ w) = - min (A.ψ w - 19/5) 0 := by
        rcases le_total (A.ψ w - 19/5) 0 with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
      rw [this]
      linear_combination (E.expHigh : ℝ) * key
    ·
      have hdiv : (A.pψ (16/5)).N ∣ E.gluingExponent * E.modelIdealValBound := E.mirrorGluingConstants.2.2.2.1
      have he : ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) = (E.expLow : ℝ) * (A.pψ (16/5)).N := by
        show ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) = ((E.gluingExponent * E.modelIdealValBound / (A.pψ (16/5)).N : ℕ) : ℝ) * (A.pψ (16/5)).N
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
      have hNpos : (0 : ℝ) < (A.pψ (16/5)).N := by exact_mod_cast qB.2.2
      have hfn := congrFun s16.2.2 w
      have hfn0 := congrFun (A.ψ_fn _ hq16) w
      rw [A.ψ_fn _ hq16] at hfn
      simp only [IdealQuotientPresentation.toFun] at hfn hfn0
      rw [A.ψ_N _ hq16] at hfn
      show _ = negLogIdealNorm W (powIdeal (mulIdeal (A.pψ (16/5)).J₁ (A.pψm (16/5)).J₂) E.expLow) w.pt -
        negLogIdealNorm W (powIdeal (mulIdeal (A.pψ (16/5)).J₂ (A.pψm (16/5)).J₁) E.expLow) w.pt
      rw [FrameOfVariety.negLogIdealNorm_powIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW qB.1 qmB.2.1), FrameOfVariety.negLogIdealNorm_powIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW qB.2.1 qmB.1),
        FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ qB.1 qmB.2.1, FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ qB.2.1 qmB.1, he]
      have k1 : negLogIdealNorm W (A.pψ (16/5)).J₁ w.pt - negLogIdealNorm W (A.pψ (16/5)).J₂ w.pt =
          (A.pψ (16/5)).N * (A.ψ w - ((16/5 : ℚ) : ℝ)) := by
        rw [← hfn0]; field_simp
      have k2 : negLogIdealNorm W (A.pψm (16/5)).J₁ w.pt - negLogIdealNorm W (A.pψm (16/5)).J₂ w.pt =
          (A.pψ (16/5)).N * min (A.ψ w - ((16/5 : ℚ) : ℝ)) 0 := by
        rw [← hfn]; field_simp
      push_cast at k1 k2
      have : max 0 (A.ψ w - 16/5) = (A.ψ w - 16/5) - min (A.ψ w - 16/5) 0 := by
        rcases le_total (A.ψ w - 16/5) 0 with h | h
        · rw [max_eq_left h, min_eq_left h]; ring
        · rw [max_eq_right h, min_eq_right h]; ring
      rw [this]
      linear_combination (-(E.expLow : ℝ)) * k1 + (E.expLow : ℝ) * k2

end Foliation.Curves.GlobalStep
