import Foliation.Curves.GlobalStep.CompactUnionStructureStatements
import Foliation.Curves.GlobalStep.PiecewiseRationalLattice

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem principal_pull_mulIdeal {W W' V : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hW' : IsFrameBlowupModel W β W')
    (hV : IsOpenSubspace V W') {I J : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ V)
    (hI : IsPrincipalAt (pullback W I) R) (hJ : IsPrincipalAt (pullback W J) R) : IsPrincipalAt (pullback W (mulIdeal I J)) R := by
  obtain ⟨J₀, hJ₀, rfl⟩ := hW'
  have hR' : R ∈ normalizedBlowup W J₀ := hV.1 hR
  have hvar : IsNormalVariety (normalizedBlowup W J₀) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).1
  obtain ⟨R₀, hR₀, hd⟩ := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).2.1.1 R hR'
  obtain ⟨a, ha⟩ := hI
  obtain ⟨b, hb⟩ := hJ
  refine ⟨a * b, ?_⟩
  rw [((ChartProperties.idealSheafAxioms k).pull_ops hW (FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hvar hR') ⟨R₀, hR₀, hd⟩).1]
  exact FrameOfVariety.mulIdeal_eq_spanIn_mul ha hb

end

theorem strongSeeingOfNeg : StrongSeeingOfNeg.{u} := by
  intro k K _ _ _ _ D X W β hX hF W' V hW' hV p p' hN hs
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨⟨hpB, hpP⟩, ⟨hp'B, hp'P⟩, hfn⟩ := hs
  have hneg : p.neg.toFun W β = (fun w => - p.toFun W β w) := by
    funext w
    simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.neg]
    ring
  refine ⟨hneg, ⟨⟨hpB.2.1, hpB.1, hpB.2.2⟩, fun R hR => ⟨(hpP R hR).2, (hpP R hR).1⟩⟩,
    ⟨⟨FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp'B.1 hpB.2.1, FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp'B.2.1 hpB.1, hpB.2.2⟩, fun R hR =>
      ⟨principal_pull_mulIdeal hW hW' hV hR (hp'P R hR).1 (hpP R hR).2,
        principal_pull_mulIdeal hW hW' hV hR (hp'P R hR).2 (hpP R hR).1⟩⟩, ?_⟩
  rw [hneg]
  funext w
  have h1 := congrFun hfn w
  simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.negMin] at h1 ⊢
  rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hp'B.1 hpB.2.1 w, FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hp'B.2.1 hpB.1 w]
  rw [hN] at h1
  set a₁ := negLogIdealNorm W p.J₁ w.pt
  set a₂ := negLogIdealNorm W p.J₂ w.pt
  set a₃ := negLogIdealNorm W p'.J₁ w.pt
  set a₄ := negLogIdealNorm W p'.J₂ w.pt
  set n : ℝ := (p.N : ℝ)
  have e1 : (a₃ + a₂ - (a₄ + a₁)) / n = (a₃ - a₄) / n - (a₁ - a₂) / n := by ring
  rw [e1, h1]
  rcases le_total ((a₁ - a₂) / n) 0 with h | h
  · rw [min_eq_left h, min_eq_right (by linarith : (0 : ℝ) ≤ -((a₁ - a₂) / n))]
    ring
  · rw [min_eq_right h, min_eq_left (by linarith : -((a₁ - a₂) / n) ≤ 0)]
    ring

end Foliation.Curves.GlobalStep
