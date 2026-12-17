import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TwistedSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace TwistedMoveLift.TeichmullerTwist

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {l : ℕ} (G : TorusGrading k K' l)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}
variable (A : Subalgebra k K') (hA : G.IsHomogeneous A) (Q : UntiltPoint Vp k K' tt) (hAQ : A ≤ Q.R) (γ : Fin l → Oˣ)
variable [IsDomain (UntiltRing Vp Q.ξ)]

theorem exists_decompose_notMem (q : Ideal A) {b : A} (hb : b ∉ q) :
    letI := gradedRing G A hA
    ∃ w, ((DirectSum.decompose (gradingPiece G A) b w : A)) ∉ q := by
  letI := gradedRing G A hA
  classical
  by_contra h
  push_neg at h
  apply hb
  rw [← DirectSum.sum_support_decompose (gradingPiece G A) b]
  exact Ideal.sum_mem _ fun w _ => h w

theorem twistedEval_ne_zero_iff {w : Fin l → ℤ} {a : A} (ha : (a : K') ∈ G.pc w) :
    twistedSpecializationOn G A hA Q hAQ γ a ≠ 0 ↔ Q.η ⟨a, hAQ a.2⟩ ≠ 0 := by
  rw [twistedEval_apply_of_mem_piece G A hA Q hAQ γ ha, ne_eq, ne_eq, Units.mul_right_eq_zero]

theorem mem_iff_eval_eq_zero {q : Ideal A} (hq : q.IsPrime) (hQq : Q.R = localizationAt A q) (a : A) :
    a ∈ q ↔ Q.η ⟨a, hAQ a.2⟩ = 0 := by
  have h : IsUnitIn Q.R (a : K') ↔ IsUnitIn (localizationAt A q) (a : K') := by rw [hQq]
  rw [Q.ker, ← not_iff_not, not_not, ← AdjoinInverseChart.isUnitIn_localizationAt_iff hq a]
  exact h.symm

theorem mem_twistedSupport_of_mem_support (hQA : Q.R ∈ spec A) {u : Fin l → ℤ} {f : K'} (hfu : f ∈ G.pc u) (hf : f ∈ Q.R) :
    ∃ h₀ : f ∈ twistedSupport G A hA Q hAQ γ,
      twistedSpecialization G A hA Q hAQ γ ⟨f, h₀⟩ = (characterValue (teichmullerUnits Q γ) u : UntiltField Vp Q.ξ) * Q.η ⟨f, hf⟩ := by
  letI := gradedRing G A hA
  obtain ⟨q, hq, hQq⟩ := hQA
  have hf' := hf
  rw [hQq] at hf'
  obtain ⟨a, b, hb, hfab⟩ := (AdjoinInverseChart.mem_localizationAt_iff hq).1 hf'
  have hb0 : (b : K') ≠ 0 := AdjoinInverseChart.coe_ne_zero_of_not_mem hb
  have hfb : f * (b : K') = a := by rw [hfab, div_mul_cancel₀ _ hb0]
  obtain ⟨w, hw⟩ := exists_decompose_notMem G A hA q hb
  set bw : A := (DirectSum.decompose (gradingPiece G A) b w : A) with hbw
  set aw : A := (DirectSum.decompose (gradingPiece G A) a (u + w) : A) with haw
  have hcm : f * (bw : K') = aw := decompose_add_mul_of_mem_piece G A hA hfu hfb w
  have hbwp : (bw : K') ∈ G.pc w := (DirectSum.decompose (gradingPiece G A) b w).2
  have hawp : (aw : K') ∈ G.pc (u + w) := (DirectSum.decompose (gradingPiece G A) a (u + w)).2
  have hηb : Q.η ⟨bw, hAQ bw.2⟩ ≠ 0 := fun h => hw ((mem_iff_eval_eq_zero A Q hAQ hq hQq bw).2 h)
  have hψb : twistedSpecializationOn G A hA Q hAQ γ bw ≠ 0 := (twistedEval_ne_zero_iff G A hA Q hAQ γ hbwp).2 hηb
  have hbw0 : (bw : K') ≠ 0 := fun h => hηb (by
    have : (⟨bw, hAQ bw.2⟩ : Q.R) = 0 := Subtype.ext h
    rw [this, map_zero])
  have hbq0 : bw ∉ twistedKernel G A hA Q hAQ γ := fun h => hψb (RingHom.mem_ker.1 h)
  have h₀ : f ∈ twistedSupport G A hA Q hAQ γ :=
    (AdjoinInverseChart.mem_localizationAt_iff inferInstance).2 ⟨aw, bw, hbq0, by rw [← hcm, mul_div_cancel_right₀ _ hbw0]⟩
  refine ⟨h₀, ?_⟩
  have e0 : (⟨f, h₀⟩ : twistedSupport G A hA Q hAQ γ) * ⟨bw, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ bw.2⟩ =
      ⟨aw, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ aw.2⟩ := Subtype.ext hcm
  have e1 := congrArg (twistedSpecialization G A hA Q hAQ γ) e0
  rw [map_mul, twistedSpecialization_mk, twistedSpecialization_mk, twistedEval_apply_of_mem_piece G A hA Q hAQ γ hbwp, twistedEval_apply_of_mem_piece G A hA Q hAQ γ hawp, characterValue_add,
    Units.val_mul] at e1
  have eQ : (⟨f, hf⟩ : Q.R) * ⟨bw, hAQ bw.2⟩ = ⟨aw, hAQ aw.2⟩ := Subtype.ext hcm
  have e2 := congrArg Q.η eQ
  rw [map_mul] at e2
  rw [← e2] at e1
  have hne : (characterValue (teichmullerUnits Q γ) w : UntiltField Vp Q.ξ) * Q.η ⟨bw, hAQ bw.2⟩ ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) hηb
  apply mul_right_cancel₀ hne
  calc twistedSpecialization G A hA Q hAQ γ ⟨f, h₀⟩ * ((characterValue (teichmullerUnits Q γ) w : UntiltField Vp Q.ξ) * Q.η ⟨bw, hAQ bw.2⟩)
      = (characterValue (teichmullerUnits Q γ) u : UntiltField Vp Q.ξ) * (characterValue (teichmullerUnits Q γ) w : UntiltField Vp Q.ξ) * (Q.η ⟨f, hf⟩ * Q.η ⟨bw, hAQ bw.2⟩) := e1
    _ = (characterValue (teichmullerUnits Q γ) u : UntiltField Vp Q.ξ) * Q.η ⟨f, hf⟩ * ((characterValue (teichmullerUnits Q γ) w : UntiltField Vp Q.ξ) * Q.η ⟨bw, hAQ bw.2⟩) := by
      ring

theorem mem_support_of_mem_twistedSupport (hQA : Q.R ∈ spec A) {u : Fin l → ℤ} {f : K'} (hfu : f ∈ G.pc u) (h₀ : f ∈ twistedSupport G A hA Q hAQ γ) :
    f ∈ Q.R := by
  letI := gradedRing G A hA
  obtain ⟨q, hq, hQq⟩ := hQA
  obtain ⟨a, b, hb, hfab⟩ := (AdjoinInverseChart.mem_localizationAt_iff inferInstance).1 h₀
  have hb0 : (b : K') ≠ 0 := AdjoinInverseChart.coe_ne_zero_of_not_mem hb
  have hfb : f * (b : K') = a := by rw [hfab, div_mul_cancel₀ _ hb0]
  obtain ⟨w, hw⟩ := exists_decompose_notMem G A hA (twistedKernel G A hA Q hAQ γ) hb
  set bw : A := (DirectSum.decompose (gradingPiece G A) b w : A) with hbw
  have hcm : f * (bw : K') = (DirectSum.decompose (gradingPiece G A) a (u + w) : A) := decompose_add_mul_of_mem_piece G A hA hfu hfb w
  have hbwp : (bw : K') ∈ G.pc w := (DirectSum.decompose (gradingPiece G A) b w).2
  have hψb : twistedSpecializationOn G A hA Q hAQ γ bw ≠ 0 := fun h => hw (RingHom.mem_ker.2 h)
  have hηb := (twistedEval_ne_zero_iff G A hA Q hAQ γ hbwp).1 hψb
  have hbq : bw ∉ q := fun h => hηb ((mem_iff_eval_eq_zero A Q hAQ hq hQq bw).1 h)
  have hbw0 : (bw : K') ≠ 0 := AdjoinInverseChart.coe_ne_zero_of_not_mem hbq
  rw [hQq]
  exact (AdjoinInverseChart.mem_localizationAt_iff hq).2 ⟨_, bw, hbq, by rw [← hcm, mul_div_cancel_right₀ _ hbw0]⟩

end

end TwistedMoveLift.TeichmullerTwist

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
