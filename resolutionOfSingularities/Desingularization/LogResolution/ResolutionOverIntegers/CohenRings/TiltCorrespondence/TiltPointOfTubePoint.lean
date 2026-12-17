import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionRingTiltHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.PerfectClosureSeminormExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ExistsTiltPointOfTubePoint
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm (isUnitIn_inv isUnitIn_of_toFun_ne_zero toFun_ne_zero_of_isUnitIn toFun_zero algebraMap_fractionRing_ne_zero)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.exists_bounded_generators_hasFractionRepresentation {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (w : LocalSeminorm kb Kb) (A : Subalgebra kb Kb) (hA : A.FG)
    (q : Ideal A) (hR : w.R = localizationAt A q) :
    ∃ (N : ℕ) (b : Fin N → Kb), (∀ i, b i ∈ w.R) ∧ (∀ i, w.v (b i) ≤ 1) ∧
      ∀ x ∈ w.R, HasFractionRepresentation w b x := by
  classical
  obtain ⟨T, hT⟩ := hA
  have hAR : ∀ x ∈ A, x ∈ w.R := fun x hx => by rw [hR]; exact Algebra.subset_adjoin (Or.inl hx)
  let e : Fin T.card → Kb := fun i => (T.equivFin.symm i : Kb)
  let b : Fin T.card → Kb := fun i => if w.v (e i) ≤ 1 then e i else (e i)⁻¹
  have heA : ∀ i, e i ∈ A := fun i => by rw [← hT]; exact Algebra.subset_adjoin (T.equivFin.symm i).2
  have hunit : ∀ i, ¬ w.v (e i) ≤ 1 → IsUnitIn w.R (e i) := fun i h =>
    isUnitIn_of_toFun_ne_zero w (hAR _ (heA i)) (by intro h0; rw [h0] at h; exact h zero_le_one)
  have hb : ∀ i, b i ∈ w.R := fun i => by
    by_cases h : w.v (e i) ≤ 1
    · simp only [b, if_pos h]; exact hAR _ (heA i)
    · simp only [b, if_neg h]; exact (hunit i h).2.2
  have hb1 : ∀ i, w.v (b i) ≤ 1 := fun i => by
    by_cases h : w.v (e i) ≤ 1
    · simp only [b, if_pos h]; exact h
    · simp only [b, if_neg h]
      have hu := hunit i h
      have hm := w.mul _ hu.1 _ hu.2.2
      rw [mul_inv_cancel₀ hu.2.1, w.one] at hm
      have h' := not_le.1 h
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith [w.nonneg (e i), w.nonneg (e i)⁻¹]
  refine ⟨T.card, b, hb, hb1, ?_⟩
  have hTS : (T : Set Kb) ⊆ fractionSubalgebra w b hb := by
    intro t ht
    set i := T.equivFin ⟨t, ht⟩
    have hei : e i = t := by simp [e, i]
    show HasFractionRepresentation w b t
    by_cases h : w.v (e i) ≤ 1
    · have h2 := hasFractionRepresentation_eval w b (MvPolynomial.X i : MvPolynomial (Fin T.card) kb)
      rw [eval_X] at h2
      simp only [b, if_pos h, hei] at h2
      exact h2
    · have hv : w.v (eval b (MvPolynomial.X i : MvPolynomial (Fin T.card) kb)) ≠ 0 := by
        rw [eval_X]; simp only [b, if_neg h]; exact toFun_ne_zero_of_isUnitIn w (isUnitIn_inv (hunit i h))
      refine ⟨1, MvPolynomial.X i, hv, ?_⟩
      rw [map_one, eval_X]; simp only [b, if_neg h, hei, one_div, inv_inv]
  have hAS : A ≤ fractionSubalgebra w b hb := by rw [← hT]; exact Algebra.adjoin_le hTS
  have hRS : w.R ≤ fractionSubalgebra w b hb := by
    rw [hR]
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨bb, hbq, rfl⟩)
    · exact hAS hx
    · obtain ⟨f, g, hg, hbb⟩ := hAS bb.2
      have hne : (bb : Kb) ≠ 0 := by
        intro h0
        apply hbq
        have : bb = 0 := Subtype.ext h0
        rw [this]; exact q.zero_mem
      have hinv : (bb : Kb)⁻¹ ∈ w.R := by rw [hR]; exact Algebra.subset_adjoin (Or.inr ⟨bb, hbq, rfl⟩)
      have hU : IsUnitIn w.R (bb : Kb) := ⟨hAR _ bb.2, hne, hinv⟩
      have hf : w.v (eval b f) ≠ 0 := by
        intro h0
        apply toFun_ne_zero_of_isUnitIn w hU
        rw [toFun_eq_div_of_eq_eval_div w hb (hAR _ bb.2) hg hbb, h0, zero_div]
      exact ⟨g, f, hf, by rw [hbb, inv_div]⟩
  exact fun x hx => hRS hx

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.evalSeminorm {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (w : LocalSeminorm kb Kb)
    {N : ℕ} (b : Fin N → Kb) (f : MvPolynomial (Fin N) kb) : ℝ≥0 :=
  ⟨w.v (eval b f), w.nonneg _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.isMulUltrametricSeminorm_evalSeminorm {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (w : LocalSeminorm kb Kb)
    {N : ℕ} (b : Fin N → Kb) (hb : ∀ i, b i ∈ w.R) : IsMulUltrametricSeminorm (evalSeminorm w b) := by
  refine ⟨NNReal.eq ?_, NNReal.eq ?_, fun x y => NNReal.eq ?_, fun x y => ?_⟩
  · show w.v (eval b 0) = 0; rw [map_zero, toFun_zero]
  · show w.v (eval b 1) = 1; rw [map_one, w.one]
  · show w.v (eval b (x * y)) = w.v (eval b x) * w.v (eval b y)
    rw [map_mul]; exact w.mul _ (eval_mem w b hb x) _ (eval_mem w b hb y)
  · have h := w.add _ (eval_mem w b hb x) _ (eval_mem w b hb y)
    rw [← map_add] at h
    rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (NNReal.coe_le_coe.1 h)
    · exact le_max_of_le_right (NNReal.coe_le_coe.1 h)

end ExistsTiltPointOfTubePoint

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfTubePoint_of_seminorm_extension (V : PerfectCompleteValuation p O) (kb : Type u) [Field kb] [CharP kb p]
    (hExt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb → ∀ (N : ℕ) (w : MvPolynomial (Fin N) kb → ℝ≥0), IsMulUltrametricSeminorm w → (∀ g, w g ≤ 1) →
      ∃ f : MvPolynomial (Fin N) kb →+* O, ∀ g, w g = V.v (f g)) :
    ExistsTiltPointOfTubePoint V kb := by
  intro _hAC hF1 Kb _ _ _ jj Fb w hw _hwkb
  have : IsDomain O := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfTubePoint.isDomain V
  obtain ⟨hwX, -, -⟩ := hw
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := Fb.var
  rw [hX, Set.mem_iUnion₂] at hwX
  obtain ⟨A, hAs, q, -, hR⟩ := hwX
  obtain ⟨N, b, hb, hb1, hrep⟩ := exists_bounded_generators_hasFractionRepresentation w A (hch A hAs).1 q hR
  obtain ⟨τ, hτ0⟩ := hExt hF1 N (evalSeminorm w b) (isMulUltrametricSeminorm_evalSeminorm w b hb)
    (fun f => NNReal.coe_le_coe.1 (show w.v (eval b f) ≤ 1 from eval_le_one w b hb hb1 f))
  have hτ : ∀ f, (V.v (tiltRingHom τ f) : ℝ) = w.v (eval b f) := fun f => by
    have h := congrArg NNReal.toReal (hτ0 f)
    exact h.symm
  refine ⟨⟨w.R, toFractionRingHom V w b τ hτ hrep hb, toFractionRingHom_eq_zero_iff V w b τ hτ hrep hb⟩, rfl, fun f => ?_⟩
  by_cases h : f ∈ w.R
  · simp only [TiltPoint.seminorm]
    rw [dif_pos h]
    exact (fractionNorm_toFractionRingHom V w b τ hτ hrep hb ⟨f, h⟩).symm
  · simp only [TiltPoint.seminorm]
    rw [dif_neg h]
    exact w.junk f h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfTubePoint (V : PerfectCompleteValuation p O) (kb : Type u) [Field kb] [CharP kb p] : ExistsTiltPointOfTubePoint V kb :=
  existsTiltPointOfTubePoint_of_seminorm_extension V kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PerfectClosureSeminorm.exists_ringHom_eq_of_boundedSeminormsArePullbacks V)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
