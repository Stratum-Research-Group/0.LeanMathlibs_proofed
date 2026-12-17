import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionEvaluationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuotientOfEvaluationsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.EvaluationSeminorm
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.exists_bounded_generators_isQuotientOfEvals {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [CharP Kb p]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) (A : Subalgebra kb Kb) (hA : A.FG)
    (q : Ideal A) (hR : w.R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) :
    ∃ (N : ℕ) (b : Fin N → Kb), (∀ i, b i ∈ w.R) ∧ (∀ i, w.v (b i) ≤ 1) ∧
      ∀ x ∈ w.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b x := by
  classical
  obtain ⟨T, hT⟩ := hA
  have hAR : ∀ x ∈ A, x ∈ w.R := fun x hx => by rw [hR]; exact Algebra.subset_adjoin (Or.inl hx)
  let e : Fin T.card → Kb := fun i => (T.equivFin.symm i : Kb)
  let b : Fin T.card → Kb := fun i => if w.v (e i) ≤ 1 then e i else (e i)⁻¹
  have heA : ∀ i, e i ∈ A := fun i => by rw [← hT]; exact Algebra.subset_adjoin (T.equivFin.symm i).2
  have hunit : ∀ i, ¬ w.v (e i) ≤ 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w.R (e i) := fun i h =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isUnitIn_of_toFun_ne_zero w (hAR _ (heA i)) (by intro h0; rw [h0] at h; exact h zero_le_one)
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
  have hTS : (T : Set Kb) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.quotientOfEvalsSubalgebra (p := p) w b hb hkb := by
    intro t ht
    set i := T.equivFin ⟨t, ht⟩
    have hei : e i = t := by simp [e, i]
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.IsQuotientOfEvals (p := p) w b t
    by_cases h : w.v (e i) ≤ 1
    · have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isQuotientOfEvals_evalZMod (p := p) w b (MvPolynomial.X i)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_X] at h2
      simp only [b, if_pos h, hei] at h2
      exact h2
    · have hv : w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b (MvPolynomial.X i)) ≠ 0 := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_X]; simp only [b, if_neg h]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.toFun_ne_zero_of_isUnitIn w (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isUnitIn_inv (hunit i h))
      refine ⟨1, MvPolynomial.X i, hv, ?_⟩
      rw [map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_X]; simp only [b, if_neg h, hei, one_div, inv_inv]
  have hAS : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.quotientOfEvalsSubalgebra (p := p) w b hb hkb := by rw [← hT]; exact Algebra.adjoin_le hTS
  have hRS : w.R ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.quotientOfEvalsSubalgebra (p := p) w b hb hkb := by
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
      have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w.R (bb : Kb) := ⟨hAR _ bb.2, hne, hinv⟩
      have hf : w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f) ≠ 0 := by
        intro h0
        apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.toFun_ne_zero_of_isUnitIn w hU
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.toFun_eq_div_of_eq_div w hb (hAR _ bb.2) hg hbb, h0, zero_div]
      exact ⟨g, f, hf, by rw [hbb, inv_div]⟩
  exact fun x hx => hRS hx

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalSeminorm {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [CharP Kb p] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb)
    {N : ℕ} (b : Fin N → Kb) (f : MvPolynomial (Fin N) (ZMod p)) : ℝ≥0 :=
  ⟨w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f), w.nonneg _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isMulUltrametricSeminorm_evalSeminorm {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] [CharP Kb p] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb)
    {N : ℕ} (b : Fin N → Kb) (hb : ∀ i, b i ∈ w.R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalSeminorm (p := p) w b) := by
  refine ⟨NNReal.eq ?_, NNReal.eq ?_, fun x y => NNReal.eq ?_, fun x y => ?_⟩
  · show w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b 0) = 0; rw [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.toFun_zero]
  · show w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b 1) = 1; rw [map_one, w.one]
  · show w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b (x * y)) = w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b x) * w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b y)
    rw [map_mul]; exact w.mul _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_mem w b hb x) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_mem w b hb y)
  · have h := w.add _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_mem w b hb x) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_mem w b hb y)
    rw [← map_add] at h
    rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (NNReal.coe_le_coe.1 h)
    · exact le_max_of_le_right (NNReal.coe_le_coe.1 h)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOverSeminorm_of_natCast_surjective (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (kb : Type u) [CommRing kb] [Algebra kb O] [CharP kb p]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm V kb := by
  intro _hAC hF1 Kb _ _ _ jj Fb w hw _hwkb
  have : CharP Kb p := charP_of_injective_algebraMap' kb p
  have : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isDomain V
  obtain ⟨hwX, -, -⟩ := hw
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := Fb.var
  rw [hX, Set.mem_iUnion₂] at hwX
  obtain ⟨A, hAs, q, -, hR⟩ := hwX
  obtain ⟨N, b, hb, hb1, hrep⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.exists_bounded_generators_isQuotientOfEvals (p := p) hkb w A (hch A hAs).1 q hR
  obtain ⟨τ, hτ0⟩ := hF1 N (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalSeminorm w b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.isMulUltrametricSeminorm_evalSeminorm w b hb)
    (fun f => NNReal.coe_le_coe.1 (show w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f) ≤ 1 from _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod_le_one w b hb hb1 f))
  have hτ : ∀ f, (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZModInRing τ f) : ℝ) = w.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalZMod (p := p) b f) := fun f => by
    have h := congrArg NNReal.toReal (hτ0 f)
    exact h.symm
  refine ⟨⟨w.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom V w b τ hτ hrep hb, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom_eq_zero_iff V w b τ hτ hrep hb⟩, ?_, rfl, fun f => ?_⟩
  · intro a h
    obtain ⟨n, rfl⟩ := hkb a
    have hn : (⟨algebraMap kb Kb (n : kb), h⟩ : w.R) = (n : w.R) := Subtype.ext (by simp)
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.evalFractionHom V w b τ hτ hrep hb _ = _
    rw [hn, map_natCast, map_natCast, map_natCast]
  · by_cases h : f ∈ w.R
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm]
      rw [dif_pos h]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.fractionFieldNorm_evalFractionHom V w b τ hτ hrep hb ⟨f, h⟩).symm
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm]
      rw [dif_neg h]
      exact w.junk f h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.natCast_surjective_ulift_zmod (p : ℕ) [Fact p.Prime] :
    ∀ a : ULift.{u} (ZMod p), ∃ n : ℕ, (n : ULift.{u} (ZMod p)) = a := by
  intro a
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨a.down.val, ?_⟩
  apply ULift.down_injective
  rw [ULift.down_natCast, ZMod.natCast_zmod_val]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.EvaluationSeminorm
