import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.SharpEstimate
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltSubring.CompletedAlgebraicClosureTilt
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization

structure GroundField {Ω Ωf : Type u} [Field Ω] [Field Ωf] (w : Valuation Ω ℝ≥0) (sh : Ωf →*₀ Ω)
    (k : Type u) [Field k] [Algebra k Ω] (kf : Type u) [Field kf] [Algebra kf Ωf] : Prop where
  clos : ∀ (c : kf) (ε : ℝ≥0), 0 < ε → ∃ c' : k, w (sh (algebraMap kf Ωf c) - algebraMap k Ω c') < ε
  onto : ∀ c' : k, ∃ c : kf, sh (algebraMap kf Ωf c) = algebraMap k Ω c'

variable {p : ℕ} {Ω Ωf : Type u} [Field Ω] [Field Ωf] {w : Valuation Ω ℝ≥0} {wf : Valuation Ωf ℝ≥0}
  {sh : Ωf →*₀ Ω} {q : ℝ≥0} {k : Type u} [Field k] [Algebra k Ω] {kf : Type u} [Field kf] [Algebra kf Ωf]

theorem GroundField.of_map (Gr : GroundField w sh k kf) (T : SharpEstimate p w wf sh) (hq0 : 0 < q) (hq1 : q < 1) (c : valuationRing kf wf) :
    ∃ c' : valuationRing k w, groundFieldInvariant w wf sh q (algebraMap (valuationRing k w) Ω c') (algebraMap (valuationRing kf wf) Ωf c) := by
  obtain ⟨c', hc'⟩ := Gr.clos c q hq0
  have hc1 : wf (algebraMap kf Ωf c) ≤ 1 := c.2
  have h1 : w (algebraMap k Ω c') ≤ 1 := by
    rw [show algebraMap k Ω c' = sh (algebraMap kf Ωf c) - (sh (algebraMap kf Ωf c) - algebraMap k Ω c') by ring]
    exact (w.map_sub _ _).trans (max_le (by rw [T.isom]; exact hc1) (hc'.le.trans hq1.le))
  exact ⟨⟨c', h1⟩, h1, hc1, hc'.le⟩

theorem valuationIndependent_of_map (Gr : GroundField w sh k kf) (T : SharpEstimate p w wf sh) {r : ℕ} {x : Fin r → Ω} {xf : Fin r → Ωf}
    (hx : ∀ i, w (x i) = wf (xf i)) (h : IsValueIndependent kf wf xf) : IsValueIndependent k w x := by
  refine ⟨fun i hi => h.1 i ?_, fun a γ hγ hprod => ?_⟩
  · have := hx i
    rw [hi, map_zero] at this
    exact (map_eq_zero wf).1 this.symm
  · obtain ⟨γf, hγf⟩ := Gr.onto γ
    refine h.2 a γf (fun h0 => hγ ?_) ?_
    · rw [h0, map_zero, map_zero] at hγf
      exact (map_eq_zero (algebraMap k Ω)).1 hγf.symm
    · show ∏ i, wf (xf i) ^ a i = wf (algebraMap kf Ωf γf)
      rw [← T.isom, hγf]
      simp only [← hx]
      exact hprod

theorem residueIndependent_of_map (Gr : GroundField w sh k kf) (T : SharpEstimate p w wf sh) (hq : w (p : Ω) ≤ q) (hq1 : q < 1) {s : ℕ}
    {W : Fin s → Ω} {Wf : Fin s → Ωf} (hW : ∀ l, groundFieldInvariant w wf sh q (W l) (Wf l)) (h : IsResidueAlgIndependent kf wf Wf) :
    IsResidueAlgIndependent k w W := by
  classical
  intro P h1 h2
  choose σ hσ using Gr.onto
  have hσw : ∀ c, wf (algebraMap kf Ωf (σ c)) = w (algebraMap k Ω c) := fun c => by rw [← T.isom, hσ]
  set Pf : MvPolynomial (Fin s) kf := ∑ d ∈ P.support, MvPolynomial.monomial d (σ (P.coeff d)) with hPf
  have hc : ∀ d, Pf.coeff d = if d ∈ P.support then σ (P.coeff d) else 0 := fun d => by
    rw [hPf, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hf := h Pf
    (fun d => by
      rw [hc]
      split_ifs
      · exact (hσw _).trans_le (h1 d)
      · simp)
    (by
      obtain ⟨d, hd⟩ := h2
      refine ⟨d, ?_⟩
      have hd0 : d ∈ P.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        rw [h0, map_zero] at hd
        exact zero_ne_one hd
      rw [hc, if_pos hd0]
      exact (hσw _).trans hd)
  have hN : groundFieldInvariant w wf sh q (MvPolynomial.aeval W P) (MvPolynomial.aeval Wf Pf) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [hPf, map_sum, map_sum]
    refine groundFieldInvariant.sum T hq _ fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    refine groundFieldInvariant.mul T ⟨h1 d, (hσw _).trans_le (h1 d), by rw [hσ, sub_self, map_zero]; exact zero_le⟩ ?_
    exact groundFieldInvariant.prod T _ fun i _ => (hW i).pow T _
  exact (hN.eq_one_iff T hq1).2 hf

section
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure
variable (p) (w)
variable [Fact p.Prime] [MixedCharValuedField p w]

theorem exists_isAlgClosedNontrivialCountableValued_extension : SharpEstimate p w (tiltFieldValuation p w) (untiltField p w) :=
  ⟨norm_fracSharp, fun x y hx hy => (isTilt p w).add_le x y hx hy⟩

theorem isAlgClosedNontrivialCountableValued (k : Type u) [Field k] [Algebra k Ω] [IsAlgClosed k] : GroundField w (untiltField p w) k (completedAlgebraicClosureTilt p w k) where
  clos c ε hε := by
    have h := (mem_tilt.1 c.2) 0
    rw [TiltOfAlgebraicClosure.pthRoot_zero] at h
    obtain ⟨c', hc', hlt⟩ := h ε hε
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hc'
    exact ⟨a, hlt⟩
  onto c' := by
    obtain ⟨z, hz, h⟩ := exists_sharp_eq_of_mem_tilt (p := p) (w := w) c'
    exact ⟨⟨z, hz⟩, h⟩

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
