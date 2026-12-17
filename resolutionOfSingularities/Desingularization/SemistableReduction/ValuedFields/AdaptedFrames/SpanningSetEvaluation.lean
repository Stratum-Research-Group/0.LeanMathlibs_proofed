import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RepresentativeValuation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def SpanningSet : Subring U.OO where
  carrier := {f | Representative U f}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp [valuation]⟩
  one_mem' := ⟨1, fun _ => 1, fun _ => 1, by simp [valuation]⟩
  add_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    exact ⟨s + t, Fin.append c c', Fin.append m m', (valuation_append c m c' m').symm⟩
  neg_mem' := by
    rintro _ ⟨s, c, m, rfl⟩
    exact ⟨s, fun i => -c i, m, (valuation_neg c m).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    exact ⟨s * t, _, _, (valuation_mul c m c' m').symm⟩

variable {U} (ψ0 : U.O →+* P) (x : U.AA →+* P)

noncomputable def evalSeries (f : SpanningSet U) : P :=
  Classical.epsilon fun z : P => ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
    (f : U.OO) = valuation U c m ∧ z = evalVector U ψ0 x c m

variable {ψ0 x}
variable (hb : ∀ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), ‖evalVector U ψ0 x c m‖ ≤ ‖valuation U c m‖)

include hb in
lemma eval_eq {s t : ℕ} {c : Fin s → U.O} {m : Fin s → U.AA} {c' : Fin t → U.O} {m' : Fin t → U.AA}
    (h : valuation U c m = valuation U c' m') : evalVector U ψ0 x c m = evalVector U ψ0 x c' m' := by
  have := hb _ (Fin.append c fun i => -c' i) (Fin.append m m')
  rw [valuation_append, eval_append, valuation_neg, eval_neg, h, add_neg_cancel, norm_zero] at this
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact norm_le_zero_iff.1 this

include hb in
lemma evalSeries_eq {f : SpanningSet U} {s : ℕ} {c : Fin s → U.O} {m : Fin s → U.AA} (h : (f : U.OO) = valuation U c m) :
    evalSeries ψ0 x f = evalVector U ψ0 x c m := by
  have hex : ∃ z : P, ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
      (f : U.OO) = valuation U c m ∧ z = evalVector U ψ0 x c m := ⟨_, s, c, m, h, rfl⟩
  obtain ⟨s', c', m', h', hz⟩ := Classical.epsilon_spec hex
  rw [evalSeries, hz]
  exact eval_eq hb (h'.symm.trans h)

noncomputable def evalRingHom : SpanningSet U →+* P where
  toFun := evalSeries ψ0 x
  map_one' := by
    rw [evalSeries_eq hb (s := 1) (c := fun _ => 1) (m := fun _ => 1) (by simp [valuation])]
    simp [evalVector]
  map_mul' f g := by
    obtain ⟨s, c, m, hf⟩ := f.2
    obtain ⟨t, c', m', hg⟩ := g.2
    rw [evalSeries_eq hb hf, evalSeries_eq hb hg, evalSeries_eq hb (show ((f * g : SpanningSet U) : U.OO) = _ from by
      rw [Subring.coe_mul, hf, hg]; exact (valuation_mul c m c' m').symm), eval_mul]
  map_zero' := by
    rw [evalSeries_eq hb (s := 0) (c := Fin.elim0) (m := Fin.elim0) (by simp [valuation])]
    simp [evalVector]
  map_add' f g := by
    obtain ⟨s, c, m, hf⟩ := f.2
    obtain ⟨t, c', m', hg⟩ := g.2
    rw [evalSeries_eq hb hf, evalSeries_eq hb hg, evalSeries_eq hb (show ((f + g : SpanningSet U) : U.OO) = _ from by
      rw [Subring.coe_add, hf, hg]; exact (valuation_append c m c' m').symm), eval_append]

include hb in
lemma evalHom_le (f : SpanningSet U) : ‖evalRingHom hb f‖ ≤ ‖f‖ := by
  obtain ⟨s, c, m, hf⟩ := f.2
  show ‖evalSeries ψ0 x f‖ ≤ ‖(f : U.OO)‖
  rw [evalSeries_eq hb hf, hf]
  exact hb s c m
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j}

theorem exists_eval [CompleteSpace P] {ψ0 : U.O →+* P} {x : U.AA →+* P}
    (hb : ∀ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), ‖evalVector U ψ0 x c m‖ ≤ ‖valuation U c m‖) :
    ∃ EV : U.OO →+* P, (∀ f, ‖EV f‖ ≤ ‖f‖) ∧ (∀ c, EV (U.jO c) = ψ0 c) ∧
      ∀ y, EV (U.jA y) = x y := by
  have ue : IsUniformInducing (SpanningSet U).subtype := isUniformInducing_val _
  have dr : DenseRange (SpanningSet U).subtype := by
    refine Metric.denseRange_iff.2 fun f r hr => ?_
    obtain ⟨s, c, g, h⟩ := U.dense f r hr
    refine ⟨⟨_, s, c, fun i => ⟨η (g i), U.hL _⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; exact h
  have hf : UniformContinuous (evalRingHom hb) :=
    AddMonoidHomClass.uniformContinuous_of_bound (evalRingHom hb) 1 fun f => by
      rw [one_mul]; exact evalHom_le hb f
  have hcont := (uniformContinuous_uniformly_extend ue dr hf).continuous
  set EV := IsDenseInducing.extendRingHom ue dr hf with hEV
  have hext : ∀ a : SpanningSet U, EV a = evalRingHom hb a := fun a =>
    (ue.isDenseInducing dr).extend_eq hf.continuous a
  have hEVc : Continuous EV := hcont
  refine ⟨EV, fun f => ?_, fun c => ?_, fun y => ?_⟩
  · refine DenseRange.induction_on dr f (isClosed_le (continuous_norm.comp hEVc) continuous_norm)
      fun a => ?_
    rw [show ((SpanningSet U).subtype a : U.OO) = (a : U.OO) from rfl, hext]
    exact evalHom_le hb a
  · have hr : Representative U (U.jO c) := ⟨1, fun _ => c, fun _ => 1, by simp [valuation]⟩
    have := hext ⟨_, hr⟩
    refine this.trans ?_
    show evalSeries ψ0 x ⟨_, hr⟩ = _
    rw [evalSeries_eq hb (s := 1) (c := fun _ => c) (m := fun _ => 1) (by simp [valuation])]
    simp [evalVector]
  · have hr : Representative U (U.jA y) := ⟨1, fun _ => 1, fun _ => y, by simp [valuation]⟩
    have := hext ⟨_, hr⟩
    refine this.trans ?_
    show evalSeries ψ0 x ⟨_, hr⟩ = _
    rw [evalSeries_eq hb (s := 1) (c := fun _ => 1) (m := fun _ => y) (by simp [valuation])]
    simp [evalVector]
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation
