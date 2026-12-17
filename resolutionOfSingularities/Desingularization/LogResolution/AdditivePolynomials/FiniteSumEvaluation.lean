import Desingularization.LogResolution.AdditivePolynomials.FiniteSum
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def finSumSubring : Subring U.OO where
  carrier := {f | IsFiniteSum U f}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp [finSum]⟩
  one_mem' := ⟨1, fun _ => 1, fun _ => 1, by simp [finSum]⟩
  add_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    exact ⟨s + t, Fin.append c c', Fin.append m m', (finSum_append c m c' m').symm⟩
  neg_mem' := by
    rintro _ ⟨s, c, m, rfl⟩
    exact ⟨s, fun i => -c i, m, (finSum_neg c m).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    exact ⟨s * t, _, _, (finSum_mul c m c' m').symm⟩

variable {U} (ψ0 : U.O →+* P) (x : U.AA →+* P)

noncomputable def finSumEval (f : finSumSubring U) : P :=
  Classical.epsilon fun z : P => ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
    (f : U.OO) = finSum U c m ∧ z = finSumValue U ψ0 x c m

variable {ψ0 x}
variable (hb : ∀ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), ‖finSumValue U ψ0 x c m‖ ≤ ‖finSum U c m‖)

include hb in
lemma finSumValue_congr {s t : ℕ} {c : Fin s → U.O} {m : Fin s → U.AA} {c' : Fin t → U.O} {m' : Fin t → U.AA}
    (h : finSum U c m = finSum U c' m') : finSumValue U ψ0 x c m = finSumValue U ψ0 x c' m' := by
  have := hb _ (Fin.append c fun i => -c' i) (Fin.append m m')
  rw [finSum_append, finSumValue_append, finSum_neg, finSumValue_neg, h, add_neg_cancel, norm_zero] at this
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact norm_le_zero_iff.1 this

include hb in
lemma finSumEval_eq {f : finSumSubring U} {s : ℕ} {c : Fin s → U.O} {m : Fin s → U.AA} (h : (f : U.OO) = finSum U c m) :
    finSumEval ψ0 x f = finSumValue U ψ0 x c m := by
  have hex : ∃ z : P, ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
      (f : U.OO) = finSum U c m ∧ z = finSumValue U ψ0 x c m := ⟨_, s, c, m, h, rfl⟩
  obtain ⟨s', c', m', h', hz⟩ := Classical.epsilon_spec hex
  rw [finSumEval, hz]
  exact finSumValue_congr hb (h'.symm.trans h)

noncomputable def finSumEvalHom : finSumSubring U →+* P where
  toFun := finSumEval ψ0 x
  map_one' := by
    rw [finSumEval_eq hb (s := 1) (c := fun _ => 1) (m := fun _ => 1) (by simp [finSum])]
    simp [finSumValue]
  map_mul' f g := by
    obtain ⟨s, c, m, hf⟩ := f.2
    obtain ⟨t, c', m', hg⟩ := g.2
    rw [finSumEval_eq hb hf, finSumEval_eq hb hg, finSumEval_eq hb (show ((f * g : finSumSubring U) : U.OO) = _ from by
      rw [Subring.coe_mul, hf, hg]; exact (finSum_mul c m c' m').symm), finSumValue_mul]
  map_zero' := by
    rw [finSumEval_eq hb (s := 0) (c := Fin.elim0) (m := Fin.elim0) (by simp [finSum])]
    simp [finSumValue]
  map_add' f g := by
    obtain ⟨s, c, m, hf⟩ := f.2
    obtain ⟨t, c', m', hg⟩ := g.2
    rw [finSumEval_eq hb hf, finSumEval_eq hb hg, finSumEval_eq hb (show ((f + g : finSumSubring U) : U.OO) = _ from by
      rw [Subring.coe_add, hf, hg]; exact (finSum_append c m c' m').symm), finSumValue_append]

include hb in
lemma norm_finSumEvalHom_le (f : finSumSubring U) : ‖finSumEvalHom hb f‖ ≤ ‖f‖ := by
  obtain ⟨s, c, m, hf⟩ := f.2
  show ‖finSumEval ψ0 x f‖ ≤ ‖(f : U.OO)‖
  rw [finSumEval_eq hb hf, hf]
  exact hb s c m
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j}

theorem exists_ringHom_completedRing_of_norm_le [CompleteSpace P] {ψ0 : U.O →+* P} {x : U.AA →+* P}
    (hb : ∀ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), ‖finSumValue U ψ0 x c m‖ ≤ ‖finSum U c m‖) :
    ∃ EV : U.OO →+* P, (∀ f, ‖EV f‖ ≤ ‖f‖) ∧ (∀ c, EV (U.jO c) = ψ0 c) ∧
      ∀ y, EV (U.jA y) = x y := by
  have ue : IsUniformInducing (finSumSubring U).subtype := isUniformInducing_val _
  have dr : DenseRange (finSumSubring U).subtype := by
    refine Metric.denseRange_iff.2 fun f r hr => ?_
    obtain ⟨s, c, g, h⟩ := U.dense f r hr
    refine ⟨⟨_, s, c, fun i => ⟨η (g i), U.hL _⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; exact h
  have hf : UniformContinuous (finSumEvalHom hb) :=
    AddMonoidHomClass.uniformContinuous_of_bound (finSumEvalHom hb) 1 fun f => by
      rw [one_mul]; exact norm_finSumEvalHom_le hb f
  have hcont := (uniformContinuous_uniformly_extend ue dr hf).continuous
  set EV := IsDenseInducing.extendRingHom ue dr hf with hEV
  have hext : ∀ a : finSumSubring U, EV a = finSumEvalHom hb a := fun a =>
    (ue.isDenseInducing dr).extend_eq hf.continuous a
  have hEVc : Continuous EV := hcont
  refine ⟨EV, fun f => ?_, fun c => ?_, fun y => ?_⟩
  · refine DenseRange.induction_on dr f (isClosed_le (continuous_norm.comp hEVc) continuous_norm)
      fun a => ?_
    rw [show ((finSumSubring U).subtype a : U.OO) = (a : U.OO) from rfl, hext]
    exact norm_finSumEvalHom_le hb a
  · have hr : IsFiniteSum U (U.jO c) := ⟨1, fun _ => c, fun _ => 1, by simp [finSum]⟩
    have := hext ⟨_, hr⟩
    refine this.trans ?_
    show finSumEval ψ0 x ⟨_, hr⟩ = _
    rw [finSumEval_eq hb (s := 1) (c := fun _ => c) (m := fun _ => 1) (by simp [finSum])]
    simp [finSumValue]
  · have hr : IsFiniteSum U (U.jA y) := ⟨1, fun _ => 1, fun _ => y, by simp [finSum]⟩
    have := hext ⟨_, hr⟩
    refine this.trans ?_
    show finSumEval ψ0 x ⟨_, hr⟩ = _
    rw [finSumEval_eq hb (s := 1) (c := fun _ => 1) (m := fun _ => y) (by simp [finSum])]
    simp [finSumValue]
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
