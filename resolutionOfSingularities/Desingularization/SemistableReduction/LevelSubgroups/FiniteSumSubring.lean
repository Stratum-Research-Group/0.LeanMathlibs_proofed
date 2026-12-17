import Desingularization.SemistableReduction.LevelSubgroups.FiniteSumRepresentations
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

def finiteSumSubring : Subring U.OO where
  carrier := {f | HasFiniteSumRep U f}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp [finiteSum]⟩
  one_mem' := ⟨1, fun _ => 1, fun _ => 1, by simp [finiteSum]⟩
  add_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    exact ⟨s + t, Fin.append c c', Fin.append m m', (finiteSum_append c m c' m').symm⟩
  neg_mem' := by
    rintro _ ⟨s, c, m, rfl⟩
    exact ⟨s, fun i => -c i, m, (finiteSum_neg c m).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    exact ⟨s * t, _, _, (finiteSum_mul c m c' m').symm⟩

variable {U} (ψ0 : U.O →+* P) (x : U.AA →+* P)

noncomputable def value (f : finiteSumSubring U) : P :=
  Classical.epsilon fun z : P => ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
    (f : U.OO) = finiteSum U c m ∧ z = finiteSumValue U ψ0 x c m

variable {ψ0 x}
variable (hb : ∀ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), ‖finiteSumValue U ψ0 x c m‖ ≤ ‖finiteSum U c m‖)

include hb in
lemma finiteSumValue_eq_of_finiteSum_eq {s t : ℕ} {c : Fin s → U.O} {m : Fin s → U.AA} {c' : Fin t → U.O} {m' : Fin t → U.AA}
    (h : finiteSum U c m = finiteSum U c' m') : finiteSumValue U ψ0 x c m = finiteSumValue U ψ0 x c' m' := by
  have := hb _ (Fin.append c fun i => -c' i) (Fin.append m m')
  rw [finiteSum_append, finiteSumValue_append, finiteSum_neg, finiteSumValue_neg, h, add_neg_cancel, norm_zero] at this
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact norm_le_zero_iff.1 this

include hb in
lemma value_eq_finiteSumValue {f : finiteSumSubring U} {s : ℕ} {c : Fin s → U.O} {m : Fin s → U.AA} (h : (f : U.OO) = finiteSum U c m) :
    value ψ0 x f = finiteSumValue U ψ0 x c m := by
  have hex : ∃ z : P, ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
      (f : U.OO) = finiteSum U c m ∧ z = finiteSumValue U ψ0 x c m := ⟨_, s, c, m, h, rfl⟩
  obtain ⟨s', c', m', h', hz⟩ := Classical.epsilon_spec hex
  rw [value, hz]
  exact finiteSumValue_eq_of_finiteSum_eq hb (h'.symm.trans h)

noncomputable def valueRingHom : finiteSumSubring U →+* P where
  toFun := value ψ0 x
  map_one' := by
    rw [value_eq_finiteSumValue hb (s := 1) (c := fun _ => 1) (m := fun _ => 1) (by simp [finiteSum])]
    simp [finiteSumValue]
  map_mul' f g := by
    obtain ⟨s, c, m, hf⟩ := f.2
    obtain ⟨t, c', m', hg⟩ := g.2
    rw [value_eq_finiteSumValue hb hf, value_eq_finiteSumValue hb hg, value_eq_finiteSumValue hb (show ((f * g : finiteSumSubring U) : U.OO) = _ from by
      rw [Subring.coe_mul, hf, hg]; exact (finiteSum_mul c m c' m').symm), finiteSumValue_mul]
  map_zero' := by
    rw [value_eq_finiteSumValue hb (s := 0) (c := Fin.elim0) (m := Fin.elim0) (by simp [finiteSum])]
    simp [finiteSumValue]
  map_add' f g := by
    obtain ⟨s, c, m, hf⟩ := f.2
    obtain ⟨t, c', m', hg⟩ := g.2
    rw [value_eq_finiteSumValue hb hf, value_eq_finiteSumValue hb hg, value_eq_finiteSumValue hb (show ((f + g : finiteSumSubring U) : U.OO) = _ from by
      rw [Subring.coe_add, hf, hg]; exact (finiteSum_append c m c' m').symm), finiteSumValue_append]

include hb in
lemma norm_valueRingHom_le (f : finiteSumSubring U) : ‖valueRingHom hb f‖ ≤ ‖f‖ := by
  obtain ⟨s, c, m, hf⟩ := f.2
  show ‖value ψ0 x f‖ ≤ ‖(f : U.OO)‖
  rw [value_eq_finiteSumValue hb hf, hf]
  exact hb s c m
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j}

theorem exists_contractive_ringHom_ambientRing [CompleteSpace P] {ψ0 : U.O →+* P} {x : U.AA →+* P}
    (hb : ∀ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), ‖finiteSumValue U ψ0 x c m‖ ≤ ‖finiteSum U c m‖) :
    ∃ EV : U.OO →+* P, (∀ f, ‖EV f‖ ≤ ‖f‖) ∧ (∀ c, EV (U.jO c) = ψ0 c) ∧
      ∀ y, EV (U.jA y) = x y := by
  have ue : IsUniformInducing (finiteSumSubring U).subtype := isUniformInducing_val _
  have dr : DenseRange (finiteSumSubring U).subtype := by
    refine Metric.denseRange_iff.2 fun f r hr => ?_
    obtain ⟨s, c, g, h⟩ := U.dense f r hr
    refine ⟨⟨_, s, c, fun i => ⟨η (g i), U.hL _⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; exact h
  have hf : UniformContinuous (valueRingHom hb) :=
    AddMonoidHomClass.uniformContinuous_of_bound (valueRingHom hb) 1 fun f => by
      rw [one_mul]; exact norm_valueRingHom_le hb f
  have hcont := (uniformContinuous_uniformly_extend ue dr hf).continuous
  set EV := IsDenseInducing.extendRingHom ue dr hf with hEV
  have hext : ∀ a : finiteSumSubring U, EV a = valueRingHom hb a := fun a =>
    (ue.isDenseInducing dr).extend_eq hf.continuous a
  have hEVc : Continuous EV := hcont
  refine ⟨EV, fun f => ?_, fun c => ?_, fun y => ?_⟩
  · refine DenseRange.induction_on dr f (isClosed_le (continuous_norm.comp hEVc) continuous_norm)
      fun a => ?_
    rw [show ((finiteSumSubring U).subtype a : U.OO) = (a : U.OO) from rfl, hext]
    exact norm_valueRingHom_le hb a
  · have hr : HasFiniteSumRep U (U.jO c) := ⟨1, fun _ => c, fun _ => 1, by simp [finiteSum]⟩
    have := hext ⟨_, hr⟩
    refine this.trans ?_
    show value ψ0 x ⟨_, hr⟩ = _
    rw [value_eq_finiteSumValue hb (s := 1) (c := fun _ => c) (m := fun _ => 1) (by simp [finiteSum])]
    simp [finiteSumValue]
  · have hr : HasFiniteSumRep U (U.jA y) := ⟨1, fun _ => 1, fun _ => y, by simp [finiteSum]⟩
    have := hext ⟨_, hr⟩
    refine this.trans ?_
    show value ψ0 x ⟨_, hr⟩ = _
    rw [value_eq_finiteSumValue hb (s := 1) (c := fun _ => 1) (m := fun _ => y) (by simp [finiteSum])]
    simp [finiteSumValue]
end

end Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
