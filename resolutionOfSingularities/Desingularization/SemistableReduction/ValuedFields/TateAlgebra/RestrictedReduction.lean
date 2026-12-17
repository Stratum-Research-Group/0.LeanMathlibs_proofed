import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RestrictedIntegral
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

lemma hasSubst_lift (T : LiftedReductionData p η n n' j m) : HasSubst T.lift :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (fun a => (T.lift_int a).2)

lemma reduction_add (T : LiftedReductionData p η n n' j m) (x y : T.KK) : T.restriction (x + y) = T.restriction x + T.restriction y := by
  simp only [LiftedReductionData.restriction, map_add, subst_add (hasSubst_lift T)]

lemma reduction_mul (T : LiftedReductionData p η n n' j m) (x y : T.KK) : T.restriction (x * y) = T.restriction x * T.restriction y := by
  simp only [LiftedReductionData.restriction, map_mul, subst_mul (hasSubst_lift T)]

lemma reduction_sub (T : LiftedReductionData p η n n' j m) (x y : T.KK) : T.restriction (x - y) = T.restriction x - T.restriction y := by
  simp only [LiftedReductionData.restriction, map_sub, subst_sub (hasSubst_lift T)]

lemma reduction_neg (T : LiftedReductionData p η n n' j m) (x : T.KK) : T.restriction (-x) = -T.restriction x := by
  have := reduction_sub T 0 x
  simp only [zero_sub] at this
  rw [this, LiftedReductionData.restriction, map_zero, ← coe_substAlgHom (hasSubst_lift T), map_zero, zero_sub]

lemma reduction_coeff_le (T : LiftedReductionData p η n n' j m) (x : T.KK) (I : Fin m →₀ ℕ) :
    ‖coeff I (T.restriction x)‖ ≤ ‖x‖ :=
  coeff_subst_le (fun a => (T.lift_int a).1) (fun a => (T.lift_int a).2) (T.taylorExpansion_le x) I

lemma reduction_const (T : LiftedReductionData p η n n' j m) (x : T.KK) : constantCoeff (T.restriction x) = x := by
  rw [LiftedReductionData.restriction, constantCoeff_subst_zero (fun a => (T.lift_int a).2), T.taylorExpansion_coeff]

lemma reduction_baseField [Fact p.Prime] [CharP P p] (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) (T : LiftedReductionData p η n n' j m) (x : T.KK)
    (hx : x.1 ∈ T.K') : T.restriction x = C x.1 := by
  obtain ⟨tay', hc, -, -, hfac⟩ := exists_taylor_factorization hTaylorExpansion T.toReductionSetting
  have h1 : T.taylorExpansion x = subst T.st (tay' ⟨x.1, hx⟩) := hfac ⟨x.1, hx⟩
  show subst T.lift (T.taylorExpansion x) = _
  rw [h1, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero _) (hasSubst_lift T)]
  have h0 : (fun s => subst T.lift (T.st s)) = 0 := funext T.lift_st
  rw [h0, subst_zero_eq_C_constantCoeff, hc]
  simp

lemma bound_le (T : ReductionSetting p η n n' j) : ∀ x ∈ T.ambientAlgebra, x ∈ T.KK := by
  intro x hx
  have hsub : (Subring.closure ((T.K' : Set P) ∪ Set.range η) : Set P) ⊆ T.KK := by
    intro y hy
    have : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring :=
      Subring.closure_le.mpr (Set.union_subset (fun z hz => T.le₂ hz)
        (by rintro _ ⟨h, rfl⟩; exact T.L_le h))
    exact this hy
  exact closure_minimal hsub T.closed hx

lemma isRestricted_of_bound [Fact p.Prime] [CharP P p] (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) (T : LiftedReductionData p η n n' j m)
    (x : T.KK) (hx : x.1 ∈ T.toReductionSetting.ambientAlgebra) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.restriction x) := by
  have hcl : ∀ y ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η),
      ∃ hy : y ∈ T.KK, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.restriction ⟨y, hy⟩) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem z hz =>
      rcases hz with hz | ⟨h, rfl⟩
      · exact ⟨T.le₂ hz, by rw [reduction_baseField hTaylorExpansion T _ hz]; exact isRestricted_C _⟩
      · refine ⟨T.L_le h, ?_⟩
        show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (subst T.lift (T.taylorExpansion ⟨η h, T.L_le h⟩))
        rw [T.lift_L]
        exact T.H.restr _
    | zero => exact ⟨T.KK.zero_mem, by rw [reduction_baseField hTaylorExpansion T _ T.K'.zero_mem]; exact isRestricted_C _⟩
    | one => exact ⟨T.KK.one_mem, by rw [reduction_baseField hTaylorExpansion T _ T.K'.one_mem]; exact isRestricted_C _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨T.KK.add_mem hy1 hz1, ?_⟩
      have := reduction_add T ⟨y, hy1⟩ ⟨z, hz1⟩
      rw [show (⟨y + z, T.KK.add_mem hy1 hz1⟩ : T.KK) = ⟨y, hy1⟩ + ⟨z, hz1⟩ from rfl, this]
      exact IsRestricted.add hy2 hz2
    | neg y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨T.KK.neg_mem hy1, ?_⟩
      rw [show (⟨-y, T.KK.neg_mem hy1⟩ : T.KK) = -⟨y, hy1⟩ from rfl, reduction_neg]
      exact IsRestricted.neg hy2
    | mul y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨T.KK.mul_mem hy1 hz1, ?_⟩
      rw [show (⟨y * z, T.KK.mul_mem hy1 hz1⟩ : T.KK) = ⟨y, hy1⟩ * ⟨z, hz1⟩ from rfl, reduction_mul]
      exact IsRestricted.mul hy2 hz2
  apply isRestricted_of_approximation
  intro ε hε
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨hyK, hyR⟩ := hcl y hyS
  refine ⟨T.restriction ⟨y, hyK⟩, hyR, fun I => ?_⟩
  rw [← map_sub, ← reduction_sub]
  refine lt_of_le_of_lt (reduction_coeff_le T _ I) ?_
  rw [dist_eq_norm] at hxy
  exact hxy

theorem reduction_map_ops [Fact p.Prime] [CharP P p] (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) (T : LiftedReductionData p η n n' j m) :
    (∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y) ∧
    (∀ x, IsBounded (T.restriction x) ∧ constantCoeff (T.restriction x) = x ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T.restriction x) = ‖x‖) ∧
    (∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) ∧ (∀ x ∈ T.toReductionSetting.ambientAlgebra, x ∈ T.KK) ∧
    ∀ x : T.KK, x.1 ∈ T.toReductionSetting.ambientAlgebra → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.restriction x) := by
  refine ⟨fun x y => ⟨reduction_add T x y, reduction_mul T x y⟩, fun x => ?_, fun x hx => reduction_baseField hTaylorExpansion T x hx,
    bound_le T.toReductionSetting, fun x hx => isRestricted_of_bound hTaylorExpansion T x hx⟩
  have hb : IsBounded (T.restriction x) := ⟨‖x‖, reduction_coeff_le T x⟩
  refine ⟨hb, reduction_const T x, le_antisymm (SeriesComposition.supNorm_le (norm_nonneg _) (reduction_coeff_le T x)) ?_⟩
  have := SeriesComposition.norm_coeff_le_supNorm hb 0
  rw [coeff_zero_eq_constantCoeff_apply, reduction_const] at this
  exact this

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints
