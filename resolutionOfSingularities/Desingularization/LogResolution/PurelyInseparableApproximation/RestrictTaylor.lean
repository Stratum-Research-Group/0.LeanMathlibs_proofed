import Desingularization.LogResolution.PurelyInseparableApproximation.RestrictedSeriesSubst
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u

namespace Desingularization.LogResolution.DeckTransformations.RestrictTaylor

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

lemma hasSubst_liftSeries (T : SettingWithHull p η n n' j m) : HasSubst T.lift :=
  hasSubst_of_constantCoeff_zero (fun a => (T.lift_int a).2)

lemma restrictTaylor_add (T : SettingWithHull p η n n' j m) (x y : T.KK) : T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y := by
  simp only [SettingWithHull.restrictTaylor, map_add, subst_add (hasSubst_liftSeries T)]

lemma restrictTaylor_mul (T : SettingWithHull p η n n' j m) (x y : T.KK) : T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y := by
  simp only [SettingWithHull.restrictTaylor, map_mul, subst_mul (hasSubst_liftSeries T)]

lemma restrictTaylor_sub (T : SettingWithHull p η n n' j m) (x y : T.KK) : T.restrictTaylor (x - y) = T.restrictTaylor x - T.restrictTaylor y := by
  simp only [SettingWithHull.restrictTaylor, map_sub, subst_sub (hasSubst_liftSeries T)]

lemma restrictTaylor_neg (T : SettingWithHull p η n n' j m) (x : T.KK) : T.restrictTaylor (-x) = -T.restrictTaylor x := by
  have h := restrictTaylor_sub T 0 x
  simp only [zero_sub] at h
  rw [h, SettingWithHull.restrictTaylor, map_zero, ← coe_substAlgHom (hasSubst_liftSeries T), map_zero, zero_sub]

lemma norm_coeff_restrictTaylor_le (T : SettingWithHull p η n n' j m) (x : T.KK) (I : Fin m →₀ ℕ) :
    ‖coeff I (T.restrictTaylor x)‖ ≤ ‖x‖ :=
  norm_coeff_subst_le (fun a => (T.lift_int a).1) (fun a => (T.lift_int a).2) (T.norm_coeff_taylor_le x) I

lemma constantCoeff_restrictTaylor (T : SettingWithHull p η n n' j m) (x : T.KK) : constantCoeff (T.restrictTaylor x) = x := by
  rw [SettingWithHull.restrictTaylor, constantCoeff_subst_of_constantCoeff_eq_zero (fun a => (T.lift_int a).2), T.constantCoeff_taylor]

lemma restrictTaylor_of_mem_coeffField [Fact p.Prime] [CharP P p] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (T : SettingWithHull p η n n' j m) (x : T.KK)
    (hx : x.1 ∈ T.K') : T.restrictTaylor x = C x.1 := by
  obtain ⟨tay', hc, -, -, hfac⟩ := exists_ringHom_taylor_eq_subst_baseSeries hExistsUniqueTaylorMap T.toUltrametricSetting
  have h1 : T.taylor x = subst T.st (tay' ⟨x.1, hx⟩) := hfac ⟨x.1, hx⟩
  show subst T.lift (T.taylor x) = _
  rw [h1, subst_comp_subst_apply (hasSubst_baseSeries _) (hasSubst_liftSeries T)]
  have h0 : (fun s => subst T.lift (T.st s)) = 0 := funext T.lift_st
  rw [h0, subst_zero_eq_C_constantCoeff, hc]
  simp

lemma mem_ambientField_of_mem_adjoinRangeClosure (T : UltrametricSetting p η n n' j) : ∀ x ∈ T.adjoinRangeClosure, x ∈ T.KK := by
  intro x hx
  have hsub : (Subring.closure ((T.K' : Set P) ∪ Set.range η) : Set P) ⊆ T.KK := by
    intro y hy
    have hle : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring :=
      Subring.closure_le.mpr (Set.union_subset (fun z hz => T.le₂ hz)
        (by rintro _ ⟨h, rfl⟩; exact T.L_le h))
    exact hle hy
  exact closure_minimal hsub T.closed hx

lemma isRestricted_restrictTaylor_of_mem_adjoinRangeClosure [Fact p.Prime] [CharP P p] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (T : SettingWithHull p η n n' j m)
    (x : T.KK) (hx : x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure) : Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor x) := by
  have hcl : ∀ y ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η),
      ∃ hy : y ∈ T.KK, Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor ⟨y, hy⟩) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem z hz =>
      rcases hz with hz | ⟨h, rfl⟩
      · exact ⟨T.le₂ hz, by rw [restrictTaylor_of_mem_coeffField hExistsUniqueTaylorMap T _ hz]; exact isRestricted_C _⟩
      · refine ⟨T.L_le h, ?_⟩
        show Desingularization.NonarchimedeanAnalysis.IsRestricted (subst T.lift (T.taylor ⟨η h, T.L_le h⟩))
        rw [T.lift_L]
        exact T.H.restr _
    | zero => exact ⟨T.KK.zero_mem, by rw [restrictTaylor_of_mem_coeffField hExistsUniqueTaylorMap T _ T.K'.zero_mem]; exact isRestricted_C _⟩
    | one => exact ⟨T.KK.one_mem, by rw [restrictTaylor_of_mem_coeffField hExistsUniqueTaylorMap T _ T.K'.one_mem]; exact isRestricted_C _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨T.KK.add_mem hy1 hz1, ?_⟩
      have hh := restrictTaylor_add T ⟨y, hy1⟩ ⟨z, hz1⟩
      rw [show (⟨y + z, T.KK.add_mem hy1 hz1⟩ : T.KK) = ⟨y, hy1⟩ + ⟨z, hz1⟩ from rfl, hh]
      exact IsRestricted.add hy2 hz2
    | neg y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨T.KK.neg_mem hy1, ?_⟩
      rw [show (⟨-y, T.KK.neg_mem hy1⟩ : T.KK) = -⟨y, hy1⟩ from rfl, restrictTaylor_neg]
      exact IsRestricted.neg hy2
    | mul y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨T.KK.mul_mem hy1 hz1, ?_⟩
      rw [show (⟨y * z, T.KK.mul_mem hy1 hz1⟩ : T.KK) = ⟨y, hy1⟩ * ⟨z, hz1⟩ from rfl, restrictTaylor_mul]
      exact IsRestricted.mul hy2 hz2
  apply isRestricted_of_uniform_approx
  intro ε hε
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨hyK, hyR⟩ := hcl y hyS
  refine ⟨T.restrictTaylor ⟨y, hyK⟩, hyR, fun I => ?_⟩
  rw [← map_sub, ← restrictTaylor_sub]
  refine lt_of_le_of_lt (norm_coeff_restrictTaylor_le T _ I) ?_
  rw [dist_eq_norm] at hxy
  exact hxy

theorem restrictTaylor_spec [Fact p.Prime] [CharP P p] (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (T : SettingWithHull p η n n' j m) :
    (∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y) ∧
    (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restrictTaylor x) ∧ constantCoeff (T.restrictTaylor x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor x) = ‖x‖) ∧
    (∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) ∧ (∀ x ∈ T.toUltrametricSetting.adjoinRangeClosure, x ∈ T.KK) ∧
    ∀ x : T.KK, x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor x) := by
  refine ⟨fun x y => ⟨restrictTaylor_add T x y, restrictTaylor_mul T x y⟩, fun x => ?_, fun x hx => restrictTaylor_of_mem_coeffField hExistsUniqueTaylorMap T x hx,
    mem_ambientField_of_mem_adjoinRangeClosure T.toUltrametricSetting, fun x hx => isRestricted_restrictTaylor_of_mem_adjoinRangeClosure hExistsUniqueTaylorMap T x hx⟩
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restrictTaylor x) := ⟨‖x‖, norm_coeff_restrictTaylor_le T x⟩
  refine ⟨hb, constantCoeff_restrictTaylor T x, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_restrictTaylor_le T x)) ?_⟩
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_restrictTaylor] at h
  exact h

end Desingularization.LogResolution.DeckTransformations.RestrictTaylor
