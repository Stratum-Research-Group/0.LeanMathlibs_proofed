import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FiberSubstitution
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull

section
variable {Q : Type u} [NormedField Q] {n j : ℕ}

lemma fiber_zero (hj : j ≤ n) (f : series n Q) : fiberAt hj (0 : Fin j → Q) f = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f := by
  classical
  ext I
  show evalAt 0 (coordinateValuation hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  unfold evalAt
  rw [tsum_eq_single 0]
  · rw [Finsupp.prod_zero_index, mul_one]
    show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
    rw [Finsupp.mapDomain_zero, zero_add]
  · intro I' hI'
    obtain ⟨m, hm⟩ : ∃ m, m ∈ I'.support := by
      by_contra h; push Not at h; exact hI' (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
    rw [Finsupp.prod, Finset.prod_eq_zero hm (by simp [zero_pow (Finsupp.mem_support_iff.1 hm)]),
      mul_zero]

lemma fiber_map {R S : Type u} [CommRing R] [CommRing S] (i : R →+* S) (f : MvPowerSeries (Fin n) R) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (MvPowerSeries.map i f) = MvPowerSeries.map i (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f) := by
  ext I; rw [coeff_map]; exact coeff_map i _ f

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}

noncomputable def restrictionMap (Y : ChartDatum p η t j hj κ) : Fin n → series (n - j) P := fun l => subst Y.T.lift (Y.c l)

lemma hasSubst_lift (Y : ChartDatum p η t j hj κ) : HasSubst Y.T.lift :=
  hasSubst_of_constantCoeff_zero fun a => (Y.T.lift_int a).2

lemma hasSubst_const (Y : ChartDatum p η t j hj κ) : HasSubst Y.c :=
  hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2

lemma specialization_const (Y : ChartDatum p η t j hj κ) (l : Fin n) : constantCoeff (restrictionMap Y l) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_lift Y) (fun a => (Y.T.lift_int a).2) (Y.c_int l).2

lemma isIntegral_specialization (Y : ChartDatum p η t j hj κ) (l : Fin n) : IntegralityCondition (restrictionMap Y l) := fun I =>
  Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra.norm_coeff_subst_le_of_integral (fun a I => (Y.T.lift_int a).1 I) (fun a => (Y.T.lift_int a).2)
    zero_le_one (fun I => (Y.c_int l).1 I) I

lemma hasSubst_specialization (Y : ChartDatum p η t j hj κ) : HasSubst (restrictionMap Y) :=
  hasSubst_of_constantCoeff_zero (specialization_const Y)

lemma exists_eq_sum (Y : ChartDatum p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) (h : Y.S.M) :
    Y.T.H.ex ⟨h, trivial⟩ = subst (restrictionMap Y) (Y.S.Φ h) := by
  obtain ⟨hx, he⟩ := htj h
  rw [← Y.T.lift_L h, ← he]
  have := Y.coefficient_taylor ⟨η h, hx⟩ (Y.T.L_le h)
  rw [show (⟨η (h : K), Y.T.L_le h⟩ : Y.T.KK) = ⟨((⟨η h, hx⟩ : Y.KKj) : P), Y.T.L_le h⟩ from rfl, this]
  exact subst_comp_subst_apply (hasSubst_const Y) (hasSubst_lift Y) _

lemma specialization_base (Y : ChartDatum p η t j hj κ) (l : Fin n) (hl : (l : ℕ) < j) : restrictionMap Y l = 0 := by
  have hX : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : series n P)) :=
    hasSubst_of_constantCoeff_zero fun m => by simp
  have hz := eq_zero_of_subst (w := Y.w) (fun i => (Y.st.quot.1 i).2) Y.st.quot.2.1.1
    (ρ := fun b : Fin j => restrictionMap Y (Fin.castLE hj b)) (fun b => specialization_const Y _) (fun i => by
      have h1 := Y.T.lift_st i
      rw [Y.w_eq i, subst_comp_subst_apply (hasSubst_const Y) (hasSubst_lift Y)] at h1
      change subst (restrictionMap Y) (subst (fun m : Fin j => (X (Fin.castLE hj m) : series n P)) (Y.w i)) = 0 at h1
      rw [subst_comp_subst_apply hX (hasSubst_specialization Y)] at h1
      simpa only [subst_X (hasSubst_specialization Y)] using h1)
  have := congrFun hz ⟨l, hl⟩
  simpa using this

lemma exists_fiber (Y : ChartDatum p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) (h : Y.S.M) :
    Y.T.H.ex ⟨h, trivial⟩ = subst (fun v : valuationVector n j => restrictionMap Y v.1) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ h)) :=
  (exists_eq_sum Y htj h).trans (subst_fiber _ (specialization_const Y) (specialization_base Y) _)

lemma fiber_isBounded (Y : ChartDatum p η t j hj κ) (h : Y.S.M) (I : valuationVector n j →₀ ℕ) :
    ‖coeff I (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ h))‖ ≤ ‖η h‖ :=
  Y.S.vc.contr h _

theorem isBounded_subst (Y : ChartDatum p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) (E : FieldExtensionData k P) {r : ℕ}
    (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    IsBounded (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h s)))) ∧
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h s, trivial⟩)) ≤
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h s)))) := by
  classical
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  set a : valuationVector n j → series (n - j) E.Q := fun v => MvPowerSeries.map (E.i : P →+* E.Q) (restrictionMap Y v.1) with ha
  have ha0 : ∀ v, constantCoeff (a v) = 0 := fun v => by
    simp [ha, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      specialization_const]
  have ha1 : ∀ v, IntegralityCondition (a v) := fun v I => by
    simp only [ha, coeff_map]; rw [hiso]; exact isIntegral_specialization Y _ I
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hρv : HasSubst (fun v : valuationVector n j => restrictionMap Y v.1) :=
    hasSubst_of_constantCoeff_zero fun v => specialization_const Y _
  have heq : (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h s, trivial⟩)) =
      subst a (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h s)))) := by
    rw [← coe_substAlgHom hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, coe_substAlgHom hs, exists_fiber Y htj, map_subst hρv]
  have hb : IsBounded (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (Y.S.Φ (h s)))) := by
    refine hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ ⟨‖η (h s)‖, fun I => ?_⟩
    rw [coeff_map, hiso]; exact fiber_isBounded Y _ I
  refine ⟨hb, ?_⟩
  rw [heq]
  exact (supNorm_subst_le ha1 ha0 hb).2

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedHull
