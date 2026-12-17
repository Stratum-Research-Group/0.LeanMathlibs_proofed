import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TowerDatum
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]

lemma tower_succ_eq_map {w v : Fin j → series j P} (hw : IsAdmissible 0 w) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) :
    (fun m => (subst w (subst (artinSchreier p a π) (v m) : series j P) : series j P)) =
      fun m => comparison w (comparison (artinSchreier p a π) (v m)) := by
  funext m
  rw [subst_eq_compose (isAdmissible_aeval p hp.out.one_lt.le a hπ), subst_eq_compose hw]

lemma isAdmissible_of_tower {r : ℕ} {w : Fin j → series j P} (h : IsTower p r w) : IsAdmissible 0 w := by
  induction h with
  | base v hv => exact isAdmissible_automorphism hv
  | step r w a π v hw hπ0 hπ1 hv ih =>
    rw [tower_succ_eq_map ih a hπ1.le]
    exact isAdmissible_comp ih (isAdmissible_comp (isAdmissible_aeval p hp.out.one_lt.le a hπ1.le) (isAdmissible_automorphism hv))

omit hp in
lemma automorphism_comp {v v' : Fin j → series j P} (hv : autIdentityComponent v) (hv' : autIdentityComponent v') :
    autIdentityComponent fun m => (subst v (v' m) : series j P) := by
  have hV := isAdmissible_automorphism hv
  have hV' := isAdmissible_automorphism hv'
  have e : (fun m => (subst v (v' m) : series j P)) = fun m => comparison v (v' m) := by
    funext m; rw [subst_eq_compose hV]
  rw [e]
  have hc := isAdmissible_comp hV hV'
  refine ⟨⟨fun m => ⟨(hc m).1, by rw [isAdmissible_const_zero hc m, norm_zero]; exact zero_lt_one⟩, ?_⟩,
    isAdmissible_const_zero hc⟩
  rw [jacobian_comp hV hV' le_rfl zero_lt_one, map_mul,
    const_comp hV (isBounded_of_isLocallyConstant (constScale_jacobian_aut hv'.1)), norm_mul, hv'.1.2, hv.1.2, one_mul]

theorem tower_comp {r r' : ℕ} {w w' : Fin j → series j P} (hw : IsTower p r w)
    (hw' : IsTower p r' w') : IsTower p (r + r') fun m => (subst w (w' m) : series j P) := by
  have hwA := isAdmissible_of_tower hw
  induction hw' with
  | base v' hv' =>
    show IsTower p r _
    cases hw with
    | base v hv => exact IsTower.base _ (automorphism_comp hv hv')
    | step r0 w0 a π v hw0 hπ0 hπ1 hv =>
      have hw0A := isAdmissible_of_tower hw0
      have hA := isAdmissible_aeval p hp.out.one_lt.le a hπ1.le
      have hV := isAdmissible_automorphism hv
      have e : (fun m => (subst (fun m => (subst w0 (subst (artinSchreier p a π) (v m) : series j P) : series j P))
          (v' m) : series j P)) = fun m => (subst w0 (subst (artinSchreier p a π)
            (subst v (v' m) : series j P) : series j P) : series j P) := by
        rw [tower_succ_eq_map hw0A a hπ1.le]
        funext m
        have hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (v' m) := HasIntegralCoeffs.hasBoundedCoeffs (hv'.1.1 m).1
        rw [subst_eq_compose (isAdmissible_comp hw0A (isAdmissible_comp hA hV)), subst_eq_compose hV, subst_eq_compose hA,
          subst_eq_compose hw0A, compose_comp hw0A (isAdmissible_comp hA hV) hb, compose_comp hA hV hb]
      rw [e]
      exact IsTower.step r0 w0 a π _ hw0 hπ0 hπ1 (automorphism_comp hv hv')
  | step r'' w'' a π v hw'' hπ0 hπ1 hv ih =>
    have hA := isAdmissible_aeval p hp.out.one_lt.le a hπ1.le
    have hV := isAdmissible_automorphism hv
    have hw''A := isAdmissible_of_tower hw''
    have e : (fun m => (subst w (subst w'' (subst (artinSchreier p a π) (v m) : series j P) : series j P) : series j P)) =
        fun m => (subst (fun m => (subst w (w'' m) : series j P)) (subst (artinSchreier p a π) (v m) : series j P) : series j P) := by
      funext m
      have hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (comparison (artinSchreier p a π) (v m)) :=
        hasBoundedCoeffs_comp hA le_rfl zero_le_one (HasIntegralCoeffs.hasBoundedCoeffs (hv.1.1 m).1)
      have e2 : (fun m => (subst w (w'' m) : series j P)) = fun m => comparison w (w'' m) := by
        funext m; rw [subst_eq_compose hwA]
      rw [e2, subst_eq_compose (isAdmissible_comp hwA hw''A), subst_eq_compose hA, subst_eq_compose hw''A, subst_eq_compose hwA,
        compose_comp hwA hw''A hb]
    rw [e]
    exact IsTower.step (r + r'') _ a π v ih hπ0 hπ1 hv

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] {p : ℕ} [hp : Fact p.Prime]

omit [IsUltrametricDist P] [CompleteSpace P] in
lemma map_derivative (i : P →+* Q) (b : Fin j) (f : series j P) : map i (pairing b f) = pairing b (map i f) := by
  ext K; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, coeff_map, map_mul, map_natCast]

omit [IsUltrametricDist P] [CompleteSpace P] in
lemma map_jacobian (i : P →+* Q) (v : Fin j → series j P) :
    map i (jacobian v) = jacobian fun m => map i (v m) := by
  unfold jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, map_derivative]

omit [IsUltrametricDist P] [CompleteSpace P] hp in
lemma automorphism_map {i : P →+* Q} (hi : iso i) {v : Fin j → series j P} (hv : autIdentityComponent v) :
    autIdentityComponent fun m => map i (v m) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩, fun m => ?_⟩
  · rw [coeff_map, hi]; exact (hv.1.1 m).1 I
  · rw [constantCoeff_map, hi]; exact (hv.1.1 m).2
  · rw [← map_jacobian, constantCoeff_map, hi]; exact hv.1.2
  · rw [constantCoeff_map, hv.2 m, map_zero]

omit [IsUltrametricDist P] [CompleteSpace P] hp in
lemma map_rootSet (i : P →+* Q) (a m : Fin j) (π : P) : map i (artinSchreier p a π m) = artinSchreier p a (i π) m := by
  by_cases h : m = a
  · subst h; simp [artinSchreier, map_sub, map_pow, map_mul, map_C]
  · simp [artinSchreier, h]

theorem tower_map {i : P →+* Q} (hi : iso i) {r : ℕ} {w : Fin j → series j P} (h : IsTower p r w) :
    IsTower p r fun m => map i (w m) := by
  induction h with
  | base v hv => exact IsTower.base _ (automorphism_map hi hv)
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hwA := isAdmissible_of_tower hw
    have hA := isAdmissible_aeval p hp.out.one_lt.le a hπ1.le
    have e : (fun m => map i (subst w (subst (artinSchreier p a π) (v m) : series j P) : series j P)) =
        fun m => (subst (fun m => map i (w m)) (subst (artinSchreier p a (i π)) (map i (v m)) : MvPowerSeries (Fin j) Q) : MvPowerSeries (Fin j) Q) := by
      funext m
      rw [map_subst (hasSubst_of_constantCoeff_zero (isAdmissible_const_zero hwA)),
        map_subst (hasSubst_of_constantCoeff_zero (isAdmissible_const_zero hA))]
      simp only [map_rootSet]
    rw [e]
    refine IsTower.step r _ a (i π) _ ih ?_ (by rw [hi]; exact hπ1) (automorphism_map hi hv)
    intro h0; apply hπ0; rw [← norm_eq_zero, ← hi, h0, norm_zero]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData
