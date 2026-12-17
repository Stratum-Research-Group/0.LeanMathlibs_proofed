import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SeriesImage
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower

section
variable {j : ℕ} {P : Type u} [NormedField P] {p : ℕ}

lemma subfield_congr (T T' : Twist j P) (n : ℕ) (hv : ∀ i ≤ n, T.v i = T'.v i) (ha : ∀ i < n, T.a i = T'.a i)
    (hπ : ∀ i < n, T.π i = T'.π i) : ∀ l ≤ n, T.invariantDomain p l = T'.invariantDomain p l := by
  intro l
  induction l with
  | zero => intro _; simp only [Twist.invariantDomain]; exact hv 0 (Nat.zero_le _)
  | succ l ih =>
    intro hl
    simp only [Twist.invariantDomain]
    rw [ih (by omega), hv (l + 1) hl, ha l (by omega), hπ l (by omega)]

theorem exists_chain (hj : 0 < j) (π₀ : P) (hπ₀ : π₀ ≠ 0 ∧ ‖π₀‖ < 1) {r : ℕ} {w : Fin j → series j P}
    (hw : IsTower p r w) :
    ∃ T : Twist j P, T.r = r ∧ T.invariantDomain p r = w ∧ ∀ l ≤ r, IsTower p l (T.invariantDomain p l) := by
  induction hw with
  | base v hv =>
    refine ⟨⟨0, fun _ => v, fun _ => ⟨0, hj⟩, fun _ => π₀, fun _ => hv, fun _ => hπ₀⟩, rfl, rfl, ?_⟩
    intro l hl
    have : l = 0 := by omega
    subst this
    exact IsTower.base _ hv
  | step r w a π v hw hπ hπ1 hv ih =>
    obtain ⟨T, -, hW, hlev⟩ := ih
    let T' : Twist j P := ⟨r + 1, fun i => if i = r + 1 then v else T.v i,
      fun i => if i = r then a else T.a i, fun i => if i = r then π else T.π i,
      fun i => by split_ifs; exacts [hv, T.aut i],
      fun i => by split_ifs; exacts [⟨hπ, hπ1⟩, T.π_lt i]⟩
    have hag : ∀ l ≤ r, T'.invariantDomain p l = T.invariantDomain p l := subfield_congr T' T r
      (fun i hi => by simp only [T', if_neg (show i ≠ r + 1 by omega)])
      (fun i hi => by simp only [T', if_neg (show i ≠ r by omega)])
      (fun i hi => by simp only [T', if_neg (show i ≠ r by omega)])
    have htop : T'.invariantDomain p (r + 1) =
        fun m => (subst w (subst (artinSchreier p a π : Fin j → series j P) (v m) : series j P) : series j P) := by
      funext m
      simp only [Twist.invariantDomain]
      rw [hag r le_rfl, hW]
      simp [T']
    refine ⟨T', rfl, htop, fun l hl => ?_⟩
    rcases eq_or_lt_of_le hl with h | h
    · subst h; rw [htop]; exact IsTower.step r w a π v hw hπ hπ1 hv
    · rw [hag l (by omega)]; exact hlev l (by omega)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

variable {W W' v : Fin j → series j P} {a : Fin j} {π : P}

lemma extensionStep_subfield (hW : IsAdmissible 0 W) (hπ : ‖π‖ < 1) (hv : autIdentityComponent v)
    (hW' : W' = fun m => subst W (subst (artinSchreier p a π : Fin j → series j P) (v m))) :
    W' = fun m => comparison W (comparison (artinSchreier p a π) (v m)) := by
  have hA : IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  rw [hW']; funext m
  rw [← comp_eq_subst (fun l => isAdmissible_const_zero hA l), ← comp_eq_subst (fun l => isAdmissible_const_zero hW l)]

lemma extensionStep_le (hW : IsAdmissible 0 W) (hπ : ‖π‖ < 1) (hv : autIdentityComponent v)
    (hW' : W' = fun m => subst W (subst (artinSchreier p a π : Fin j → series j P) (v m))) {h : series j P}
    (hh : IsBounded h) : ∃ h' : series j P, IsBounded h' ∧ comparison W' h = comparison W h' := by
  have hA : IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  have hAv := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isAdmissible_comp hA (isAdmissible_automorphism hv)
  refine ⟨comparison (fun m => comparison (artinSchreier p a π) (v m)) h, hasBoundedCoeffs_comp hAv le_rfl zero_le_one hh, ?_⟩
  rw [extensionStep_subfield hW hπ hv hW', compose_comp hW hAv hh]

lemma exists_isAdmissible_comparison_artinSchreier_eq (hW : IsAdmissible 0 W) (hπ : ‖π‖ < 1) (hv : autIdentityComponent v)
    (hW' : W' = fun m => subst W (subst (artinSchreier p a π : Fin j → series j P) (v m))) :
    ∃ u : Fin j → series j P, IsAdmissible 0 u ∧ ∀ h : series j P, IsBounded h →
      comparison W (comparison (artinSchreier p a π) h) = comparison W' (comparison u h) := by
  have hA : IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  have hAv := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isAdmissible_comp hA (isAdmissible_automorphism hv)
  obtain ⟨u, hu, h1, -⟩ := automorphism_inv hv
  refine ⟨u, hu, fun h hh => ?_⟩
  have hub : IsBounded (comparison u h) := hasBoundedCoeffs_comp hu le_rfl zero_le_one hh
  rw [extensionStep_subfield hW hπ hv hW', compose_comp hW hAv hub, compose_comp hA (isAdmissible_automorphism hv) hub,
    ← compose_comp (isAdmissible_automorphism hv) hu hh, show (fun m => comparison v (u m)) = fun m => X m from funext h1,
    comp_X_eq_self]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

variable {W W' v : Fin j → series j P} {a : Fin j} {π : P}

lemma extensionStep_lt (hW : IsAdmissible 0 W) (hπ : ‖π‖ < 1) (hv : autIdentityComponent v)
    (hW' : W' = fun m => subst W (subst (artinSchreier p a π : Fin j → series j P) (v m))) {f : series j P}
    (hf : IsBounded f) : ∃ G : Fin p → series j P, (∀ e, IsBounded (G e)) ∧
      comparison W f = ∑ e : Fin p, comparison W' (G e) * W a ^ (e : ℕ) := by
  have hA : IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  obtain ⟨u, hu, hup⟩ := exists_isAdmissible_comparison_artinSchreier_eq hW hπ hv hW'
  obtain ⟨G0, hG0, hT⟩ := exists_termSeries (p := p) (a := a) hπ hf
  refine ⟨fun e => comparison u (G0 e), fun e => hasBoundedCoeffs_comp hu le_rfl zero_le_one (hG0 e), ?_⟩
  have hb1 : ∀ e, IsBounded (comparison (artinSchreier p a π) (G0 e)) := fun e => hasBoundedCoeffs_comp hA le_rfl zero_le_one (hG0 e)
  rw [← hT, term, compose_sum hW _ _ (fun e => hasBoundedCoeffs_mul (hb1 e) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) _))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [comp_mul hW le_rfl zero_lt_one (hb1 e) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) _), compose_pow hW (hasBoundedCoeffs_X a),
    comp_X, hup _ (hG0 e)]

lemma extensionStep_root (hW : IsAdmissible 0 W) (hπ : ‖π‖ < 1) (hv : autIdentityComponent v)
    (hW' : W' = fun m => subst W (subst (artinSchreier p a π : Fin j → series j P) (v m))) :
    ∃ b : series j P, IsBounded b ∧ W a ^ p - C (π ^ (p - 1)) * W a = comparison W' b := by
  have hA : IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  obtain ⟨u, hu, hup⟩ := exists_isAdmissible_comparison_artinSchreier_eq hW hπ hv hW'
  refine ⟨comparison u (X a), hasBoundedCoeffs_comp hu le_rfl zero_le_one (hasBoundedCoeffs_X a), ?_⟩
  rw [← hup _ (hasBoundedCoeffs_X a), comp_X, aeval_self, compose_sub hW (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) _)
    (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X a)), compose_pow hW (hasBoundedCoeffs_X a), comp_C_mul, comp_X]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower
