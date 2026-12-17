import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.GoodTowerData
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

lemma adjoin_subfield {W : Fin j → series j P} (hQ : IsQuotient p W) : Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible W := fun m =>
  ⟨(hQ.1 m).1, by rw [(hQ.1 m).2, norm_zero]; exact zero_lt_one⟩

lemma subst_eq {W : Fin j → series j P} (hQ : IsQuotient p W) (f : series j P) : subst W f = comparison W f :=
  (comp_eq_subst (fun m => (hQ.1 m).2) f).symm

lemma constantCoeff_comp_subfieldMap {W : Fin j → series j P} (hQ : IsQuotient p W) {f : series j P} (hf : IsBounded f) :
    constantCoeff (comparison W f) = constantCoeff f := by
  rw [constantCoeff_comp (adjoin_subfield hQ) hf]
  have : (fun m => constantCoeff (W m)) = (0 : Fin j → P) := funext fun m => (hQ.1 m).2
  rw [this, evalAt_zero]

lemma adjoin_parameter {W : Fin j → series j P} (hQ : IsQuotient p W) (hI : ∀ f : series j P, IsBounded f → supNorm (subst W f) = supNorm f)
    {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : IsAutomorphism τ)
    {t : Fin j → series j P} (ht : ∀ m, IsBounded (t m)) (hLt : ∀ m, lambda g τ (W m) = subst W (t m)) :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.IsAdmissible t := by
  intro m
  have hA := isAdmissibleMap_of_isAutomorphism hτ
  have hWb : IsBounded (W m) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.1 m).1
  constructor
  · refine hasIntegralCoeffs_of_supNorm_le (ht m) ?_
    rw [← hI _ (ht m), ← hLt m, lambda, QuotientAdmissibility.supNorm_map _ (iso_symm hg)]
    exact sup_le_one (hasIntegralCoeffs_comp hA (hQ.1 m).1)
  · have e := congrArg constantCoeff (hLt m)
    rw [subst_eq hQ, constantCoeff_comp_subfieldMap hQ (ht m), lambda, constantCoeff_map, constantCoeff_comp hA hWb] at e
    rw [← e]
    simp only [RingEquiv.coe_toRingHom]
    rw [iso_symm hg]
    exact mem_domain_point (adjoin_subfield hQ) (fun l => (hτ.1 l).2) m

theorem preserves_of_mem {W : Fin j → series j P} (hQ : IsQuotient p W)
    (hI : ∀ f : series j P, IsBounded f → supNorm (subst W f) = supNorm f)
    {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : IsAutomorphism τ)
    {t : Fin j → series j P} (ht : ∀ m, IsBounded (t m)) (hLt : ∀ m, lambda g τ (W m) = subst W (t m)) :
    ∃ τ' : Fin j → series j P, IsAutomorphism τ' ∧
      ∀ m, comparison τ (W m) = subst (fun l => map (g : P →+* P) (W l)) (τ' m) := by
  have hAt := adjoin_parameter hQ hI hg hτ ht hLt
  have hA := isAdmissibleMap_of_isAutomorphism hτ
  have hAW := adjoin_subfield hQ
  refine ⟨fun m => map (g : P →+* P) (t m), QuotientAdmissibility.isAutomorphism_map _ hg ⟨hAt, ?_⟩, fun m => ?_⟩
  · obtain ⟨ρ, h0, h1, hW', ht', -⟩ := exists_admissible_retraction hAW hAt (zero_mem_domain (P := P))
    obtain ⟨ρ2, h02, h12, hτ', hW2, -⟩ := exists_admissible_retraction hA hAW (zero_mem_domain (P := P))
    have e1 : jacobian (fun m => comparison W (t m)) = comparison W (jacobian t) * jacobian W := jacobian_comp hW' ht' h0 h1
    have e2 : jacobian (fun m => comparison τ (W m)) = comparison τ (jacobian W) * jacobian τ := jacobian_comp hτ' hW2 h02 h12
    have e3 : (fun m => comparison W (t m)) = fun m => map (g.symm : P →+* P) (comparison τ (W m)) :=
      funext fun m => by rw [← subst_eq hQ, ← hLt m]; rfl
    have e4 := congrArg (fun F => ‖constantCoeff F‖) (congrArg jacobian e3)
    rw [e1, ← QuotientAdmissibility.map_jacobian, e2, constantCoeff_map, map_mul, map_mul, norm_mul,
      constantCoeff_comp_subfieldMap hQ (QuotientAdmissibility.isBounded_jacobian fun m => ht m)] at e4
    simp only [RingEquiv.coe_toRingHom] at e4
    rw [iso_symm hg, norm_mul, constantCoeff_comp hA (TowerData.isBounded_of_isLocallyConstant hQ.2.1),
      QuotientAdmissibility.norm_evalAt_const hQ.2.1 (fun l => (hτ.1 l).2), hτ.2, mul_one] at e4
    have hc : ‖constantCoeff (jacobian W)‖ ≠ 0 := norm_ne_zero_iff.2 hQ.2.1.1
    have := mul_right_cancel₀ hc (e4.trans (one_mul _).symm)
    exact this
  · rw [← map_map_symm g (comparison τ (W m))]
    show map _ (lambda g τ (W m)) = _
    rw [hLt m, map_subst (hasSubst_of_constantCoeff_zero fun l => (hQ.1 l).2)]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
open Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

theorem coeffFunctional_sub {W : Fin j → series j P} (hQ : IsQuotient p W)
    (hI : ∀ f : series j P, IsBounded f → supNorm (subst W f) = supNorm f)
    {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : IsAutomorphism τ)
    {t : Fin j → series j P} (ht : ∀ m, IsBounded (t m)) (hLt : ∀ m, lambda g τ (W m) = subst W (t m))
    {h : series j P} (hh : IsBounded h) :
    lambda g τ (subst W h) = subst W (comparison t (map (g.symm : P →+* P) h)) := by
  have hAt := adjoin_parameter hQ hI hg hτ ht hLt
  have hA := isAdmissibleMap_of_isAutomorphism hτ
  have hAW := adjoin_subfield hQ
  have hb : IsBounded (map (g.symm : P →+* P) h) := QuotientAdmissibility.isBounded_map _ (iso_symm hg) hh
  rw [subst_eq hQ, subst_eq hQ, lambda, Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.comp_comp hA hAW hh, map_comp (iso_symm hg) (isAdmissibleMap_comp hA hAW) hh]
  have e : (fun m => map (g.symm : P →+* P) (comp τ W m)) = comp W t := by
    funext m; show lambda g τ (W m) = _; rw [hLt m, subst_eq hQ]; rfl
  rw [e, Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.comp_comp hAW hAt hb]

lemma eval_coeffFunctional {g : P ≃+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : IsAutomorphism τ)
    {x : Fin j → P} (hx : IsInDomain x) {F : series j P} (hF : IsBounded F) :
    evalAt x (lambda g τ F) = g.symm (evalAt (point τ fun l => g (x l)) F) := by
  have hA := isAdmissibleMap_of_isAutomorphism hτ
  have hgx : IsInDomain fun l => g (x l) := fun l => by rw [hg]; exact hx l
  have := evalAt_map (i := (g.symm : P →+* P)) (fun y => iso_symm hg y) hgx (Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp hA hF)
  simp only [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this
  rw [lambda, this, Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.evalAt_comp hA hgx hF]

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p : ℕ}
open Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

theorem top_descent (hCF : HasConstantFibers k p) (hP : LargeAction k P) {w β β' : Fin j → series j P} (hQ : IsQuotient p w)
    (hβ : ∀ m, IsBounded (β' m) ∧ β m = subst w (β' m))
    (hinj : ∀ a a' : Fin j → P, IsInDomain a → IsInDomain a' → (∀ m, evalAt a (β' m) = evalAt a' (β' m)) → a = a')
    {g : P ≃+* P} {τ : Fin j → series j P} (h : GoodTowerData β g τ) :
    ∃ t : Fin j → series j P, (∀ m, IsBounded (t m)) ∧ ∀ m, lambda g τ (w m) = subst w (t m) := by
  have hA := isAdmissibleMap_of_isAutomorphism h.aut
  have hAW := adjoin_subfield hQ
  have hgx : ∀ x : Fin j → P, IsInDomain x → IsInDomain fun l => g (x l) := fun x hx l => by rw [h.iso]; exact hx l
  have hval : ∀ x, IsInDomain x → ∀ n, evalAt (point w (point τ fun l => g (x l))) (β' n) =
      g (evalAt (point w x) (β' n)) := by
    intro x hx n
    have hz : IsInDomain (point τ fun l => g (x l)) := mem_domain_point hA (hgx x hx)
    have hβb : IsBounded (β n) := by rw [(hβ n).2, subst_eq hQ]; exact Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.hasBoundedCoeffs_comp hAW (hβ n).1
    have e1 : evalAt (point w (point τ fun l => g (x l))) (β' n) = evalAt (point τ fun l => g (x l)) (β n) := by
      rw [(hβ n).2, subst_eq hQ, Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.evalAt_comp hAW hz (hβ n).1]
    have e2 : evalAt (point τ fun l => g (x l)) (β n) =
        evalAt (fun l => g (x l)) (map (g : P →+* P) (β n)) := by
      rw [← h.conj n, Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.evalAt_comp hA (hgx x hx) hβb]
    have e3 : evalAt (fun l => g (x l)) (map (g : P →+* P) (β n)) = g (evalAt x (β n)) := by
      have := evalAt_map (i := (g : P →+* P)) (fun y => h.iso y) hx hβb
      simpa using this
    have e4 : evalAt x (β n) = evalAt (point w x) (β' n) := by
      rw [(hβ n).2, subst_eq hQ, Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction.evalAt_comp hAW hx (hβ n).1]
    rw [e1, e2, e3, e4]
  have key : ∀ m, ∃ t : series j P, IsBounded t ∧ lambda g τ (w m) = subst w t := by
    intro m
    have hwb : IsBounded (w m) := hasBoundedCoeffs_of_hasIntegralCoeffs (hQ.1 m).1
    obtain ⟨t, htb, -, heq⟩ := hCF j P w (lambda g τ (w m)) hP hQ (isBounded_coeffFunctional h.iso hA hwb) (by
      intro x x' hx hx' hxx'
      rw [eval_coeffFunctional h.iso h.aut hx hwb, eval_coeffFunctional h.iso h.aut hx' hwb]
      congr 1
      have hy : point w (point τ fun l => g (x l)) = point w (point τ fun l => g (x' l)) :=
        hinj _ _ (mem_domain_point hAW (mem_domain_point hA (hgx x hx))) (mem_domain_point hAW (mem_domain_point hA (hgx x' hx'))) (fun n => by
          rw [hval x hx n, hval x' hx' n, show point w x = point w x' from funext hxx'])
      exact congrFun hy m)
    exact ⟨t, htb, heq⟩
  choose t ht using key
  exact ⟨t, fun m => (ht m).1, fun m => (ht m).2⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower
