import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AutomorphismComposition
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator

namespace Recentering
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem eq_zero_of_mem_fiber {g : Fin j → series j P} (hg : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (g a)) {v : Fin j → P} (hv : IsInDomain v)
    (hfib : ∀ a, evalAt v (g a) = constantCoeff (g a)) (hsmall : ‖v‖ < ‖constantCoeff (jacobian g)‖) :
    v = 0 := by
  have hO : ∀ f, f ∈ SeriesComposition.bounded (Fin j) P ↔ IsBounded f := fun f => SeriesComposition.mem_bounded
  let ψ : SeriesComposition.bounded (Fin j) P →+* P := (SeriesComposition.evalHom v hv).toRingHom
  have hψ : BestApproximation.IsContracting ψ :=
    ⟨fun f => SeriesComposition.norm_eval_le (fun m => (hv m).le) _ f.2, fun b => (SeriesComposition.evalHom v hv).commutes b⟩
  have hψX : ∀ l, ψ ⟨X l, (hO _).2 (SeriesComposition.hasBoundedCoeffs_X l)⟩ = v l := fun l => SeriesComposition.eval_X v l
  set r := ‖v‖ with hr
  set c := ‖constantCoeff (jacobian g)‖ with hc
  have hr0 : 0 ≤ r := norm_nonneg _
  have hc0 : 0 < c := lt_of_le_of_lt hr0 hsmall
  have hX : ∀ l, ‖ψ ⟨X l, (hO _).2 (SeriesComposition.hasBoundedCoeffs_X l)⟩‖ ≤ r := fun l => by
    rw [hψX]; exact norm_le_pi_norm v l
  set L : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (g a)
  have hLa : ∀ i, ‖(L.mulVec v) i‖ ≤ r ^ 2 := by
    intro i
    have h2 := BestApproximation.secondOrder_approx hO hψ hr0 hX ⟨g i, (hO _).2 ⟨1, hg i⟩⟩
    have e : ψ ⟨g i, (hO _).2 ⟨1, hg i⟩⟩ = evalAt v (g i) := rfl
    simp only [hψX] at h2
    rw [e, hfib i, sub_self, zero_sub, norm_neg] at h2
    have hs : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g i) ≤ 1 := SeriesComposition.supNorm_le zero_le_one (hg i)
    refine le_trans ?_ ((h2.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg r))).trans (by rw [mul_one]))
    rfl
  have hdet : ‖L.det‖ = c := by rw [hc, BestApproximation.constantCoeff_jacobian]
  have hLle : ∀ a b, ‖L a b‖ ≤ 1 := fun a b => hg a _
  have key : L.det • v = L.adjugate.mulVec (L.mulVec v) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hbound : ∀ m, c * ‖v m‖ ≤ r ^ 2 := by
    intro m
    have := congrFun key m
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← hdet, ← norm_mul, this]
    show ‖∑ i, L.adjugate m i * (L.mulVec v) i‖ ≤ _
    refine BestApproximation.sum_le_of_le _ _ (sq_nonneg r) fun i _ => ?_
    rw [norm_mul]
    calc _ ≤ 1 * r ^ 2 := mul_le_mul (BestApproximation.norm_adjugate_le L hLle _ _) (hLa i) (norm_nonneg _) zero_le_one
      _ = r ^ 2 := one_mul _
  have hle : r ≤ r ^ 2 / c :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => (le_div_iff₀ hc0).2 (by linarith [hbound m])
  by_contra hne
  have hrpos : 0 < r := norm_pos_iff.2 hne
  rw [le_div_iff₀ hc0] at hle
  nlinarith

lemma partialDeriv_C (b : Fin j) (c : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (C c : series j P) = 0 := by
  ext K
  rw [SeriesComposition.coeff_pderiv, coeff_C, if_neg, mul_zero, map_zero]
  intro h; have := congrArg (fun F => F b) h; simp at this

lemma jacobian_recenter (a : Fin j → P) : jacobian (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) = 1 := by
  unfold jacobian
  have : (Matrix.of fun x y => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing y (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a x)) = Matrix.of fun x y => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing y (X x : series j P) := by
    ext x y
    simp only [Matrix.of_apply]
    rw [show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a x = C (a x) + X x from rfl, SeriesComposition.pderiv_add, partialDeriv_C, zero_add]
  rw [this]
  exact SeriesComposition.jacobian_X
end
end Recentering

namespace Recentering
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma constantCoeff_comp_recenter {a : Fin j → P} (ha : IsInDomain a) {f : series j P} (hf : IsBounded f) :
    constantCoeff (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) f) = evalAt a f := by
  have h0 : IsInDomain (0 : Fin j → P) := fun m => by simp
  rw [← evalAt_zero_eq_constantCoeff, evalAt_recenter ha h0 hf]; congr 1; funext m; simp

theorem localization_injective {β : Fin j → series j P} {B : ℝ} (hB : ∀ m I, ‖coeff I (β m)‖ ≤ B) (hjac : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β))
    {lam : P} (hlam : ‖lam‖ * B ≤ 1) {y y' : Fin j → P} (hy : IsInDomain y) (hy' : IsInDomain y')
    (hsmall : ‖y - y'‖ < ‖lam‖ ^ j * ‖constantCoeff (jacobian β)‖)
    (hev : ∀ m, evalAt y (β m) = evalAt y' (β m)) : y = y' := by
  have hβb : ∀ m, IsBounded (β m) := fun m => ⟨B, hB m⟩
  have hv : IsInDomain (y - y') := mem_disk_sub hy hy'
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius hy'
  have hadm : IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y') := isAdmissible_recenter h1.le hr
  set g : Fin j → series j P := fun a => C lam * comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y') (β a) with hgdef
  have hg : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (g a) := fun a I => by
    rw [hgdef]; simp only
    rw [coeff_C_mul, norm_mul]
    have : ‖coeff I (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y') (β a))‖ ≤ B := by
      refine (norm_coeff_le_supNorm (isBounded_recenter hy' (hβb a)) I).trans ?_
      rw [supNorm_recenter hy' (hβb a)]
      exact SeriesComposition.supNorm_le ((norm_nonneg _).trans (hB a 0)) (hB a)
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans hlam
  have hfib : ∀ a, evalAt (y - y') (g a) = constantCoeff (g a) := fun a => by
    rw [hgdef]; simp only
    rw [SeriesComposition.eval_mul hv (SeriesComposition.hasBoundedCoeffs_C _) (isBounded_recenter hy' (hβb a)), SeriesComposition.eval_C, map_mul,
      constantCoeff_C, constantCoeff_comp_recenter hy' (hβb a), evalAt_recenter hy' hv (hβb a)]
    congr 1
    rw [← hev a]; congr 1; funext m; simp
  have hjg : constantCoeff (jacobian g) = lam ^ j * evalAt y' (jacobian β) := by
    rw [BestApproximation.constantCoeff_jacobian]
    have hM : (Matrix.of fun a b => coeff (Finsupp.single b 1) (g a)) =
        lam • Matrix.of fun a b => coeff (Finsupp.single b 1) (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y') (β a)) := by
      ext a b; simp [hgdef, coeff_C_mul]
    rw [hM, Matrix.det_smul, Fintype.card_fin, ← BestApproximation.constantCoeff_jacobian,
      hasBoundedCoeffs_jacobian_comp hadm hβb h0 h1, map_mul, jacobian_recenter, map_one, mul_one,
      constantCoeff_comp_recenter hy' (hasBoundedCoeffs_jacobian hβb)]
  have hn : ‖constantCoeff (jacobian g)‖ = ‖lam‖ ^ j * ‖constantCoeff (jacobian β)‖ := by
    rw [hjg, norm_mul, norm_pow, norm_evalAt_constant hjac hy']
  have := eq_zero_of_mem_fiber hg hv hfib (by rw [hn]; exact hsmall)
  exact sub_eq_zero.1 this
end
end Recentering

theorem lift_unique {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P]
    [CompleteSpace P] [Algebra k P] (hP : LargeAction k P) {j : ℕ} {β : Fin j → series j P} (hβ : ∀ m, IsBounded (β m))
    (hjac : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) {δ δ' : Fin j → series j P} (hδ : IsAutomorphism δ) (hδ' : IsAutomorphism δ')
    (hb : ∀ m, comparison δ (β m) = β m) (hb' : ∀ m, comparison δ' (β m) = β m)
    (h0 : ∀ m, constantCoeff (δ m) = constantCoeff (δ' m)) : δ = δ' := by
  choose Cb hCb using hβ
  set B : ℝ := 1 + ∑ m, |Cb m| with hBdef
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ m, |Cb m| := Finset.sum_nonneg fun m _ => abs_nonneg _
    linarith
  have hB : ∀ m I, ‖coeff I (β m)‖ ≤ B := fun m I => by
    have h1 : |Cb m| ≤ ∑ m, |Cb m| :=
      Finset.single_le_sum (f := fun m => |Cb m|) (fun m _ => abs_nonneg _) (Finset.mem_univ m)
    linarith [hCb m I, le_abs_self (Cb m)]
  have hβb : ∀ m, IsBounded (β m) := fun m => ⟨B, hB m⟩
  obtain ⟨lam, hlam⟩ := hP.onto (1 / B) (by positivity)
  have hlamB : ‖lam‖ * B ≤ 1 := by rw [hlam, one_div, inv_mul_cancel₀ (by positivity)]
  have hlam0 : 0 < ‖lam‖ := by rw [hlam]; positivity
  set c₀ := ‖constantCoeff (jacobian β)‖ with hc₀
  have hc0 : 0 < c₀ := norm_pos_iff.2 hjac.1
  set R := ‖lam‖ ^ j * c₀ with hR
  have hR0 : 0 < R := by positivity
  set ρ := min (R / 2) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  obtain ⟨π, hπ⟩ := hP.onto ρ hρ0.le
  have hπ0 : π ≠ 0 := fun h => by rw [h, norm_zero] at hπ; linarith
  have hD0 : IsInDomain (0 : Fin j → P) := fun m => by simp
  have hpt : ∀ w : Fin j → P, IsInDomain w → ∀ m,
      evalAt (fun i => π * w i) (δ m) = evalAt (fun i => π * w i) (δ' m) := by
    intro w hw
    set z : Fin j → P := fun i => π * w i with hz
    have hzle : ∀ i, ‖z i‖ ≤ ρ := fun i => by
      rw [hz]; simp only; rw [norm_mul, hπ]
      exact (mul_le_of_le_one_right hρ0.le (hw i).le)
    have hzD : IsInDomain z := fun i => lt_of_le_of_lt (hzle i) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    have hzn : ‖z‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 hzle
    set y : Fin j → P := fun m => evalAt z (δ m) with hy
    set y' : Fin j → P := fun m => evalAt z (δ' m) with hy'
    have hyD : IsInDomain y := evalAt_mem_disk_of_isAutomorphism hδ hzD
    have hyD' : IsInDomain y' := evalAt_mem_disk_of_isAutomorphism hδ' hzD
    have hclose : ‖y - y'‖ < R := by
      refine lt_of_le_of_lt (b := ρ) ?_ (lt_of_le_of_lt (min_le_left (R / 2) (1 / 2)) (half_lt_self hR0))
      refine (pi_norm_le_iff_of_nonneg hρ0.le).2 fun m => ?_
      have e : (y - y') m = (evalAt z (δ m) - evalAt 0 (δ m)) - (evalAt z (δ' m) - evalAt 0 (δ' m)) := by
        rw [evalAt_zero_eq_constantCoeff, evalAt_zero_eq_constantCoeff, h0 m]; simp [hy, hy']
      rw [e]
      have l1 := lipschitz_of_hasIntegralCoeffs (hδ.1 m).1 hzD hD0
      have l2 := lipschitz_of_hasIntegralCoeffs (hδ'.1 m).1 hzD hD0
      rw [sub_zero] at l1 l2
      exact (norm_sub_le_max_norm _ _).trans (max_le (l1.trans hzn) (l2.trans hzn))
    have hev : ∀ m, evalAt y (β m) = evalAt y' (β m) := fun m => by
      rw [hy, hy', ← evalAt_comp_automorphism hδ hzD (hβb m), ← evalAt_comp_automorphism hδ' hzD (hβb m), hb m, hb' m]
    have := Recentering.localization_injective hB hjac hlamB hyD hyD' hclose hev
    intro m
    exact congrFun this m
  funext m
  set f := δ m - δ' m with hf
  have hfi : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f := hasIntegralCoeffs_sub (hδ.1 m).1 (hδ'.1 m).1
  let s : series j P := fun I => coeff I f * π ^ I.degree
  have hsc : ∀ I, coeff I s = coeff I f * π ^ I.degree := fun I => rfl
  have hsb : IsBounded s := ⟨1, fun I => by
    rw [hsc, norm_mul, norm_pow, hπ]
    exact mul_le_one₀ (hfi I) (pow_nonneg hρ0.le _)
      (pow_le_one₀ hρ0.le ((min_le_right _ _).trans (by norm_num)))⟩
  have hs0 : s = 0 := by
    refine eq_zero_of_forall_evalAt_eq_zero_of_large hP hsb fun w hw => ?_
    have hzD : IsInDomain (fun i => π * w i) := fun i => by
      rw [norm_mul, hπ]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hρ0.le (hw i).le)
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    have e : evalAt w s = evalAt (fun i => π * w i) f := by
      rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum]; congr 1; funext I; rw [hsc, monotone_scale]; ring
    rw [e, hf, SeriesComposition.eval_sub hzD ⟨1, (hδ.1 m).1⟩ ⟨1, (hδ'.1 m).1⟩, hpt w hw m, sub_self]
  have hf0 : f = 0 := by
    ext I
    have := congrArg (coeff I) hs0
    rw [hsc, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hπ0)
  exact sub_eq_zero.1 hf0

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
