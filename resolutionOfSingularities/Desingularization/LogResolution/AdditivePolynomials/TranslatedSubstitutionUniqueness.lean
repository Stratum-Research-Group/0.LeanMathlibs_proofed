import Desingularization.LogResolution.AdditivePolynomials.PolydiscAutomorphismComp
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations
universe u

namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

namespace TranslateSubstitution
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem eq_zero_of_evalTsum_eq_constantCoeff {g : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g a)) {v : Fin j → P} (hv : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc v)
    (hfib : ∀ a, Desingularization.NonarchimedeanAnalysis.evalTsum v (g a) = constantCoeff (g a)) (hsmall : ‖v‖ < ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian g)‖) :
    v = 0 := by
  have hO : ∀ f, f ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_boundedSeries
  let ψ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* P := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom v hv).toRingHom
  have hψ : ContractiveFiniteSums.IsContractive ψ :=
    ⟨fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hv m).le) _ f.2, fun b => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom v hv).commutes b⟩
  have hψX : ∀ l, ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ = v l := fun l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X v l
  set r := ‖v‖ with hr
  set c := ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian g)‖ with hc
  have hr0 : 0 ≤ r := norm_nonneg _
  have hc0 : 0 < c := lt_of_le_of_lt hr0 hsmall
  have hX : ∀ l, ‖ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ ≤ r := fun l => by
    rw [hψX]; exact norm_le_pi_norm v l
  set L : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (g a)
  have hLa : ∀ i, ‖(L.mulVec v) i‖ ≤ r ^ 2 := by
    intro i
    have h2 := ContractiveFiniteSums.norm_map_sub_firstOrder_le hO hψ hr0 hX ⟨g i, (hO _).2 ⟨1, hg i⟩⟩
    have e : ψ ⟨g i, (hO _).2 ⟨1, hg i⟩⟩ = Desingularization.NonarchimedeanAnalysis.evalTsum v (g i) := rfl
    simp only [hψX] at h2
    rw [e, hfib i, sub_self, zero_sub, norm_neg] at h2
    have hs : Desingularization.NonarchimedeanAnalysis.supNorm (g i) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hg i)
    refine le_trans ?_ ((h2.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg r))).trans (by rw [mul_one]))
    rfl
  have hdet : ‖L.det‖ = c := by rw [hc, ContractiveFiniteSums.constantCoeff_jacobian]
  have hLle : ∀ a b, ‖L a b‖ ≤ 1 := fun a b => hg a _
  have key : L.det • v = L.adjugate.mulVec (L.mulVec v) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hbound : ∀ m, c * ‖v m‖ ≤ r ^ 2 := by
    intro m
    have := congrFun key m
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← hdet, ← norm_mul, this]
    show ‖∑ i, L.adjugate m i * (L.mulVec v) i‖ ≤ _
    refine ContractiveFiniteSums.norm_sum_le_of_forall_le _ _ (sq_nonneg r) fun i _ => ?_
    rw [norm_mul]
    calc _ ≤ 1 * r ^ 2 := mul_le_mul (ContractiveFiniteSums.norm_adjugate_apply_le_one L hLle _ _) (hLa i) (norm_nonneg _) zero_le_one
      _ = r ^ 2 := one_mul _
  have hle : r ≤ r ^ 2 / c :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => (le_div_iff₀ hc0).2 (by linarith [hbound m])
  by_contra hne
  have hrpos : 0 < r := norm_pos_iff.2 hne
  rw [le_div_iff₀ hc0] at hle
  nlinarith

lemma formalPartialDeriv_C (b : Fin j) (c : P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_C, if_neg, mul_zero, map_zero]
  intro h; have := congrArg (fun F => F b) h; simp at this

lemma jacobian_translateSubst (a : Fin j → P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) = 1 := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  have : (Matrix.of fun x y => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv y (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a x)) = Matrix.of fun x y => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv y (X x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    ext x y
    simp only [Matrix.of_apply]
    rw [show Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a x = C (a x) + X x from rfl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, formalPartialDeriv_C, zero_add]
  rw [this]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X
end
end TranslateSubstitution

namespace TranslateSubstitution
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma constantCoeff_comp_translateSubst {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) = Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha h0 hf]; congr 1; funext m; simp

theorem eq_of_evalTsum_eq_of_norm_sub_lt {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {B : ℝ} (hB : ∀ m I, ‖coeff I (β m)‖ ≤ B) (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {lam : P} (hlam : ‖lam‖ * B ≤ 1) {y y' : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (hy' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y')
    (hsmall : ‖y - y'‖ < ‖lam‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖)
    (hev : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum y (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum y' (β m)) : y = y' := by
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => ⟨B, hB m⟩
  have hv : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (y - y') := inOpenUnitPolydisc_sub hy hy'
  obtain ⟨ρ, h0, h1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hy'
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y') := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst h1.le hr
  set g : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a => C lam * Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y') (β a) with hgdef
  have hg : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g a) := fun a I => by
    rw [hgdef]; simp only
    rw [coeff_C_mul, norm_mul]
    have : ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y') (β a))‖ ≤ B := by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hy' (hβb a)) I).trans ?_
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_translateSubst hy' (hβb a)]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le ((norm_nonneg _).trans (hB a 0)) (hB a)
    exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans hlam
  have hfib : ∀ a, Desingularization.NonarchimedeanAnalysis.evalTsum (y - y') (g a) = constantCoeff (g a) := fun a => by
    rw [hgdef]; simp only
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hv (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hy' (hβb a)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, map_mul,
      constantCoeff_C, constantCoeff_comp_translateSubst hy' (hβb a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hy' hv (hβb a)]
    congr 1
    rw [← hev a]; congr 1; funext m; simp
  have hjg : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian g) = lam ^ j * Desingularization.NonarchimedeanAnalysis.evalTsum y' (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
    rw [ContractiveFiniteSums.constantCoeff_jacobian]
    have hM : (Matrix.of fun a b => coeff (Finsupp.single b 1) (g a)) =
        lam • Matrix.of fun a b => coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst y') (β a)) := by
      ext a b; simp [hgdef, coeff_C_mul]
    rw [hM, Matrix.det_smul, Fintype.card_fin, ← ContractiveFiniteSums.constantCoeff_jacobian,
      jacobian_comp hadm hβb h0 h1, map_mul, jacobian_translateSubst, map_one, mul_one,
      constantCoeff_comp_translateSubst hy' (hasBoundedCoeffs_jacobian hβb)]
  have hn : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian g)‖ = ‖lam‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ := by
    rw [hjg, norm_mul, norm_pow, norm_evalTsum_of_hasConstantNorm hjac hy']
  have := eq_zero_of_evalTsum_eq_constantCoeff hg hv hfib (by rw [hn]; exact hsmall)
  exact sub_eq_zero.1 this
end
end TranslateSubstitution

theorem eq_of_comp_eq_self_of_constantCoeff_eq {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P]
    [CompleteSpace P] [Algebra k P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {j : ℕ} {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ')
    (hb : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = β m) (hb' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β m) = β m)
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
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => ⟨B, hB m⟩
  obtain ⟨lam, hlam⟩ := hP.onto (1 / B) (by positivity)
  have hlamB : ‖lam‖ * B ≤ 1 := by rw [hlam, one_div, inv_mul_cancel₀ (by positivity)]
  have hlam0 : 0 < ‖lam‖ := by rw [hlam]; positivity
  set c₀ := ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ with hc₀
  have hc0 : 0 < c₀ := norm_pos_iff.2 hjac.1
  set R := ‖lam‖ ^ j * c₀ with hR
  have hR0 : 0 < R := by positivity
  set ρ := min (R / 2) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  obtain ⟨π, hπ⟩ := hP.onto ρ hρ0.le
  have hπ0 : π ≠ 0 := fun h => by rw [h, norm_zero] at hπ; linarith
  have hD0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have hpt : ∀ w : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w → ∀ m,
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => π * w i) (δ m) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => π * w i) (δ' m) := by
    intro w hw
    set z : Fin j → P := fun i => π * w i with hz
    have hzle : ∀ i, ‖z i‖ ≤ ρ := fun i => by
      rw [hz]; simp only; rw [norm_mul, hπ]
      exact (mul_le_of_le_one_right hρ0.le (hw i).le)
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := fun i => lt_of_le_of_lt (hzle i) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    have hzn : ‖z‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 hzle
    set y : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ m) with hy
    set y' : Fin j → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum z (δ' m) with hy'
    have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_evalTsum hδ hzD
    have hyD' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y' := inOpenUnitPolydisc_evalTsum hδ' hzD
    have hclose : ‖y - y'‖ < R := by
      refine lt_of_le_of_lt (b := ρ) ?_ (lt_of_le_of_lt (min_le_left (R / 2) (1 / 2)) (half_lt_self hR0))
      refine (pi_norm_le_iff_of_nonneg hρ0.le).2 fun m => ?_
      have e : (y - y') m = (Desingularization.NonarchimedeanAnalysis.evalTsum z (δ m) - Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)) - (Desingularization.NonarchimedeanAnalysis.evalTsum z (δ' m) - Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ' m)) := by
        rw [evalTsum_zero, evalTsum_zero, h0 m]; simp [hy, hy']
      rw [e]
      have l1 := norm_evalTsum_sub_le_of_hasIntegralCoeffs (hδ.1 m).1 hzD hD0
      have l2 := norm_evalTsum_sub_le_of_hasIntegralCoeffs (hδ'.1 m).1 hzD hD0
      rw [sub_zero] at l1 l2
      exact (norm_sub_le_max _ _).trans (max_le (l1.trans hzn) (l2.trans hzn))
    have hev : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum y (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum y' (β m) := fun m => by
      rw [hy, hy', ← evalTsum_comp hδ hzD (hβb m), ← evalTsum_comp hδ' hzD (hβb m), hb m, hb' m]
    have := TranslateSubstitution.eq_of_evalTsum_eq_of_norm_sub_lt hB hjac hlamB hyD hyD' hclose hev
    intro m
    exact congrFun this m
  funext m
  set f := δ m - δ' m with hf
  have hfi : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f := hasIntegralCoeffs_sub (hδ.1 m).1 (hδ'.1 m).1
  let s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => coeff I f * π ^ I.degree
  have hsc : ∀ I, coeff I s = coeff I f * π ^ I.degree := fun I => rfl
  have hsb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs s := ⟨1, fun I => by
    rw [hsc, norm_mul, norm_pow, hπ]
    exact mul_le_one₀ (hfi I) (pow_nonneg hρ0.le _)
      (pow_le_one₀ hρ0.le ((min_le_right _ _).trans (by norm_num)))⟩
  have hs0 : s = 0 := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP hsb fun w hw => ?_
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun i => π * w i) := fun i => by
      rw [norm_mul, hπ]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hρ0.le (hw i).le)
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    have e : Desingularization.NonarchimedeanAnalysis.evalTsum w s = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => π * w i) f := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]; congr 1; funext I; rw [hsc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_const_mul]; ring
    rw [e, hf, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hzD ⟨1, (hδ.1 m).1⟩ ⟨1, (hδ'.1 m).1⟩, hpt w hw m, sub_self]
  have hf0 : f = 0 := by
    ext I
    have := congrArg (coeff I) hs0
    rw [hsc, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hπ0)
  exact sub_eq_zero.1 hf0

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
