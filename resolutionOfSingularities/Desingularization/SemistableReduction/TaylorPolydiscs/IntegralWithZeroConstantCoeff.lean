import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointWitnessDefs
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierFibers

variable {j : ℕ}

def IntegralWithZeroConstantCoeff {E : Type u} [NormedField E] (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) : Prop :=
  ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (W m) ∧ constantCoeff (W m) = 0

section
variable {E H : Type u} [NormedField E] [NormedField H] (ι : E →+* H)

lemma isInt_map (hι : IsIsometric ι) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map ι f) := fun I => by
  rw [coeff_map, hι]; exact hf I

lemma isBdd_map (hι : IsIsometric ι) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hι]; exact hC I⟩

lemma integralWithZeroConstantCoeff_map (hι : IsIsometric ι) {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IntegralWithZeroConstantCoeff W) : IntegralWithZeroConstantCoeff fun m => map ι (W m) := fun m =>
  ⟨isInt_map ι hι (hW m).1, by rw [constantCoeff_map, (hW m).2, map_zero]⟩

lemma IntegralWithZeroConstantCoeff.admissible {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hW : IntegralWithZeroConstantCoeff W) {ρ : ℝ} (hρ : 0 ≤ ρ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ W := fun m =>
  ⟨(hW m).1, by rw [(hW m).2, norm_zero]; exact hρ⟩

lemma IntegralWithZeroConstantCoeff.hasSubst {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IntegralWithZeroConstantCoeff W) : HasSubst W :=
  hasSubst_of_constantCoeff_zero fun m => (hW m).2

end

section
variable {E H : Type u} [NormedField E] [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  (ι : E →+* H)

lemma subst_eq_cmp {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hW : IntegralWithZeroConstantCoeff W) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) : subst W F = Desingularization.NonarchimedeanAnalysis.Polydisc.comp W F :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hW m).2) F).symm

theorem evalAt_map_subst (hι : IsIsometric ι) {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IntegralWithZeroConstantCoeff W) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) :
    Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (subst W F)) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m))) (map ι F) := by
  obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le he
  rw [map_subst hW.hasSubst, subst_eq_cmp (integralWithZeroConstantCoeff_map ι hι hW)]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp ((integralWithZeroConstantCoeff_map ι hι hW).admissible h0) h0 h1 hρ (isBdd_map ι hι hF)

lemma norm_evalAt_le {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hW : IntegralWithZeroConstantCoeff W) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {e : Fin j → H} (he : ∀ m, ‖e m‖ ≤ ρ) (m : Fin j) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (W m)‖ ≤ ρ :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le (hW.admissible h0) h0 h1 he m

lemma inOpenPolydisc_evalAt {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hW : IntegralWithZeroConstantCoeff W) {e : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (W m) := by
  obtain ⟨ρ, h0, h1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le he
  exact fun m => (norm_evalAt_le hW h0 h1.le hρ m).trans_lt h1

lemma norm_evalAt_sub_constantCoeff_le {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} {A : ℝ} (hA : 0 ≤ A) (hF : ∀ I, ‖coeff I F‖ ≤ A) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) {e : Fin j → H} (he : ∀ m, ‖e m‖ ≤ ρ) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum e F - constantCoeff F‖ ≤ A * ρ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := ⟨A, hF⟩
  have he' : ∀ m, ‖e m‖ < 1 := fun m => (he m).trans_lt h1
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C e (constantCoeff F), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub he' hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)]
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ A 1 (F - C (constantCoeff F)) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_of_hasOrderAtLeast (fun I => ?_) (fun J hJ => ?_) h0
    · rw [map_sub, coeff_C]
      split_ifs with hI
      · subst hI; simp [hA]
      · simpa using hF I
    · rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
      subst hJ; simp
  simpa [pow_one] using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow h0 h1.le he hA hfil

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma norm_pow_sub_pow_le {x y : H} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x‖ * ‖x ^ n - y ^ n‖ ≤ 1 * ‖x - y‖ :=
            mul_le_mul hx ih (norm_nonneg _) zero_le_one
        _ = ‖x - y‖ := one_mul _
    · rw [norm_mul, norm_pow]
      calc ‖x - y‖ * ‖y‖ ^ n ≤ ‖x - y‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hy) (norm_nonneg _)
        _ = ‖x - y‖ := mul_one _

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → H} {d : ℝ} (hd : 0 ≤ d)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ d) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : a i * ∏ x ∈ s, a x - b i * ∏ x ∈ s, b x =
        a i * (∏ x ∈ s, a x - ∏ x ∈ s, b x) + (a i - b i) * ∏ x ∈ s, b x := by ring
    rw [e]
    have hB : ‖∏ x ∈ s, b x‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x _ => hb x
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖a i‖ * _ ≤ 1 * d := mul_le_mul (ha i) ih (norm_nonneg _) zero_le_one
        _ = d := one_mul _
    · rw [norm_mul]
      calc ‖a i - b i‖ * _ ≤ d * 1 := mul_le_mul (hab i) hB (norm_nonneg _) hd
        _ = d := mul_one _

lemma norm_mono_sub_mono_le {e e' : Fin j → H} (he : ∀ m, ‖e m‖ ≤ 1) (he' : ∀ m, ‖e' m‖ ≤ 1) {d : ℝ}
    (hd : 0 ≤ d) (hee : ∀ m, ‖e m - e' m‖ ≤ d) (I : Fin j →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e' I‖ ≤ d := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  refine norm_prod_sub_prod_le _ hd (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (he i)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (he' i)
  · exact (norm_pow_sub_pow_le (he i) (he' i) _).trans (hee i)

variable [CompleteSpace H]

theorem norm_evalAt_sub_evalAt_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) {e e' : Fin j → H} (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (he' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e') {d : ℝ} (hd : 0 ≤ d) (hee : ∀ m, ‖e m - e' m‖ ≤ d) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum e f - Desingularization.NonarchimedeanAnalysis.evalTsum e' f‖ ≤ d := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval he hb).tsum_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval he' hb)]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hd fun I => ?_
  rw [← mul_sub, norm_mul]
  calc ‖coeff I f‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e' I‖ ≤ 1 * d :=
        mul_le_mul (hf I) (norm_mono_sub_mono_le (fun m => (he m).le) (fun m => (he' m).le) hd hee I)
          (norm_nonneg _) zero_le_one
    _ = d := one_mul _

end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma prod_const_pow_eq_pow_degree (c : H) (I : Fin j →₀ ℕ) : (I.prod fun _ e => c ^ e) = c ^ I.degree := by
  rw [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

lemma mono_const_mul (c : H) (y : Fin j → H) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => c * y m) I = c ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [← prod_const_pow_eq_pow_degree c I, ← Finsupp.prod_mul]
  simp only [mul_pow]

lemma coeff_rescale_const (c : H) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) (I : Fin j →₀ ℕ) :
    coeff I (rescale (fun _ => c) G) = c ^ I.degree * coeff I G := by
  rw [coeff_rescale, prod_const_pow_eq_pow_degree]

lemma evalAt_const_mul_eq_evalAt_rescale (c : H) (y : Fin j → H) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => c * y m) G = Desingularization.NonarchimedeanAnalysis.evalTsum y (rescale (fun _ => c) G) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I
  rw [coeff_rescale_const, mono_const_mul]; ring

lemma rescale_subst (c : H) {s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hs : ∀ m, constantCoeff (s m) = 0) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H) :
    rescale (fun _ => c) (subst s F) = subst (fun m => rescale (fun _ => c) (s m)) F := by
  rw [rescale_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hs)
    (HasSubst.smul_X _)]
  congr 1; funext m; rw [rescale_eq_subst]

variable [CompleteSpace H]

theorem evalAt_subst_of_norm_coeff_mul_pow_le {s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hs0 : ∀ m, constantCoeff (s m) = 0) {γ l : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hsb : ∀ m I, ‖coeff I (s m)‖ * γ ^ (2 * I.degree) ≤ γ)
    (hl0 : 0 ≤ l) (hl : l < γ ^ 2) {c : H} (hc : ‖c‖ = γ ^ 2) {x : Fin j → H}
    (hx : ∀ m, ‖x m‖ ≤ l) :
    (∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (s m)‖ ≤ l / γ) ∧
    ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.evalTsum x (subst s F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (s m)) F := by
  have hg2 : 0 < γ ^ 2 := by positivity
  have hc0 : c ≠ 0 := by rw [← norm_ne_zero_iff, hc]; exact hg2.ne'
  set ρ := l / γ ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hl0 hg2.le
  have hρ1 : ρ < 1 := (div_lt_one hg2).2 hl
  set y : Fin j → H := fun m => c⁻¹ * x m with hy
  have hxy : x = fun m => c * y m := by funext m; simp [hy, hc0]
  have hyb : ∀ m, ‖y m‖ ≤ ρ := fun m => by
    rw [hy, norm_mul, norm_inv, hc, hρ, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hx m) (inv_nonneg.2 hg2.le)
  set s' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H := fun m => rescale (fun _ => c) (s m) with hs'
  have hcs : ∀ m I, ‖coeff I (s' m)‖ ≤ γ := fun m I => by
    rw [hs', coeff_rescale_const, norm_mul, norm_pow, hc, ← pow_mul, mul_comm]
    exact hsb m I
  have hs'0 : ∀ m, constantCoeff (s' m) = 0 := fun m => by
    rw [← coeff_zero_eq_constantCoeff_apply, hs', coeff_rescale_const,
      coeff_zero_eq_constantCoeff_apply, hs0, mul_zero]
  have hA : IntegralWithZeroConstantCoeff s' := fun m => ⟨fun I => (hcs m I).trans hγ1, hs'0 m⟩
  have hev : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (s m) = Desingularization.NonarchimedeanAnalysis.evalTsum y (s' m) := fun m => by rw [hxy, evalAt_const_mul_eq_evalAt_rescale]
  refine ⟨fun m => ?_, fun F hF => ?_⟩
  · rw [hev]
    have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ γ 1 (s' m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_of_hasOrderAtLeast (hcs m) (fun J hJ => by
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
      subst hJ; rw [coeff_zero_eq_constantCoeff_apply, hs'0]) hρ0
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hyb hγ0.le hfil
    calc _ ≤ γ * ρ ^ 1 := this
      _ = l / γ := by rw [pow_one, hρ]; field_simp
  · rw [hxy, evalAt_const_mul_eq_evalAt_rescale, rescale_subst c hs0, ← hxy, subst_eq_cmp hA]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (hA.admissible hρ0) hρ0 hρ1 hyb hF]
    congr 1; funext m; rw [hev]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierFibers
