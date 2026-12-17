import Desingularization.SemistableReduction.TaylorPolydiscs.TateAlgebraComposition
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_pderiv_le (k : Fin m) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => (norm_coeff_pderiv_le k f I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _)

lemma eval_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin m → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨i, hi⟩ : ∃ i, I i ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin m → P) I = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [zero_pow hi])
    rw [this, mul_zero]

variable [CompleteSpace P]

lemma coeff_single_one_comp_translate {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f)
    (k : Fin m) : coeff (Finsupp.single k 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) f) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k f) := by
  have hτ := coeffsNormLeOne_translate hb
  have := apply_eq_of_eq_on_mvPolynomial (σ := Fin m) (τ := Fin m)
    (fun f => C (coeff (Finsupp.single k 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) f))) (fun f => C (Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k f)))
    (fun f g hf hg => by
      try dsimp only
      rw [comp_add hτ hf hg, map_add, map_add])
    (fun f g hf hg => by
      try dsimp only
      rw [pderiv_eq_mvPowerSeries_pderiv, map_add, ← pderiv_eq_mvPowerSeries_pderiv, ← pderiv_eq_mvPowerSeries_pderiv, evalAt_add hb (isRestricted_pderiv k hf) (isRestricted_pderiv k hg),
        map_add])
    (fun p => by
      try dsimp only
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, coeff_single_one_aeval_translate, pderiv_eq_mvPowerSeries_pderiv, MvPowerSeries.pderiv_coe, evalAt_coe])
    (fun f hf J => by
      try dsimp only
      rw [coeff_C]; split_ifs
      · exact norm_coeff_comp_le_supNorm hτ (IsRestricted.isBounded hf) _
      · rw [norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    (fun f hf J => by
      try dsimp only
      rw [coeff_C]; split_ifs
      · exact (norm_eval_le_supNorm hb (IsRestricted.isBounded (isRestricted_pderiv k hf))).trans
          (supNorm_pderiv_le k (IsRestricted.isBounded hf))
      · rw [norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hf
  exact C_injective this

lemma comp_translate_neg_translate (b : Fin m → P) (l : Fin m) (hb : ∀ l, ‖b l‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate (-b)) (translate b l) = X l := by
  have hb' : ∀ l, ‖(-b) l‖ ≤ 1 := by simpa using hb
  rw [translate, comp_add (coeffsNormLeOne_translate hb') (isRestricted_C _) (isRestricted_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, translate]
  simp

lemma comp_translate_neg_comp_translate {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate (-b)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) f) = f := by
  have hb' : ∀ l, ‖(-b) l‖ ≤ 1 := by simpa using hb
  have hτ := coeffsNormLeOne_translate hb
  have hτ' := coeffsNormLeOne_translate hb'
  have hR : ∀ {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}, Desingularization.NonarchimedeanAnalysis.IsRestricted g → Desingularization.NonarchimedeanAnalysis.IsRestricted (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) g) :=
    fun hg => isRestricted_comp hτ (isRestricted_translate b) hg
  refine apply_eq_of_eq_on_mvPolynomial (σ := Fin m) (τ := Fin m) (fun f => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate (-b)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) f)) id
    ?_ (fun _ _ _ _ => rfl) ?_ ?_ ?_ hf
  · intro f g hf hg
    try dsimp only
    rw [comp_add hτ hf hg, comp_add hτ' (hR hf) (hR hg)]
  · intro p
    try dsimp only [id]
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]
    | add p q hp hq =>
      rw [MvPolynomial.coe_add, comp_add hτ (isRestricted_coe p) (isRestricted_coe q),
        comp_add hτ' (hR (isRestricted_coe p)) (hR (isRestricted_coe q)), hp, hq]
    | mul_X p l hp =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, comp_mul hτ (isRestricted_coe p) (isRestricted_X l),
        comp_mul hτ' (hR (isRestricted_coe p)) (hR (isRestricted_X l)), hp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, comp_translate_neg_translate b l hb]
  · intro f hf J
    exact (norm_coeff_comp_le_supNorm hτ' (IsRestricted.isBounded (hR hf)) J).trans
      (supNorm_comp_le hτ (IsRestricted.isBounded hf))
  · intro f hf J
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (IsRestricted.isBounded hf) J

lemma supNorm_comp_translate {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  have hb' : ∀ l, ‖(-b) l‖ ≤ 1 := by simpa using hb
  refine le_antisymm (supNorm_comp_le (coeffsNormLeOne_translate hb) (IsRestricted.isBounded hf)) ?_
  calc Desingularization.NonarchimedeanAnalysis.supNorm f = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate (-b)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) f)) := by rw [comp_translate_neg_comp_translate hb hf]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) f) :=
      supNorm_comp_le (coeffsNormLeOne_translate hb') (IsRestricted.isBounded (isRestricted_comp (coeffsNormLeOne_translate hb) (isRestricted_translate b) hf))

lemma norm_eval_eq_norm_constantCoeff_of_mul_eq_one {ψ φ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hψ : Desingularization.NonarchimedeanAnalysis.IsRestricted ψ) (hφ : Desingularization.NonarchimedeanAnalysis.IsRestricted φ) (h1 : ψ * φ = 1)
    {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b ψ‖ = ‖constantCoeff ψ‖ := by
  have key : ∀ a : Fin m → P, (∀ l, ‖a l‖ ≤ 1) → ‖Desingularization.NonarchimedeanAnalysis.evalTsum a ψ‖ = Desingularization.NonarchimedeanAnalysis.supNorm ψ := by
    intro a ha
    have e : Desingularization.NonarchimedeanAnalysis.evalTsum a ψ * Desingularization.NonarchimedeanAnalysis.evalTsum a φ = 1 := by
      rw [← evalAt_mul ha hψ hφ, h1, ← MvPolynomial.coe_one, evalAt_coe, map_one]
    have g : Desingularization.NonarchimedeanAnalysis.supNorm ψ * Desingularization.NonarchimedeanAnalysis.supNorm φ = 1 := by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul (IsRestricted.isBounded hψ) (IsRestricted.isBounded hφ), h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
    have n1 := norm_eval_le_supNorm ha (IsRestricted.isBounded hψ)
    have n2 := norm_eval_le_supNorm ha (IsRestricted.isBounded hφ)
    have ne : ‖Desingularization.NonarchimedeanAnalysis.evalTsum a ψ‖ * ‖Desingularization.NonarchimedeanAnalysis.evalTsum a φ‖ = 1 := by rw [← norm_mul, e, norm_one]
    have s0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg ψ
    have s1 := norm_nonneg (Desingularization.NonarchimedeanAnalysis.evalTsum a ψ)
    refine le_antisymm n1 ?_
    calc Desingularization.NonarchimedeanAnalysis.supNorm ψ = Desingularization.NonarchimedeanAnalysis.supNorm ψ * (‖Desingularization.NonarchimedeanAnalysis.evalTsum a ψ‖ * ‖Desingularization.NonarchimedeanAnalysis.evalTsum a φ‖) := by rw [ne, mul_one]
      _ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum a ψ‖ * (Desingularization.NonarchimedeanAnalysis.supNorm ψ * ‖Desingularization.NonarchimedeanAnalysis.evalTsum a φ‖) := by ring
      _ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum a ψ‖ * (Desingularization.NonarchimedeanAnalysis.supNorm ψ * Desingularization.NonarchimedeanAnalysis.supNorm φ) := by gcongr
      _ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum a ψ‖ := by rw [g, mul_one]
  rw [key b hb, ← eval_zero, key 0 (fun l => by simp)]

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {k L : Type u} [Field k] [Field L] [Algebra k L] [Algebra k P]

noncomputable def translateAlgHom (ex : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h)) (b : Fin m → P)
    (hb : ∀ l, ‖b l‖ ≤ 1) : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P where
  toFun h := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (ex h)
  map_one' := by rw [map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  map_mul' x y := by rw [map_mul, comp_mul (coeffsNormLeOne_translate hb) (hr x) (hr y)]
  map_zero' := by rw [map_zero, comp_zero]
  map_add' x y := by rw [map_add, comp_add (coeffsNormLeOne_translate hb) (hr x) (hr y)]
  commutes' c := by
    try dsimp only
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C]

lemma translateAlgHom_apply (ex : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h)) (b : Fin m → P)
    (hb : ∀ l, ‖b l‖ ≤ 1) (h : L) : translateAlgHom ex hr b hb h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (ex h) := rfl

noncomputable def evalAlgHom (ex : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h)) (b : Fin m → P)
    (hb : ∀ l, ‖b l‖ ≤ 1) : L →ₐ[k] P where
  toFun h := Desingularization.NonarchimedeanAnalysis.evalTsum b (ex h)
  map_one' := by rw [map_one, ← MvPolynomial.coe_one, evalAt_coe, map_one]
  map_mul' x y := by rw [map_mul, evalAt_mul hb (hr x) (hr y)]
  map_zero' := by rw [map_zero, ← MvPolynomial.coe_zero, evalAt_coe, map_zero]
  map_add' x y := by rw [map_add, evalAt_add hb (hr x) (hr y)]
  commutes' c := by
    try dsimp only
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, ← MvPolynomial.coe_C, evalAt_coe,
      MvPolynomial.eval_C]

lemma evalAlgHom_apply (ex : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h)) (b : Fin m → P)
    (hb : ∀ l, ‖b l‖ ≤ 1) (h : L) : evalAlgHom ex hr b hb h = Desingularization.NonarchimedeanAnalysis.evalTsum b (ex h) := rfl

end

end Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation
