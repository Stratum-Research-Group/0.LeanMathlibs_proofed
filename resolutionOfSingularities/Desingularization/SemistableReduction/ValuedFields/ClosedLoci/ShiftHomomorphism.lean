import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RestrictedComposition
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supNorm_partialDeriv_le (k : Fin m) {f : GlobalFrames.series m P} (hf : IsBounded f) : supNorm (pairing k f) ≤ supNorm f :=
  supNorm_le (supNorm_nonneg _) fun I => (norm_coeff_partialDeriv_le k f I).trans (norm_coeff_le_supNorm hf _)

lemma evalAt_zero (f : GlobalFrames.series m P) : evalAt (0 : Fin m → P) f = constantCoeff f := by
  classical
  rw [eval_eq_tsum, tsum_eq_single 0]
  · simp [monomial_zero]
  · intro I hI
    obtain ⟨i, hi⟩ : ∃ i, I i ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : Fin m → P) I = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [zero_pow hi])
    rw [this, mul_zero]

variable [CompleteSpace P]

lemma coeff_one_comp_shift {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : GlobalFrames.series m P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f)
    (k : Fin m) : coeff (Finsupp.single k 1) (GlobalFrames.comparison (shift b) f) = evalAt b (pairing k f) := by
  have hτ := hasIntegralCoeffs_shift hb
  have := eq_of_dense (σ := Fin m) (τ := Fin m)
    (fun f => C (coeff (Finsupp.single k 1) (GlobalFrames.comparison (shift b) f))) (fun f => C (evalAt b (pairing k f)))
    (fun f g hf hg => by
      try dsimp only
      rw [comp_add hτ hf hg, map_add, map_add])
    (fun f g hf hg => by
      try dsimp only
      rw [partialDeriv_eq, map_add, ← partialDeriv_eq, ← partialDeriv_eq, evalAt_add hb (isRestricted_partialDeriv k hf) (isRestricted_partialDeriv k hg), map_add])
    (fun p => by
      try dsimp only
      rw [comp_coe, coeff_one_aeval_shift, partialDeriv_eq, MvPowerSeries.pderiv_coe, evalAt_coe])
    (fun f hf J => by
      try dsimp only
      rw [coeff_C]; split_ifs
      · exact norm_coeff_comp_le hτ (IsRestricted.hasBoundedCoeffs hf) _
      · rw [norm_zero]; exact supNorm_nonneg _)
    (fun f hf J => by
      try dsimp only
      rw [coeff_C]; split_ifs
      · exact (norm_evalAt_le hb (IsRestricted.hasBoundedCoeffs (isRestricted_partialDeriv k hf))).trans
          (supNorm_partialDeriv_le k (IsRestricted.hasBoundedCoeffs hf))
      · rw [norm_zero]; exact supNorm_nonneg _) hf
  exact C_injective this

lemma comp_shift_shift (b : Fin m → P) (l : Fin m) (hb : ∀ l, ‖b l‖ ≤ 1) :
    GlobalFrames.comparison (shift (-b)) (shift b l) = X l := by
  have hb' : ∀ l, ‖(-b) l‖ ≤ 1 := by simpa using hb
  rw [shift, comp_add (hasIntegralCoeffs_shift hb') (isRestricted_C _) (isRestricted_X _), comp_C, comp_X, shift]
  simp

lemma comp_shift_neg {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : GlobalFrames.series m P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    GlobalFrames.comparison (shift (-b)) (GlobalFrames.comparison (shift b) f) = f := by
  have hb' : ∀ l, ‖(-b) l‖ ≤ 1 := by simpa using hb
  have hτ := hasIntegralCoeffs_shift hb
  have hτ' := hasIntegralCoeffs_shift hb'
  have hR : ∀ {g : GlobalFrames.series m P}, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (GlobalFrames.comparison (shift b) g) :=
    fun hg => isRestricted_comp hτ (isRestricted_shift b) hg
  refine eq_of_dense (σ := Fin m) (τ := Fin m) (fun f => GlobalFrames.comparison (shift (-b)) (GlobalFrames.comparison (shift b) f)) id
    ?_ (fun _ _ _ _ => rfl) ?_ ?_ ?_ hf
  · intro f g hf hg
    try dsimp only
    rw [comp_add hτ hf hg, comp_add hτ' (hR hf) (hR hg)]
  · intro p
    try dsimp only [id]
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, comp_C, comp_C]
    | add p q hp hq =>
      rw [MvPolynomial.coe_add, comp_add hτ (isRestricted_coe p) (isRestricted_coe q),
        comp_add hτ' (hR (isRestricted_coe p)) (hR (isRestricted_coe q)), hp, hq]
    | mul_X p l hp =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, comp_mul hτ (isRestricted_coe p) (isRestricted_X l),
        comp_mul hτ' (hR (isRestricted_coe p)) (hR (isRestricted_X l)), hp, comp_X, comp_shift_shift b l hb]
  · intro f hf J
    exact (norm_coeff_comp_le hτ' (IsRestricted.hasBoundedCoeffs (hR hf)) J).trans (supNorm_comp_le hτ (IsRestricted.hasBoundedCoeffs hf))
  · intro f hf J
    exact norm_coeff_le_supNorm (IsRestricted.hasBoundedCoeffs hf) J

lemma supNorm_comp_shift {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {f : GlobalFrames.series m P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    supNorm (GlobalFrames.comparison (shift b) f) = supNorm f := by
  have hb' : ∀ l, ‖(-b) l‖ ≤ 1 := by simpa using hb
  refine le_antisymm (supNorm_comp_le (hasIntegralCoeffs_shift hb) (IsRestricted.hasBoundedCoeffs hf)) ?_
  calc supNorm f = supNorm (GlobalFrames.comparison (shift (-b)) (GlobalFrames.comparison (shift b) f)) := by rw [comp_shift_neg hb hf]
    _ ≤ supNorm (GlobalFrames.comparison (shift b) f) :=
      supNorm_comp_le (hasIntegralCoeffs_shift hb') (IsRestricted.hasBoundedCoeffs (isRestricted_comp (hasIntegralCoeffs_shift hb) (isRestricted_shift b) hf))

lemma norm_evalAt_unit {ψ φ : GlobalFrames.series m P} (hψ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted ψ) (hφ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted φ) (h1 : ψ * φ = 1)
    {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) : ‖evalAt b ψ‖ = ‖constantCoeff ψ‖ := by
  have key : ∀ a : Fin m → P, (∀ l, ‖a l‖ ≤ 1) → ‖evalAt a ψ‖ = supNorm ψ := by
    intro a ha
    have e : evalAt a ψ * evalAt a φ = 1 := by
      rw [← evalAt_mul ha hψ hφ, h1, ← MvPolynomial.coe_one, evalAt_coe, map_one]
    have g : supNorm ψ * supNorm φ = 1 := by
      rw [← supNorm_mul (IsRestricted.hasBoundedCoeffs hψ) (IsRestricted.hasBoundedCoeffs hφ), h1, supNorm_one]
    have n1 := norm_evalAt_le ha (IsRestricted.hasBoundedCoeffs hψ)
    have n2 := norm_evalAt_le ha (IsRestricted.hasBoundedCoeffs hφ)
    have ne : ‖evalAt a ψ‖ * ‖evalAt a φ‖ = 1 := by rw [← norm_mul, e, norm_one]
    have s0 := supNorm_nonneg ψ
    have s1 := norm_nonneg (evalAt a ψ)
    refine le_antisymm n1 ?_
    calc supNorm ψ = supNorm ψ * (‖evalAt a ψ‖ * ‖evalAt a φ‖) := by rw [ne, mul_one]
      _ = ‖evalAt a ψ‖ * (supNorm ψ * ‖evalAt a φ‖) := by ring
      _ ≤ ‖evalAt a ψ‖ * (supNorm ψ * supNorm φ) := by gcongr
      _ = ‖evalAt a ψ‖ := by rw [g, mul_one]
  rw [key b hb, ← evalAt_zero, key 0 (fun l => by simp)]

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {k L : Type u} [Field k] [Field L] [Algebra k L] [Algebra k P]

noncomputable def shiftHom (ex : L →ₐ[k] GlobalFrames.series m P) (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h)) (b : Fin m → P)
    (hb : ∀ l, ‖b l‖ ≤ 1) : L →ₐ[k] GlobalFrames.series m P where
  toFun h := GlobalFrames.comparison (shift b) (ex h)
  map_one' := by rw [map_one, comp_one]
  map_mul' x y := by rw [map_mul, comp_mul (hasIntegralCoeffs_shift hb) (hr x) (hr y)]
  map_zero' := by rw [map_zero, comp_zero]
  map_add' x y := by rw [map_add, comp_add (hasIntegralCoeffs_shift hb) (hr x) (hr y)]
  commutes' c := by
    try dsimp only
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, comp_C]

lemma shiftHom_apply (ex : L →ₐ[k] GlobalFrames.series m P) (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h)) (b : Fin m → P)
    (hb : ∀ l, ‖b l‖ ≤ 1) (h : L) : shiftHom ex hr b hb h = GlobalFrames.comparison (shift b) (ex h) := rfl

noncomputable def evalHom (ex : L →ₐ[k] GlobalFrames.series m P) (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h)) (b : Fin m → P)
    (hb : ∀ l, ‖b l‖ ≤ 1) : L →ₐ[k] P where
  toFun h := evalAt b (ex h)
  map_one' := by rw [map_one, ← MvPolynomial.coe_one, evalAt_coe, map_one]
  map_mul' x y := by rw [map_mul, evalAt_mul hb (hr x) (hr y)]
  map_zero' := by rw [map_zero, ← MvPolynomial.coe_zero, evalAt_coe, map_zero]
  map_add' x y := by rw [map_add, evalAt_add hb (hr x) (hr y)]
  commutes' c := by
    try dsimp only
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, ← MvPolynomial.coe_C, evalAt_coe,
      MvPolynomial.eval_C]

lemma evalHom_apply (ex : L →ₐ[k] GlobalFrames.series m P) (hr : ∀ h, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (ex h)) (b : Fin m → P)
    (hb : ∀ l, ‖b l‖ ≤ 1) (h : L) : evalHom ex hr b hb h = evalAt b (ex h) := rfl

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints
