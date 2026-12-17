import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Recentering
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist P] [IsUltrametricDist Q]
  {j : ℕ} (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

lemma continuous_coord : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous

lemma hasBoundedCoeffs_map {σ : Type} {f : MvPowerSeries σ P} (hf : IsBounded f) : IsBounded (map i f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hi]; exact hC I⟩

lemma supNorm_map {σ : Type} (f : MvPowerSeries σ P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (map i f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
  congr 1
  funext I
  rw [coeff_map, hi]

lemma isIntegral_map {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map i f) := fun I => by
  rw [coeff_map, hi]
  exact hf I

omit hi in
lemma monomial_map {σ : Type} (x : σ → P) (I : σ →₀ ℕ) :
    SeriesComposition.monomial (fun m => i (x m)) I = i (SeriesComposition.monomial x I) := by
  simp only [SeriesComposition.monomial, map_finsuppProd, map_pow]

omit hi in
lemma monomialSupport_map (τ : Fin j → series j P) (I : Fin j →₀ ℕ) :
    SeriesComposition.monomialSet (fun m => map i (τ m)) I = map i (SeriesComposition.monomialSet τ I) := by
  simp only [SeriesComposition.monomialSet, map_finsuppProd, map_pow]

variable [CompleteSpace P]

lemma evalAt_map {x : Fin j → P} (hx : IsInDomain x) {f : series j P} (hf : IsBounded f) :
    evalAt (fun m => i (x m)) (map i f) = i (evalAt x f) := by
  rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum, (SeriesComposition.summable_eval hx hf).map_tsum i (continuous_coord i hi)]
  congr 1
  funext I
  rw [coeff_map, monomial_map, map_mul]

lemma comp_map {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {f : series j P} (hf : IsBounded f) :
    comparison (fun m => map i (τ m)) (map i f) = map i (comparison τ f) := by
  obtain ⟨ρ, h0, h1, h⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hτ
  ext J
  rw [coeff_map, SeriesComposition.coeff_comp, SeriesComposition.coeff_comp,
    (SeriesComposition.summable_comp h h0 h1 hf J).map_tsum i (continuous_coord i hi)]
  congr 1
  funext I
  rw [coeff_map, monomialSupport_map, coeff_map, map_mul]

omit hi [CompleteSpace P] in
lemma partialDeriv_map (m : Fin j) (f : series j P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (map i f) = map i (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m f) := by
  ext K
  rw [SeriesComposition.coeff_pderiv, coeff_map, coeff_map, SeriesComposition.coeff_pderiv, map_mul, map_natCast]

omit hi [CompleteSpace P] in
lemma jacobian_map (τ : Fin j → series j P) : jacobian (fun a => map i (τ a)) = map i (jacobian τ) := by
  unfold jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [partialDeriv_map]

omit [CompleteSpace P] in
lemma isAutomorphism_map {τ : Fin j → series j P} (hτ : IsAutomorphism τ) : IsAutomorphism fun m => map i (τ m) :=
  ⟨fun m => ⟨isIntegral_map i hi (hτ.1 m).1, by rw [constantCoeff_map, hi]; exact (hτ.1 m).2⟩,
    by rw [jacobian_map, constantCoeff_map, hi]; exact hτ.2⟩

omit [CompleteSpace P] in
lemma constantNorm_map {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (map i f) :=
  ⟨by rw [constantCoeff_map]; exact fun h => hf.1 ((map_eq_zero_iff i i.injective).1 h),
    fun I => by rw [coeff_map, constantCoeff_map, hi, hi]; exact hf.2 I⟩

end

lemma mem_group_of_iso {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {g : P ≃ₐ[k] P} (hg : MemValueGroup g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · have e : g x = x + (g x - x) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt (hg x hx)),
      max_eq_left (hg x hx).le]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem automorphism_unique {β : Fin j → series j P} (hβb : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β))
    {δ δ' : Fin j → series j P} (hδ : IsAutomorphism δ) (hδ' : IsAutomorphism δ') (hβ : ∀ m, comparison δ (β m) = comparison δ' (β m))
    {a : Fin j → P} (ha : IsInDomain a) (heq : ∀ m, evalAt a (δ m) = evalAt a (δ' m)) : δ = δ' := by
  have hR := isAutomorphism_recenter ha
  have e : (fun m => comparison (SeriesComposition.recenter a) (δ m)) = fun m => comparison (SeriesComposition.recenter a) (δ' m) := by
    apply automorphism_unique_at_zero hβb hJ (isAutomorphism_comp hR hδ) (isAutomorphism_comp hR hδ')
    · intro m
      rw [constantTerm_comp_recenter ha (hδ.1 m).1.isBounded, constantTerm_comp_recenter ha (hδ'.1 m).1.isBounded, heq]
    · intro m
      rw [← comp_comp hR hδ (hβb m), ← comp_comp hR hδ' (hβb m), hβ]
  funext m
  rw [← SeriesComposition.comp_recenter_neg ha (hδ.1 m).1.isBounded, ← SeriesComposition.comp_recenter_neg ha (hδ'.1 m).1.isBounded]
  exact congrArg _ (congr_fun e m)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
