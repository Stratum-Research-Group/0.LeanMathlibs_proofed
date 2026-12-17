import Desingularization.LogResolution.AdditivePolynomials.TranslationSubstitution
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist P] [IsUltrametricDist Q]
  {j : ℕ} (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

lemma continuous_isometry : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous

lemma hasBoundedCoeffs_map {σ : Type} {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hi]; exact hC I⟩

lemma supNorm_map {σ : Type} (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  congr 1
  funext I
  rw [coeff_map, hi]

lemma hasIntegralCoeffs_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map i f) := fun I => by
  rw [coeff_map, hi]
  exact hf I

omit hi in
lemma monomialEval_map {σ : Type} (x : σ → P) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => i (x m)) I = i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I) := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, map_finsuppProd, map_pow]

omit hi in
lemma monomialSubst_map (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => map i (τ m)) I = map i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, map_finsuppProd, map_pow]

variable [CompleteSpace P]

lemma evalTsum_map {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (x m)) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum x f) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hx hf).map_tsum i (continuous_isometry i hi)]
  congr 1
  funext I
  rw [coeff_map, monomialEval_map, map_mul]

lemma comp_map {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (τ m)) (map i f) = map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  obtain ⟨ρ, h0, h1, h⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  ext J
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp,
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst h h0 h1 hf J).map_tsum i (continuous_isometry i hi)]
  congr 1
  funext I
  rw [coeff_map, monomialSubst_map, coeff_map, map_mul]

omit hi [CompleteSpace P] in
lemma formalPartialDeriv_map (m : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (map i f) = map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f) := by
  ext K
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_map, coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_mul, map_natCast]

omit hi [CompleteSpace P] in
lemma jacobian_map (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => map i (τ a)) = map i (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [formalPartialDeriv_map]

omit [CompleteSpace P] in
lemma isPolydiscAutomorphism_map {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism fun m => map i (τ m) :=
  ⟨fun m => ⟨hasIntegralCoeffs_map i hi (hτ.1 m).1, by rw [constantCoeff_map, hi]; exact (hτ.1 m).2⟩,
    by rw [jacobian_map, constantCoeff_map, hi]; exact hτ.2⟩

omit [CompleteSpace P] in
lemma hasConstantNorm_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (map i f) :=
  ⟨by rw [constantCoeff_map]; exact fun h => hf.1 ((map_eq_zero_iff i i.injective).1 h),
    fun I => by rw [coeff_map, constantCoeff_map, hi, hi]; exact hf.2 I⟩

end

lemma norm_apply_of_trivialOnGraded {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  · have e : g x = x + (g x - x) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt (hg x hx)),
      max_eq_left (hg x hx).le]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem eq_of_evalTsum_eq_of_comp_eq {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (hδ' : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ') (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (β m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (β m))
    {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (heq : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (δ m) = Desingularization.NonarchimedeanAnalysis.evalTsum a (δ' m)) : δ = δ' := by
  have hR := isPolydiscAutomorphism_translateSubst ha
  have e : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) (δ' m) := by
    apply eq_of_constantCoeff_eq_of_comp_eq hβb hJ (isPolydiscAutomorphism_comp hR hδ) (isPolydiscAutomorphism_comp hR hδ')
    · intro m
      rw [constantCoeff_comp_translateSubst ha (hδ.1 m).1.hasBoundedCoeffs, constantCoeff_comp_translateSubst ha (hδ'.1 m).1.hasBoundedCoeffs, heq]
    · intro m
      rw [← comp_comp_of_hasBoundedCoeffs hR hδ (hβb m), ← comp_comp_of_hasBoundedCoeffs hR hδ' (hβb m), hβ]
  funext m
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_translateSubst_neg ha (hδ.1 m).1.hasBoundedCoeffs, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_translateSubst_neg ha (hδ'.1 m).1.hasBoundedCoeffs]
  exact congrArg _ (congr_fun e m)

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
