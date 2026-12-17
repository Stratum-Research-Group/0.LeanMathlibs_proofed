import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BoundedSeriesJacobian
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsAdmissible (τ : Fin j → series j P) : Prop := ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m) ∧ ‖constantCoeff (τ m)‖ < 1

noncomputable def comp (τ σ : Fin j → series j P) : Fin j → series j P := fun m => comparison τ (σ m)

noncomputable def point (τ : Fin j → series j P) (a : Fin j → P) : Fin j → P := fun m => evalAt a (τ m)

noncomputable def id : Fin j → series j P := fun m => X m

lemma isBounded_of_isIntegral {f : series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, h⟩

lemma supNorm_le_one {f : series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : supNorm f ≤ 1 := supNorm_le zero_le_one h

lemma isIntegral_of_supNorm_le {f : series j P} (hf : IsBounded f) (h : supNorm f ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f :=
  fun I => (norm_coeff_le_supNorm hf I).trans h

lemma exists_admissible_rep {τ σ : Fin j → series j P} {a : Fin j → P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) (ha : IsInDomain a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ τ ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ σ ∧ ∀ m, ‖a m‖ ≤ ρ := by
  let b : Fin j ⊕ (Fin j ⊕ Fin j) → P :=
    Sum.elim (fun m => constantCoeff (τ m)) (Sum.elim (fun m => constantCoeff (σ m)) a)
  have hb : ∀ x, ‖b x‖ < 1 := by
    rintro (m | m | m)
    · exact (hτ m).2
    · exact (hσ m).2
    · exact ha m
  obtain ⟨ρ, h0, h1, h⟩ := exists_radius hb
  exact ⟨ρ, h0, h1, fun m => ⟨(hτ m).1, h (Sum.inl m)⟩, fun m => ⟨(hσ m).1, h (Sum.inr (Sum.inl m))⟩,
    fun m => h (Sum.inr (Sum.inr m))⟩

lemma zero_mem_disk : IsInDomain (0 : Fin j → P) := fun m => by simp

lemma admissible_of_isAdmissible {ρ : ℝ} {τ : Fin j → series j P} (h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ τ) (hρ : ρ < 1) : IsAdmissible τ :=
  fun m => ⟨(h m).1, lt_of_le_of_lt (h m).2 hρ⟩

lemma admissible_of_isAutomorphism {τ : Fin j → series j P} (h : IsAutomorphism τ) : IsAdmissible τ := h.1

lemma isIntegral_X (l : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X l : series j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma admissible_id : IsAdmissible (id : Fin j → series j P) := fun m => ⟨isIntegral_X m, by simp [id]⟩

lemma comp_id (τ : Fin j → series j P) : comp τ id = τ := by
  funext m; exact comp_X τ m

lemma id_comp (τ : Fin j → series j P) : comp id τ = τ := by
  funext m; exact comp_X_eq_self (τ m)

lemma eval_zero_point (f : series j P) : evalAt (0 : Fin j → P) f = constantCoeff f := by
  classical
  rw [eval_eq_tsum, tsum_eq_single 0]
  · simp [monomial_zero]
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, Finset.prod_eq_zero hm, mul_zero]
    simp only [Pi.zero_apply]
    exact zero_pow (Finsupp.mem_support_iff.1 hm)

lemma point_zero (τ : Fin j → series j P) : point τ 0 = fun m => constantCoeff (τ m) := by
  funext m; exact eval_zero_point _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma admissible_comp {τ σ : Fin j → series j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) : IsAdmissible (comp τ σ) := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_admissible_rep hτ hσ (zero_mem_disk (P := P))
  exact admissible_of_isAdmissible (isAdmissible_comp hτ' hσ' h0 h1.le) h1

lemma isBounded_comp {τ : Fin j → series j P} (hτ : IsAdmissible τ) {f : series j P} (hf : IsBounded f) : IsBounded (comparison τ f) := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_admissible_rep hτ hτ (zero_mem_disk (P := P))
  exact hasBoundedCoeffs_comp hτ' h0 h1.le hf

lemma supNorm_comp_le {τ : Fin j → series j P} (hτ : IsAdmissible τ) {f : series j P} (hf : IsBounded f) :
    supNorm (comparison τ f) ≤ supNorm f := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_admissible_rep hτ hτ (zero_mem_disk (P := P))
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_comp_le hτ' h0 h1.le hf

lemma isIntegral_comp {τ : Fin j → series j P} (hτ : IsAdmissible τ) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (comparison τ f) :=
  isIntegral_of_supNorm_le (isBounded_comp hτ (isBounded_of_isIntegral hf))
    ((supNorm_comp_le hτ (isBounded_of_isIntegral hf)).trans (supNorm_le_one hf))

lemma comp_comp {τ σ : Fin j → series j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) {f : series j P} (hf : IsBounded f) :
    comparison τ (comparison σ f) = comparison (comp τ σ) f := by
  obtain ⟨ρ, h0, h1, hτ', hσ', -⟩ := exists_admissible_rep hτ hσ (zero_mem_disk (P := P))
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_comp hτ' hσ' h0 h1 hf

lemma comp_assoc {τ σ δ : Fin j → series j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) (hδ : IsAdmissible δ) :
    comp τ (comp σ δ) = comp (comp τ σ) δ := by
  funext m; exact comp_comp hτ hσ (isBounded_of_isIntegral (hδ m).1)

lemma mem_disk_point {τ : Fin j → series j P} (hτ : IsAdmissible τ) {a : Fin j → P} (ha : IsInDomain a) : IsInDomain (point τ a) := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_admissible_rep hτ hτ ha
  exact fun m => lt_of_le_of_lt (norm_evalAt_le hτ' h0 h1.le hρ m) h1

lemma eval_comp {τ : Fin j → series j P} (hτ : IsAdmissible τ) {a : Fin j → P} (ha : IsInDomain a) {f : series j P}
    (hf : IsBounded f) : evalAt a (comparison τ f) = evalAt (point τ a) f := by
  obtain ⟨ρ, h0, h1, hτ', -, hρ⟩ := exists_admissible_rep hτ hτ ha
  exact evalAt_comp hτ' h0 h1 hρ hf

lemma point_comp {τ σ : Fin j → series j P} (hτ : IsAdmissible τ) (hσ : IsAdmissible σ) {a : Fin j → P} (ha : IsInDomain a) :
    point (comp τ σ) a = point σ (point τ a) := by
  funext m; exact eval_comp hτ ha (isBounded_of_isIntegral (hσ m).1)

lemma constantCoeff_comp {τ : Fin j → series j P} (hτ : IsAdmissible τ) {f : series j P} (hf : IsBounded f) :
    constantCoeff (comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← eval_zero_point, eval_comp hτ zero_mem_disk hf, point_zero]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
variable (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖)
include hg

lemma continuous_series : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous

lemma series_symm : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
  conv_rhs => rw [← g.apply_symm_apply x]
  rw [hg]

lemma series_eq_tsum {ι : Type*} (f : ι → P) : g (∑' i, f i) = ∑' i, g (f i) :=
  Function.LeftInverse.map_tsum (g := (g : P →+* P)) f (continuous_series g hg) (continuous_series g.symm (series_symm g hg))
    (fun x => g.symm_apply_apply x)

omit hg in
lemma coeff_map_series (f : series j P) (I : Fin j →₀ ℕ) : coeff I (map (g : P →+* P) f) = g (coeff I f) :=
  coeff_map _ _ _

lemma isIntegral_map {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map (g : P →+* P) f) := fun I => by
  rw [coeff_map_series, hg]; exact hf I

lemma isBounded_map {f : series j P} (hf : IsBounded f) : IsBounded (map (g : P →+* P) f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_map_series, hg]; exact hC I⟩

omit hg in
lemma map_symm_map (f : series j P) : map (g.symm : P →+* P) (map (g : P →+* P) f) = f := by
  ext I; simp

omit hg in
lemma map_map_symm (f : series j P) : map (g : P →+* P) (map (g.symm : P →+* P) f) = f := by
  ext I; simp

omit hg in
lemma strictMono_map (τ : Fin j → series j P) (I : Fin j →₀ ℕ) :
    monomialSet (fun m => map (g : P →+* P) (τ m)) I = map (g : P →+* P) (monomialSet τ I) := by
  simp [monomialSet, Finsupp.prod, map_prod, map_pow]

omit hg in
lemma monotone_map (a : Fin j → P) (I : Fin j →₀ ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => g (a m)) I = g (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I) := by
  simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]

lemma map_comp (τ : Fin j → series j P) (f : series j P) :
    map (g : P →+* P) (comparison τ f) = comparison (fun m => map (g : P →+* P) (τ m)) (map (g : P →+* P) f) := by
  ext J
  rw [coeff_map_series, coeff_comp, coeff_comp, series_eq_tsum g hg]
  congr 1; funext I
  rw [map_mul, strictMono_map, coeff_map_series, coeff_map_series]

lemma eval_map (a : Fin j → P) (f : series j P) :
    evalAt (fun m => g (a m)) (map (g : P →+* P) f) = g (evalAt a f) := by
  rw [eval_eq_tsum, eval_eq_tsum, series_eq_tsum g hg]
  congr 1; funext I
  rw [map_mul, monotone_map, coeff_map_series]

lemma mem_disk_map {a : Fin j → P} (ha : IsInDomain a) : IsInDomain (fun m => g (a m)) := fun m => by
  rw [hg]; exact ha m

lemma admissible_map {τ : Fin j → series j P} (hτ : IsAdmissible τ) : IsAdmissible (fun m => map (g : P →+* P) (τ m)) := fun m =>
  ⟨isIntegral_map g hg (hτ m).1, by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map_series, hg,
    coeff_zero_eq_constantCoeff_apply]; exact (hτ m).2⟩

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ConstantDisplacement
