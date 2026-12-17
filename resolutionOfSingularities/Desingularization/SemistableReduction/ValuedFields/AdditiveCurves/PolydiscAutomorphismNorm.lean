import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UnitPolydiscMaps
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def eval (τ : Fin j → series j P) (a : Fin j → P) : Fin j → P := fun m => evalAt a (τ m)

lemma automorphism_norm_le {τ : Fin j → series j P} (hτ : unitIntervalSet τ) {a b : Fin j → P} (ha : IsInDomain a) (hb : IsInDomain b)
    {r : ℝ} (hr0 : 0 ≤ r) (hab : ∀ m, ‖b m - a m‖ ≤ r) (m : Fin j) :
    ‖eval τ b m - eval τ a m‖ ≤ r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · exact lipschitzWith (hτ m).1 ha hb hr0 hr1 hab
  · exact ((norm_sub_le _ _).trans_lt (max_lt (eval_mem_domain hτ hb m) (eval_mem_domain hτ ha m))).le.trans hr1.le

lemma automorphism_norm_ge {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {a b : Fin j → P} (ha : IsInDomain a) (hb : IsInDomain b)
    {r : ℝ} (hr0 : 0 ≤ r) (hab : ∀ m, ‖eval τ b m - eval τ a m‖ ≤ r) (m : Fin j) :
    ‖b m - a m‖ ≤ r := by
  obtain ⟨σ', hσ', h1, _⟩ := isAutomorphism_inv hτ
  have key : ∀ c : Fin j → P, IsInDomain c → eval σ' (eval τ c) = c := fun c hc => by
    funext l
    show evalAt (fun m => evalAt c (τ m)) (σ' l) = c l
    rw [← evalAt_comp (unitIntegral_of_isAutomorphism hτ) hc ((unitIntegral_of_isAutomorphism hσ').isBounded l), h1, eval_X]
  have := automorphism_norm_le (unitIntegral_of_isAutomorphism hσ') (eval_mem_domain (unitIntegral_of_isAutomorphism hτ) ha)
    (eval_mem_domain (unitIntegral_of_isAutomorphism hτ) hb) hr0 hab m
  have e1 := congrFun (key a ha) m
  have e2 := congrFun (key b hb) m
  rw [← e1, ← e2]
  exact this

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma eq_of_eval_eq (hP : LargeAction k P) {f g : series j P} (hf : IsBounded f) (hg : IsBounded g)
    (h : ∀ a, IsInDomain a → evalAt a f = evalAt a g) : f = g := by
  have := completeSpace_of_sphericallyComplete hP.sph
  exact sub_eq_zero.1 (eq_zero_of_forall_evalAt_eq_zero_of_large hP (hasBoundedCoeffs_sub hf hg) fun a ha => by
    rw [eval_sub ha hf hg, h a ha, sub_self])

lemma supNorm_le_of_eval_le (hP : LargeAction k P) {f : series j P} (hf : IsBounded f) {r : ℝ}
    (h : ∀ a, IsInDomain a → ‖evalAt a f‖ ≤ r) : supNorm f ≤ r := by
  rw [supNorm_eq_iSup_of_large hP hf]
  have : Nonempty {a : Fin j → P // IsInDomain a} := ⟨⟨0, fun m => by simp⟩⟩
  exact ciSup_le fun a => h a.1 a.2

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] (φ : P →+* Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
include hφ

lemma continuous_of_isIso : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hφ).continuous

omit [IsUltrametricDist P] [IsUltrametricDist Q] hφ in
lemma map_monomial (a : Fin j → P) (I : Fin j →₀ ℕ) : φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => φ (a m)) I := by
  simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, map_pow]

omit [IsUltrametricDist P] [IsUltrametricDist Q] hφ in
lemma map_monomial_smul (τ : Fin j → series j P) (I : Fin j →₀ ℕ) :
    map φ (monomialSet τ I) = monomialSet (fun m => map φ (τ m)) I := by
  simp [monomialSet, map_pow]

omit [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma isBounded_map {f : series j P} (hf : IsBounded f) : IsBounded (map φ f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hφ]; exact hC I⟩

omit [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma isIntegral_map {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map φ f) := fun I => by
  rw [coeff_map, hφ]
  exact hf I

omit [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma unitIntegral_map {τ : Fin j → series j P} (h : unitIntervalSet τ) : unitIntervalSet fun m => map φ (τ m) := fun m =>
  ⟨isIntegral_map φ hφ (h m).1, by rw [constantCoeff_map, hφ]; exact (h m).2⟩

variable [CompleteSpace P]

lemma evalAt_map {a : Fin j → P} (ha : IsInDomain a) {f : series j P} (hf : IsBounded f) :
    evalAt (fun m => φ (a m)) (map φ f) = φ (evalAt a f) := by
  rw [eval_eq_tsum, eval_eq_tsum, (summable_eval ha hf).map_tsum φ (continuous_of_isIso φ hφ)]
  congr 1
  funext I
  rw [coeff_map, map_mul, map_monomial]

lemma comp_map {τ : Fin j → series j P} (hτ : unitIntervalSet τ) {f : series j P} (hf : IsBounded f) :
    map φ (comparison τ f) = comparison (fun m => map φ (τ m)) (map φ f) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_admissible hτ (a := 0) (fun m => by simp)
  ext J
  rw [coeff_map, coeff_comp, coeff_comp, (summable_comp hA h0 h1 hf J).map_tsum φ (continuous_of_isIso φ hφ)]
  congr 1
  funext I
  rw [map_mul, coeff_map, ← map_monomial_smul, coeff_map]

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
