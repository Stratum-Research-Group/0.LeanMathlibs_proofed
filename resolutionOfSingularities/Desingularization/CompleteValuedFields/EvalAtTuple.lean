import Desingularization.CompleteValuedFields.IntegralConstantCoeffLtOne
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscRecentering
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def evalAtTuple (τ : Fin j → PolydiscSeries j P) (a : Fin j → P) : Fin j → P := fun m => evalTsum a (τ m)

lemma norm_evalAtTuple_sub_le {τ : Fin j → PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {a b : Fin j → P} (ha : InOpenUnitPolydisc a) (hb : InOpenUnitPolydisc b)
    {r : ℝ} (hr0 : 0 ≤ r) (hab : ∀ m, ‖b m - a m‖ ≤ r) (m : Fin j) :
    ‖evalAtTuple τ b m - evalAtTuple τ a m‖ ≤ r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · exact norm_evalTsum_sub_le_of_hasIntegralCoeffs (hτ m).1 ha hb hr0 hr1 hab
  · exact ((norm_sub_le_max _ _).trans_lt (max_lt (inOpenUnitPolydisc_evalTsum hτ hb m) (inOpenUnitPolydisc_evalTsum hτ ha m))).le.trans hr1.le

lemma norm_sub_le_of_norm_evalAtTuple_sub_le {τ : Fin j → PolydiscSeries j P} (hτ : IsPolydiscAutomorphism τ) {a b : Fin j → P} (ha : InOpenUnitPolydisc a) (hb : InOpenUnitPolydisc b)
    {r : ℝ} (hr0 : 0 ≤ r) (hab : ∀ m, ‖evalAtTuple τ b m - evalAtTuple τ a m‖ ≤ r) (m : Fin j) :
    ‖b m - a m‖ ≤ r := by
  obtain ⟨σ', hσ', h1, _⟩ := exists_inverse_of_isPolydiscAutomorphism hτ
  have key : ∀ c : Fin j → P, InOpenUnitPolydisc c → evalAtTuple σ' (evalAtTuple τ c) = c := fun c hc => by
    funext l
    show evalTsum (fun m => evalTsum c (τ m)) (σ' l) = c l
    rw [← evalTsum_comp (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hc ((isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hσ').hasBoundedCoeffs l), h1, evalTsum_X]
  have hle := norm_evalAtTuple_sub_le (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hσ') (inOpenUnitPolydisc_evalTsum (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) ha)
    (inOpenUnitPolydisc_evalTsum (isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ) hb) hr0 hab m
  have e1 := congrFun (key a ha) m
  have e2 := congrFun (key b hb) m
  rw [← e1, ← e2]
  exact hle

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

lemma eq_of_forall_evalTsum_eq (hP : IsLargeValuedField k P) {f g : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g)
    (h : ∀ a, InOpenUnitPolydisc a → evalTsum a f = evalTsum a g) : f = g := by
  have := completeSpace_of_sphericallyComplete hP.sph
  exact sub_eq_zero.1 (eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hP (hasBoundedCoeffs_sub hf hg) fun a ha => by
    rw [evalTsum_sub ha hf hg, h a ha, sub_self])

lemma supNorm_le_of_forall_norm_evalTsum_le (hP : IsLargeValuedField k P) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) {r : ℝ}
    (h : ∀ a, InOpenUnitPolydisc a → ‖evalTsum a f‖ ≤ r) : supNorm f ≤ r := by
  rw [supNorm_eq_iSup_norm_evalTsum_of_isLargeValuedField hP hf]
  have : Nonempty {a : Fin j → P // InOpenUnitPolydisc a} := ⟨⟨0, fun m => by simp⟩⟩
  exact ciSup_le fun a => h a.1 a.2

end

section
variable {j : ℕ} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] (φ : P →+* Q) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
include hφ

lemma continuous_of_isometry : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hφ).continuous

omit [IsUltrametricDist P] [IsUltrametricDist Q] hφ in
lemma map_monomialEval (a : Fin j → P) (I : Fin j →₀ ℕ) : φ (monomialEval a I) = monomialEval (fun m => φ (a m)) I := by
  simp [monomialEval, map_pow]

omit [IsUltrametricDist P] [IsUltrametricDist Q] hφ in
lemma map_monomialSubst (τ : Fin j → PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    map φ (monomialSubst τ I) = monomialSubst (fun m => map φ (τ m)) I := by
  simp [monomialSubst, map_pow]

omit [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma hasBoundedCoeffs_map {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) : HasBoundedCoeffs (map φ f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hφ]; exact hC I⟩

omit [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma hasIntegralCoeffs_map {f : PolydiscSeries j P} (hf : HasIntegralCoeffs f) : HasIntegralCoeffs (map φ f) := fun I => by
  rw [coeff_map, hφ]; exact hf I

omit [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma isIntegralConstantCoeffLtOne_map {τ : Fin j → PolydiscSeries j P} (h : IsIntegralConstantCoeffLtOne τ) : IsIntegralConstantCoeffLtOne fun m => map φ (τ m) := fun m =>
  ⟨hasIntegralCoeffs_map φ hφ (h m).1, by rw [constantCoeff_map, hφ]; exact (h m).2⟩

variable [CompleteSpace P]

lemma evalTsum_map {a : Fin j → P} (ha : InOpenUnitPolydisc a) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    evalTsum (fun m => φ (a m)) (map φ f) = φ (evalTsum a f) := by
  rw [evalTsum_eq, evalTsum_eq, (summable_coeff_mul_monomialEval ha hf).map_tsum φ (continuous_of_isometry φ hφ)]
  congr 1
  funext I
  rw [coeff_map, map_mul, map_monomialEval]

lemma map_comp {τ : Fin j → PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    map φ (comp τ f) = comp (fun m => map φ (τ m)) (map φ f) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_isAdmissibleSubst_radius_lt_one hτ (a := 0) (fun m => by simp)
  ext J
  rw [coeff_map, coeff_comp, coeff_comp, (summable_coeff_mul_coeff_monomialSubst hA h0 h1 hf J).map_tsum φ (continuous_of_isometry φ hφ)]
  congr 1
  funext I
  rw [map_mul, coeff_map, ← map_monomialSubst, coeff_map]

end
end Desingularization.NonarchimedeanAnalysis.PolydiscRecentering
