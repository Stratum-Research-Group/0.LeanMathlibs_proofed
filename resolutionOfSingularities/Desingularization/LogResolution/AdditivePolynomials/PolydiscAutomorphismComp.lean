import Desingularization.LogResolution.AdditivePolynomials.PolydiscAutomorphismMap
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_sub_le_max (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

lemma inOpenUnitPolydisc_sub {y z : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => y m - z m := fun m =>
  lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt (hy m) (hz m))

theorem norm_evalTsum_sub_le_of_hasIntegralCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) {y z : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum y f - Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ ‖y - z‖ := by
  have hw := inOpenUnitPolydisc_sub hy hz
  have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum y f = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => y m - z m) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst z) f) := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hz hw hfb]; congr 1; funext m; ring
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum z f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst z) f) := by
    rw [← evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hz h0 hfb]; congr 1; funext m; simp
  rw [e1, e2]
  have hnw : ‖y - z‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun m => by simpa using hw m
  have := norm_evalTsum_sub_constantCoeff_le (norm_nonneg (y - z)) hnw
    (fun m => by simpa using norm_le_pi_norm (y - z) m) zero_le_one
    (f := Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst z) f) (fun I => by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hz hfb) I).trans ?_
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_translateSubst hz hfb]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf)
  rwa [mul_one] at this

theorem isPolydiscAutomorphism_comp {A B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism B) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (B m) := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  obtain ⟨ρ2, h20, h21, hB'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hB
  have hA'' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_left ρ1 ρ2)
  have hB'' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB' (le_max_right ρ1 ρ2)
  have hρ0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left h10
  have hρ1 : max ρ1 ρ2 < 1 := max_lt h11 h21
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isPolydiscAutomorphism_of_isAdmissibleSubst hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hA'' hB'' hρ0 hρ1.le) ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hA'' hB'' hρ0 hρ1, map_mul, norm_mul,
    norm_constantCoeff_comp_eq_one hA'' hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian fun m => (hB.1 m).1) hB.2, hA.2, one_mul]

lemma comp_comp_eq_comp {A B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism B) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (Desingularization.NonarchimedeanAnalysis.Polydisc.comp B f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (B m)) f := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  obtain ⟨ρ2, h20, h21, hB'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hB
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_left ρ1 ρ2)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hB' (le_max_right ρ1 ρ2))
    (le_max_of_le_left h10) (max_lt h11 h21) hf

lemma hasBoundedCoeffs_comp {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) := by
  obtain ⟨ρ, h0, h1, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA' h0 h1.le hf

lemma evalTsum_comp {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum x (Desingularization.NonarchimedeanAnalysis.Polydisc.comp A f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (A m)) f := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  obtain ⟨ρ2, h20, h21, hx'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_left ρ1 ρ2)) (le_max_of_le_left h10) (max_lt h11 h21)
    (fun m => (hx' m).trans (le_max_right _ _)) hf

lemma inOpenUnitPolydisc_evalTsum {A : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism A) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (A m) := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hA
  obtain ⟨ρ2, h20, h21, hx'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  intro m
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA' (le_max_left ρ1 ρ2)) (le_max_of_le_left h10)
    (max_lt h11 h21).le (fun i => (hx' i).trans (le_max_right _ _)) m) (max_lt h11 h21)

theorem supNorm_le_of_forall_norm_evalTsum_le {k : Type u} [Field k] [Algebra k P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ c := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_eq_iSup_norm_evalTsum_of_isLargeValuedField hP hf]
  exact Real.iSup_le (fun x => h x.1 x.2) hc
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma fiberCoeff_baseToAll_zero (hj : j ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : fiberCoeff hj (baseToAll hj g) 0 = g := by
  ext J; rw [coeff_fiberCoeff, Finsupp.mapDomain_zero, add_zero, coeff_mapDomain_castLE_baseToAll]

lemma subst_baseToAll {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {τu : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hj : j ≤ n) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hτu0 : ∀ m, constantCoeff (τu m) = 0) (hτ : ∀ m, τ (Fin.castLE hj m) = baseToAll hj (τu m)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst τ (baseToAll hj f) = baseToAll hj (subst τu f) := by
  unfold baseToAll
  rw [subst_comp_subst_apply (hasSubst_X_castLE hj) (hasSubst_of_constantCoeff_zero hτ0),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτu0) (hasSubst_X_castLE hj)]
  congr 1; funext m
  rw [subst_X (hasSubst_of_constantCoeff_zero hτ0), hτ m]; rfl
end
end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
