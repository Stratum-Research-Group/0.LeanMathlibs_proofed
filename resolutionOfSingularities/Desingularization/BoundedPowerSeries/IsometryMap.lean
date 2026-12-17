import Desingularization.BoundedPowerSeries.SubstOrderBounds
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomialSubst_map (g : P →+* P) (τ : Fin j → PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    monomialSubst (fun m => map g (τ m)) I = map g (monomialSubst τ I) := by
  simp [monomialSubst, Finsupp.prod, map_prod, map_pow]

lemma hasBoundedCoeffs_map (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    HasBoundedCoeffs (map g f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma hasIntegralCoeffs_map (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : PolydiscSeries j P} (hf : HasIntegralCoeffs f) :
    HasIntegralCoeffs (map g f) := fun I => by rw [coeff_map, hg]; exact hf I

theorem map_comp [CompleteSpace P] (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → PolydiscSeries j P}
    (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    map g (comp τ f) = comp (fun m => map g (τ m)) (map g f) := by
  have hc : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  ext J
  rw [coeff_map, coeff_comp, coeff_comp, (summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J).map_tsum g hc]
  congr 1
  funext I
  rw [map_mul, monomialSubst_map, coeff_map, coeff_map]

lemma evalTsum_zero (f : PolydiscSeries j P) : evalTsum (fun _ => (0 : P)) f = constantCoeff f := by
  unfold evalTsum
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    rw [Finsupp.prod, Finset.prod_eq_zero hm (by simp [zero_pow (Finsupp.mem_support_iff.1 hm)]),
      mul_zero]

lemma constantCoeff_comp [CompleteSpace P] {ρ : ℝ} {τ : Fin j → PolydiscSeries j P} (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    constantCoeff (comp τ f) = evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← evalTsum_zero, evalTsum_comp hτ hρ0 hρ1 (fun _ => by simpa using hρ0) hf]
  simp only [evalTsum_zero]

lemma norm_evalTsum_eq_one [CompleteSpace P] {F : PolydiscSeries j P} (hF : HasIntegralCoeffs F) (h1 : ‖constantCoeff F‖ = 1)
    {a : Fin j → P} (ha : InOpenUnitPolydisc a) : ‖evalTsum a F‖ = 1 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_lt_one_forall_norm_le ha
  have hb : HasBoundedCoeffs F := ⟨1, hF⟩
  have hg : IsCoeffBoundedPow ρ 1 1 (F - C (constantCoeff F)) := by
    refine isCoeffBoundedPow_of_hasOrderAtLeast (fun J => ?_) (fun J hJ => ?_) hρ0
    · rw [map_sub, coeff_C]
      split_ifs with h
      · subst h; simp [coeff_zero_eq_constantCoeff_apply]
      · simpa using hF J
    · have : J = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
      subst this; simp [coeff_zero_eq_constantCoeff_apply]
  have he := norm_evalTsum_le_of_isCoeffBoundedPow hρ0 hρ1.le hρ zero_le_one hg
  have hsplit : evalTsum a F = constantCoeff F + evalTsum a (F - C (constantCoeff F)) := by
    rw [evalTsum_sub ha hb (hasBoundedCoeffs_C _), evalTsum_C]; ring
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; linarith), h1]
  exact max_eq_left (by linarith)

theorem isPolydiscAutomorphism_comp [CompleteSpace P] {τ σ' : Fin j → PolydiscSeries j P} (hτ : IsPolydiscAutomorphism τ) (hσ : IsPolydiscAutomorphism σ') :
    IsPolydiscAutomorphism (fun m => comp τ (σ' m)) := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  obtain ⟨ρ2, h20, h21, ha2⟩ := exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ
  set ρ := max ρ1 ρ2
  have hρ0 : 0 ≤ ρ := le_max_of_le_left h10
  have hρ1 : ρ < 1 := max_lt h11 h21
  have ha1' := isAdmissibleSubst_of_le ha1 (le_max_left ρ1 ρ2)
  have ha2' := isAdmissibleSubst_of_le ha2 (le_max_right ρ1 ρ2)
  have hc := isAdmissibleSubst_comp ha1' ha2' hρ0 hρ1.le
  refine isPolydiscAutomorphism_of_isAdmissibleSubst hρ1 hc ?_
  rw [jacobian_comp ha1' ha2' hρ0 hρ1, map_mul,
    constantCoeff_comp ha1' hρ0 hρ1 (hasIntegralCoeffs_jacobian fun m => (ha2' m).1).hasBoundedCoeffs, norm_mul, hτ.2, mul_one]
  exact norm_evalTsum_eq_one (hasIntegralCoeffs_jacobian fun m => (ha2' m).1) hσ.2 fun m => (hτ.1 m).2

lemma isPolydiscAutomorphism_map (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → PolydiscSeries j P} (hτ : IsPolydiscAutomorphism τ) :
    IsPolydiscAutomorphism (fun m => map g (τ m)) := by
  refine ⟨fun m => ⟨hasIntegralCoeffs_map g hg (hτ.1 m).1, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg]
    exact (hτ.1 m).2
  · have : jacobian (fun m => map g (τ m)) = map g (jacobian τ) := by
      simp only [jacobian, RingHom.map_det]
      congr 1
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      simp only [coeff_formalPartialDeriv, coeff_map, map_mul, map_natCast]
    rw [this, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg]
    exact hτ.2

end
end Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism
