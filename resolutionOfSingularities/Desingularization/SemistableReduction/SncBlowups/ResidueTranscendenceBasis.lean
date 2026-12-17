import Desingularization.SemistableReduction.SncBlowups.MonomialExponents
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem radical_mul_eq_radical_mul_prod {R : Subalgebra k K} {φ X w U : K} {n : ℕ} (V : Fin n → K) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (hX : X ∈ R) (hV : ∀ i, V i ∈ R) (hφ : φ ∈ R) (hw : Desingularization.LogRegularModels.IsUnitIn R w) (hU : Desingularization.LogRegularModels.IsUnitIn R U)
    (heq : φ * w = U * ∏ i, V i ^ a i) : Desingularization.LogRegularModels.radical R {φ * X} = Desingularization.LogRegularModels.radical R {X * ∏ i, V i} := by
  have hVR : (∏ i, V i) ∈ R := prod_mem fun i _ => hV i
  have hw' : w * w⁻¹ = 1 := mul_inv_cancel₀ hw.2.1
  have hU' : U * U⁻¹ = 1 := mul_inv_cancel₀ hU.2.1
  apply Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.rad_eq_of_mem_rad
  · rintro _ rfl; exact mul_mem hφ hX
  · rintro _ rfl; exact mul_mem hX hVR
  · rintro _ rfl
    refine ⟨mul_mem hφ hX, 1, ?_⟩
    have hR2 : (∏ i, V i ^ (a i - 1)) ∈ R := prod_mem fun i _ => pow_mem (hV i) _
    have hPR : ∏ i, V i ^ a i = (∏ i, V i) * ∏ i, V i ^ (a i - 1) := by
      rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _
      rw [← pow_succ', Nat.sub_add_cancel (ha i)]
    rw [hPR] at heq
    refine Submodule.mem_span_singleton.2 ⟨⟨U * w⁻¹ * ∏ i, V i ^ (a i - 1),
      mul_mem (mul_mem hU.1 hw.2.2) hR2⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    simp only
    linear_combination (-(X * w⁻¹)) * heq + (X * φ) * hw'
  · rintro _ rfl
    refine ⟨mul_mem hX hVR, (∑ i, a i) + 1, ?_⟩
    have hle : ∀ i, a i ≤ (∑ j, a j) + 1 := fun i =>
      (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_succ _)
    have hQR : (∏ i, V i ^ ((∑ j, a j) + 1 - a i)) ∈ R := prod_mem fun i _ => pow_mem (hV i) _
    have hPQ : (∏ i, V i) ^ ((∑ j, a j) + 1) =
        (∏ i, V i ^ a i) * ∏ i, V i ^ ((∑ j, a j) + 1 - a i) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _
      rw [← pow_add, Nat.add_sub_cancel' (hle i)]
    refine Submodule.mem_span_singleton.2 ⟨⟨w * U⁻¹ * X ^ (∑ j, a j) * ∏ i, V i ^ ((∑ j, a j) + 1 - a i),
      mul_mem (mul_mem (mul_mem hw.1 hU.2.2) (pow_mem hX _)) hQR⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_pow, hPQ]
    simp only
    linear_combination (U⁻¹ * X * X ^ (∑ j, a j) * ∏ i, V i ^ ((∑ j, a j) + 1 - a i)) * heq +
      (X * X ^ (∑ j, a j) * (∏ i, V i ^ a i) * ∏ i, V i ^ ((∑ j, a j) + 1 - a i)) * hU'

variable {B ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem option_elim_coe {d : ℕ} (f : B) (W : Fin d → B) :
    (fun o => Option.elim o (f : K) (fun l => (W l : K))) = fun o => ((Option.elim o f W : B) : K) := by
  funext o; cases o <;> rfl

theorem restrictTo_option_elim (h : B ≤ ξ) {d : ℕ} (f : B) (W : Fin d → B) :
    (fun o => restrictTo ρ h (Option.elim o f W)) = fun o => Option.elim o (restrictTo ρ h f) (fun l => restrictTo ρ h (W l)) := by
  funext o; cases o <;> rfl

theorem isResidueTranscendenceBasis_of_restrictTo (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) {d : ℕ} (W : Fin d → B)
    (hres : Desingularization.LogRegularModels.IsResidueTranscendenceBasis (residueImage ρ B) (fun l => restrictTo ρ h (W l))) : Desingularization.LogRegularModels.IsResidueTranscendenceBasis B (fun l => (W l : K)) := by
  refine ⟨fun p hp => ?_, fun f hf => ?_⟩
  · rw [← coe_aeval]; apply isUnitIn_of_isUnitIn_restrictTo hB hρ h; rw [restrictTo_aeval]; exact hres.1 p hp
  · obtain ⟨q, hq0, hq⟩ := hres.2 (restrictTo ρ h ⟨f, hf⟩) (restrictTo_mem_residueImage h _)
    refine ⟨q, hq0, ?_⟩
    rw [show f = ((⟨f, hf⟩ : B) : K) from rfl, option_elim_coe, ← coe_aeval]
    apply mem_nonUnits_of_restrictTo_mem_nonUnits hρ h; rw [restrictTo_aeval, restrictTo_option_elim]; exact hq

theorem exists_simpleRoot_poly_of_restrictTo (hB : IsLocalSubalgebra B) (hρ : IsResidueMap ξ ρ) (h : B ≤ ξ) {d : ℕ} (W : Fin d → B)
    (hsep : ∀ f ∈ residueImage ρ B, ∃ q : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o f (fun l => restrictTo ρ h (W l))) q ∈ Desingularization.LogRegularModels.nonUnits (residueImage ρ B) ∧
      Desingularization.LogRegularModels.IsUnitIn (residueImage ρ B) (MvPolynomial.aeval (fun o => Option.elim o f (fun l => restrictTo ρ h (W l)))
        (MvPolynomial.pderiv none q))) :
    ∀ f ∈ B, ∃ q : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o f (fun l => (W l : K))) q ∈ Desingularization.LogRegularModels.nonUnits B ∧
      Desingularization.LogRegularModels.IsUnitIn B (MvPolynomial.aeval (fun o => Option.elim o f (fun l => (W l : K))) (MvPolynomial.pderiv none q)) := by
  intro f hf
  obtain ⟨q, hq1, hq2⟩ := hsep (restrictTo ρ h ⟨f, hf⟩) (restrictTo_mem_residueImage h _)
  refine ⟨q, ?_, ?_⟩
  · rw [show f = ((⟨f, hf⟩ : B) : K) from rfl, option_elim_coe, ← coe_aeval]
    apply mem_nonUnits_of_restrictTo_mem_nonUnits hρ h; rw [restrictTo_aeval, restrictTo_option_elim]; exact hq1
  · rw [show f = ((⟨f, hf⟩ : B) : K) from rfl, option_elim_coe, ← coe_aeval]
    apply isUnitIn_of_isUnitIn_restrictTo hB hρ h; rw [restrictTo_aeval, restrictTo_option_elim]; exact hq2
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
