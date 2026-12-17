import Desingularization.SemistableReduction.WeightedGaussCompletion.AdjoinRootEvaluation
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem coeffNormLe_derivative {F : K[X]} {c : ℝ} (hF : CoeffNormLe F c) : CoeffNormLe (derivative F) c := fun n => by
  rw [coeff_derivative, norm_mul]
  calc ‖F.coeff (n + 1)‖ * ‖((n : K) + 1)‖ ≤ c * 1 := by
        refine mul_le_mul (hF _) ?_ (norm_nonneg _) (nonneg_of_coeffNormLe hF)
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one K (n + 1)
    _ = c := mul_one c

theorem norm_coeff_derivative_lt_one {F : K[X]} (hF : ∀ i, ‖F.coeff i‖ < 1) : ∀ i, ‖(derivative F).coeff i‖ < 1 :=
  fun n => by
    rw [coeff_derivative, norm_mul]
    calc ‖F.coeff (n + 1)‖ * ‖((n : K) + 1)‖ ≤ ‖F.coeff (n + 1)‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact_mod_cast IsUltrametricDist.norm_natCast_le_one K (n + 1)
      _ < 1 := by rw [mul_one]; exact hF _

theorem residuePolynomial_one : residuePolynomial (1 : K[X]) = 1 := by
  ext i; rw [coeff_residuePolynomial, coeff_one, coeff_one]; split_ifs; exacts [residue_one, residue_zero]

theorem isIntegral_residue_and_exists_factor_of_simple_root [CompleteSpace K] (H : Subfield K) (hH : IsClosed (H : Set K)) {g : K[X]} (hg : g.Monic)
    (hgH : CoeffsMem H g) (hg1 : CoeffNormLe g 1) {θ : K} (hθ : g.eval θ = 0)
    (hθ' : ‖(derivative g).eval θ‖ = 1) :
    IsIntegral (residueSubfield H) (residue θ) ∧ ∃ μ ν : K[X], μ.Monic ∧
      μ.natDegree = (minpoly (residueSubfield H) (residue θ)).natDegree ∧ CoeffsMem H μ ∧ CoeffNormLe μ 1 ∧ μ.eval θ = 0 ∧
      residuePolynomial μ = (minpoly (residueSubfield H) (residue θ)).map (residueSubfield H).subtype ∧ CoeffsMem H ν ∧ CoeffNormLe ν 1 ∧ g = μ * ν := by
  have hθ1 : ‖θ‖ ≤ 1 := norm_root_le_one hg hg1 hθ
  set x := residue θ
  obtain ⟨gH, hgH', -, hgm⟩ := lifts_and_degree_eq_and_monic (residuePolynomial_mem_lifts H hgH hg1) (residuePolynomial_monic_of_monic hg).1
  have hxroot : Polynomial.aeval x gH = 0 := by
    rw [aeval_def, ← eval_map]
    change eval x (gH.map (residueSubfield H).subtype) = 0
    rw [hgH', ← residue_eval hg1 hθ1, hθ, residue_zero]
  have hint : IsIntegral (residueSubfield H) x := ⟨gH, hgm, hxroot⟩
  refine ⟨hint, ?_⟩
  set m := minpoly (residueSubfield H) x
  have hmm : m.Monic := minpoly.monic hint
  obtain ⟨n, hn⟩ := minpoly.dvd _ _ hxroot
  have hnm : n.Monic := Monic.of_mul_monic_left hmm (hn ▸ hgm)
  have hmap : ∀ P : (residueSubfield H)[X], ∀ i, (P.map (residueSubfield H).subtype).coeff i ∈ residueSubfield H := fun P i => by
    rw [coeff_map]; exact (P.coeff i).2
  obtain ⟨μ₀, hμm, hμd, hμH, hμ1, hμr⟩ := exists_monic_lift_residuePolynomial H _ (hmap m) (hmm.map _)
  obtain ⟨ν₀, hνm, hνd, hνH, hν1, hνr⟩ := exists_monic_lift_residuePolynomial H _ (hmap n) (hnm.map _)
  rw [natDegree_map] at hμd hνd
  have he1 : CoeffNormLe (g - μ₀ * ν₀) 1 := coeffNormLe_sub hg1 (by simpa using coeffNormLe_mul hμ1 hν1)
  have he : ∀ i, ‖(g - μ₀ * ν₀).coeff i‖ < 1 := by
    rw [← residuePolynomial_eq_zero_iff he1, residuePolynomial_sub hg1 (by simpa using coeffNormLe_mul hμ1 hν1), residuePolynomial_mul hμ1 hν1,
      hμr, hνr, ← hgH', hn, Polynomial.map_mul, sub_self]
  have hμ0 : residue (μ₀.eval θ) = 0 := by
    rw [residue_eval hμ1 hθ1, hμr, eval_map]; exact minpoly.aeval _ _
  have hnx : Polynomial.aeval x n ≠ 0 := by
    intro hz
    have hd : derivative g = derivative μ₀ * ν₀ + μ₀ * derivative ν₀ + derivative (g - μ₀ * ν₀) := by
      rw [derivative_sub, derivative_mul]; ring
    have hr0 : residue ((derivative g).eval θ) ≠ 0 :=
      (residue_ne_zero_iff_norm_eq_one (norm_eval_le_one (coeffNormLe_derivative hg1) hθ1)).2 hθ'
    apply hr0
    have h1 := norm_eval_le_one (coeffNormLe_derivative hμ1) hθ1
    have h2 := norm_eval_le_one hν1 hθ1
    have h3 := norm_eval_le_one hμ1 hθ1
    have h4 := norm_eval_le_one (coeffNormLe_derivative hν1) hθ1
    have h5 := norm_eval_le_one (coeffNormLe_derivative he1) hθ1
    have hν0 : residue (ν₀.eval θ) = 0 := by
      rw [residue_eval hν1 hθ1, hνr, eval_map]; exact hz
    have he0 : residue ((derivative (g - μ₀ * ν₀)).eval θ) = 0 := by
      rw [residue_eval (coeffNormLe_derivative he1) hθ1, (residuePolynomial_eq_zero_iff (coeffNormLe_derivative he1)).2
        (norm_coeff_derivative_lt_one he), eval_zero]
    rw [hd, eval_add, eval_add, eval_mul, eval_mul,
      residue_add (IsUltrametricDist.norm_add_le_max _ _ |>.trans (max_le
        (by rw [norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) h2)
        (by rw [norm_mul]; exact mul_le_one₀ h3 (norm_nonneg _) h4))) h5,
      residue_add (by rw [norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) h2)
        (by rw [norm_mul]; exact mul_le_one₀ h3 (norm_nonneg _) h4),
      residue_mul h1 h2, residue_mul h3 h4, hν0, hμ0, he0]
    ring
  have hcop : IsCoprime m n := (minpoly.irreducible hint).coprime_iff_not_dvd.2 fun hd => by
    obtain ⟨k, hk⟩ := hd
    apply hnx; rw [hk, map_mul, minpoly.aeval, zero_mul]
  obtain ⟨a', b', hab⟩ := hcop
  obtain ⟨a, haH, ha1, har, -⟩ := exists_lift_residuePolynomial H _ (hmap a')
  obtain ⟨b, hbH, hb1, hbr, -⟩ := exists_lift_residuePolynomial H _ (hmap b')
  have hr1 : CoeffNormLe (a * μ₀ + b * ν₀ - 1) 1 :=
    coeffNormLe_sub (coeffNormLe_add (by simpa using coeffNormLe_mul ha1 hμ1) (by simpa using coeffNormLe_mul hb1 hν1)) coeffNormLe_one
  have hr : ∀ i, ‖(a * μ₀ + b * ν₀ - 1).coeff i‖ < 1 := by
    rw [← residuePolynomial_eq_zero_iff hr1, residuePolynomial_sub (coeffNormLe_add (by simpa using coeffNormLe_mul ha1 hμ1)
      (by simpa using coeffNormLe_mul hb1 hν1)) coeffNormLe_one, residuePolynomial_add (by simpa using coeffNormLe_mul ha1 hμ1)
      (by simpa using coeffNormLe_mul hb1 hν1), residuePolynomial_mul ha1 hμ1, residuePolynomial_mul hb1 hν1, har, hbr, hμr, hνr,
      residuePolynomial_one, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab,
      Polynomial.map_one, sub_self]
  have hdeg : g.natDegree = μ₀.natDegree + ν₀.natDegree := by
    rw [← (residuePolynomial_monic_of_monic hg).2, ← hgH', natDegree_map, hn, hmm.natDegree_mul hnm, hμd, hνd]
  obtain ⟨μ, ν, hμm', -, hμd', -, hμH', hνH', hμc, hνc, hgμν⟩ :=
    exists_monic_factors_of_residue_coprime H hH hg hμm hνm hdeg hgH hμH hνH haH hbH hμ1 hν1 ha1 hb1 he hr
  have hμ1' : CoeffNormLe μ 1 := coeffNormLe_one_of_sub le_rfl hμ1 fun i => (hμc i).le
  have hν1' : CoeffNormLe ν 1 := coeffNormLe_one_of_sub le_rfl hν1 fun i => (hνc i).le
  have hμred : residuePolynomial μ = residuePolynomial μ₀ := by
    rw [← sub_eq_zero, ← residuePolynomial_sub hμ1' hμ1, residuePolynomial_eq_zero_iff (fun i => (hμc i).le)]; exact hμc
  have hνred : residuePolynomial ν = residuePolynomial ν₀ := by
    rw [← sub_eq_zero, ← residuePolynomial_sub hν1' hν1, residuePolynomial_eq_zero_iff (fun i => (hνc i).le)]; exact hνc
  have hνθ : ν.eval θ ≠ 0 := by
    intro h0
    apply hnx
    have := residue_eval hν1' hθ1
    rw [h0, residue_zero, hνred, hνr, eval_map] at this
    exact this.symm
  have hμθ : μ.eval θ = 0 := by
    have := hθ; rw [hgμν, eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hνθ
  exact ⟨μ, ν, hμm', hμd'.trans hμd, hμH', hμ1', hμθ, hμred.trans hμr, hνH', hν1', hgμν⟩

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
