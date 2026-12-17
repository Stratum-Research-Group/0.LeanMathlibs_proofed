import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.OrthogonalSpan
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem seminorm_derivative {F : K[X]} {c : ℝ} (hF : finiteSum F c) : finiteSum (derivative F) c := fun n => by
  rw [coeff_derivative, norm_mul]
  calc ‖F.coeff (n + 1)‖ * ‖((n : K) + 1)‖ ≤ c * 1 := by
        refine mul_le_mul (hF _) ?_ (norm_nonneg _) (seminorm_nonneg hF)
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one K (n + 1)
    _ = c := mul_one c

theorem norm_derivative_lt_one {F : K[X]} (hF : ∀ i, ‖F.coeff i‖ < 1) : ∀ i, ‖(derivative F).coeff i‖ < 1 :=
  fun n => by
    rw [coeff_derivative, norm_mul]
    calc ‖F.coeff (n + 1)‖ * ‖((n : K) + 1)‖ ≤ ‖F.coeff (n + 1)‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact_mod_cast IsUltrametricDist.norm_natCast_le_one K (n + 1)
      _ < 1 := by rw [mul_one]; exact hF _

theorem reduction_one : polynomialReduction (1 : K[X]) = 1 := by
  ext i; rw [coeff_reduction, coeff_one, coeff_one]; split_ifs; exacts [residue_one, residue_zero]

theorem isUnramified [CompleteSpace K] (H : Subfield K) (hH : IsClosed (H : Set K)) {g : K[X]} (hg : g.Monic)
    (hgH : MemInverseSet H g) (hg1 : finiteSum g 1) {θ : K} (hθ : g.eval θ = 0)
    (hθ' : ‖(derivative g).eval θ‖ = 1) :
    IsIntegral (residueSet H) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ) ∧ ∃ μ ν : K[X], μ.Monic ∧
      μ.natDegree = (minpoly (residueSet H) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ)).natDegree ∧ MemInverseSet H μ ∧ finiteSum μ 1 ∧ μ.eval θ = 0 ∧
      polynomialReduction μ = (minpoly (residueSet H) (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ)).map (residueSet H).subtype ∧ MemInverseSet H ν ∧ finiteSum ν 1 ∧ g = μ * ν := by
  have hθ1 : ‖θ‖ ≤ 1 := norm_root_le_one hg hg1 hθ
  set x := Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction θ
  obtain ⟨gH, hgH', -, hgm⟩ := lifts_and_degree_eq_and_monic (reduction_lifts H hgH hg1) (reduction_monic hg).1
  have hxroot : Polynomial.aeval x gH = 0 := by
    rw [aeval_def, ← eval_map]
    change eval x (gH.map (residueSet H).subtype) = 0
    rw [hgH', ← residue_eval hg1 hθ1, hθ, residue_zero]
  have hint : IsIntegral (residueSet H) x := ⟨gH, hgm, hxroot⟩
  refine ⟨hint, ?_⟩
  set m := minpoly (residueSet H) x
  have hmm : m.Monic := minpoly.monic hint
  obtain ⟨n, hn⟩ := minpoly.dvd _ _ hxroot
  have hnm : n.Monic := Monic.of_mul_monic_left hmm (hn ▸ hgm)
  have hmap : ∀ P : (residueSet H)[X], ∀ i, (P.map (residueSet H).subtype).coeff i ∈ residueSet H := fun P i => by
    rw [coeff_map]; exact (P.coeff i).2
  obtain ⟨μ₀, hμm, hμd, hμH, hμ1, hμr⟩ := exists_monic_lift H _ (hmap m) (hmm.map _)
  obtain ⟨ν₀, hνm, hνd, hνH, hν1, hνr⟩ := exists_monic_lift H _ (hmap n) (hnm.map _)
  rw [natDegree_map] at hμd hνd
  have hμν1 : finiteSum (μ₀ * ν₀) 1 := by simpa using seminorm_mul hμ1 hν1
  have he1 : finiteSum (g - μ₀ * ν₀) 1 := seminorm_sub hg1 hμν1
  have he : ∀ i, ‖(g - μ₀ * ν₀).coeff i‖ < 1 := by
    rw [← reduction_eq_zero_iff he1, reduction_sub hg1 hμν1, reduction_mul hμ1 hν1,
      hμr, hνr, ← hgH', hn, Polynomial.map_mul, sub_self]
  have hμ0 : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (μ₀.eval θ) = 0 := by
    rw [residue_eval hμ1 hθ1, hμr, eval_map]; exact minpoly.aeval _ _
  have hnx : Polynomial.aeval x n ≠ 0 := by
    intro hz
    have hd : derivative g = derivative μ₀ * ν₀ + μ₀ * derivative ν₀ + derivative (g - μ₀ * ν₀) := by
      rw [derivative_sub, derivative_mul]; ring
    have hr0 : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction ((derivative g).eval θ) ≠ 0 :=
      (residue_ne_zero_iff (norm_eval_le (seminorm_derivative hg1) hθ1)).2 hθ'
    apply hr0
    have h1 := norm_eval_le (seminorm_derivative hμ1) hθ1
    have h2 := norm_eval_le hν1 hθ1
    have h3 := norm_eval_le hμ1 hθ1
    have h4 := norm_eval_le (seminorm_derivative hν1) hθ1
    have h5 := norm_eval_le (seminorm_derivative he1) hθ1
    have hν0 : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (ν₀.eval θ) = 0 := by
      rw [residue_eval hν1 hθ1, hνr, eval_map]; exact hz
    have he0 : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction ((derivative (g - μ₀ * ν₀)).eval θ) = 0 := by
      rw [residue_eval (seminorm_derivative he1) hθ1, (reduction_eq_zero_iff (seminorm_derivative he1)).2
        (norm_derivative_lt_one he), eval_zero]
    have hA : ‖(derivative μ₀).eval θ * ν₀.eval θ‖ ≤ 1 := by
      rw [norm_mul]; exact mul_le_one₀ h1 (norm_nonneg _) h2
    have hB : ‖μ₀.eval θ * (derivative ν₀).eval θ‖ ≤ 1 := by
      rw [norm_mul]; exact mul_le_one₀ h3 (norm_nonneg _) h4
    rw [hd, eval_add, eval_add, eval_mul, eval_mul,
      residue_add (IsUltrametricDist.norm_add_le_max _ _ |>.trans (max_le hA hB)) h5,
      residue_add hA hB, residue_mul h1 h2, residue_mul h3 h4, hν0, hμ0, he0]
    ring
  have hcop : IsCoprime m n := (minpoly.irreducible hint).coprime_iff_not_dvd.2 fun hd => by
    obtain ⟨k, hk⟩ := hd
    apply hnx; rw [hk, map_mul, minpoly.aeval, zero_mul]
  obtain ⟨a', b', hab⟩ := hcop
  obtain ⟨a, haH, ha1, har, -⟩ := exists_lift H _ (hmap a')
  obtain ⟨b, hbH, hb1, hbr, -⟩ := exists_lift H _ (hmap b')
  have haμ : finiteSum (a * μ₀) 1 := by simpa using seminorm_mul ha1 hμ1
  have hbν : finiteSum (b * ν₀) 1 := by simpa using seminorm_mul hb1 hν1
  have hr1 : finiteSum (a * μ₀ + b * ν₀ - 1) 1 := seminorm_sub (seminorm_add haμ hbν) seminorm_one
  have hr : ∀ i, ‖(a * μ₀ + b * ν₀ - 1).coeff i‖ < 1 := by
    rw [← reduction_eq_zero_iff hr1, reduction_sub (seminorm_add haμ hbν) seminorm_one, reduction_add haμ hbν,
      reduction_mul ha1 hμ1, reduction_mul hb1 hν1, har, hbr, hμr, hνr,
      reduction_one, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hab,
      Polynomial.map_one, sub_self]
  have hdeg : g.natDegree = μ₀.natDegree + ν₀.natDegree := by
    rw [← (reduction_monic hg).2, ← hgH', natDegree_map, hn, hmm.natDegree_mul hnm, hμd, hνd]
  obtain ⟨μ, ν, hμm', -, hμd', -, hμH', hνH', hμc, hνc, hgμν⟩ :=
    exists_factorization H hH hg hμm hνm hdeg hgH hμH hνH haH hbH hμ1 hν1 ha1 hb1 he hr
  have hμ1' : finiteSum μ 1 := seminorm_eq_one_of le_rfl hμ1 fun i => (hμc i).le
  have hν1' : finiteSum ν 1 := seminorm_eq_one_of le_rfl hν1 fun i => (hνc i).le
  have hμred : polynomialReduction μ = polynomialReduction μ₀ := by
    rw [← sub_eq_zero, ← reduction_sub hμ1' hμ1, reduction_eq_zero_iff (fun i => (hμc i).le)]; exact hμc
  have hνred : polynomialReduction ν = polynomialReduction ν₀ := by
    rw [← sub_eq_zero, ← reduction_sub hν1' hν1, reduction_eq_zero_iff (fun i => (hνc i).le)]; exact hνc
  have hνθ : ν.eval θ ≠ 0 := by
    intro h0
    apply hnx
    have := residue_eval hν1' hθ1
    rw [h0, residue_zero, hνred, hνr, eval_map] at this
    exact this.symm
  have hμθ : μ.eval θ = 0 := by
    have := hθ
    rw [hgμν, eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hνθ
  exact ⟨μ, ν, hμm', hμd'.trans hμd, hμH', hμ1', hμθ, hμred.trans hμr, hνH', hν1', hgμν⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
