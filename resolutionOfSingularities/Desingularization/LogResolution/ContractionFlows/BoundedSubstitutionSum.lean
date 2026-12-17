import Desingularization.LogResolution.ContractionFlows.PolydiscPowerApproximation
import Desingularization.LogResolution.ContractionFlows.CoefficientMap
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j d p : ℕ}

lemma hasBoundedCoeffs_monomial (I : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomial I 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ⟨1, fun K => by
  classical
  rw [coeff_monomial]; split_ifs <;> simp⟩

lemma supNorm_monomial_one_le_one (I : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (monomial I 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun K => by
    classical
    rw [coeff_monomial]; split_ifs <;> simp

lemma sum_subst_map_C_mul_map_eq (i : P →+* Q) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0)
    {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Q) :
    ∑ k, subst (fun m => map i (w m)) (C a * map i (c k)) * map i (bas k) =
      C a * map i (∑ k, subst w (c k) * bas k) := by
  have hs := hasSubst_of_constantCoeff_zero hw0
  have hw' : ∀ m, constantCoeff (map i (w m)) = 0 := fun m => by
    rw [constantCoeff_map, hw0 m, map_zero]
  have hs' := hasSubst_of_constantCoeff_zero hw'
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [subst_mul hs', subst_C, map_mul, map_subst hs]
  ring

theorem exists_sum_subst_map_eq_of_hasBoundedCoeffs (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) [CompleteSpace Q] [Fact p.Prime] [CharP P p]
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i'))
    {e : ℕ} {c0 : ℝ} (hc1 : c0 < 1)
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, (∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c k)) ∧
      f = ∑ k, subst (fun m => map i (w m)) (c k) * map i (bas k) := by
  classical
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hw' : ∀ m, constantCoeff (map i (w m)) = 0 := fun m => by
    rw [constantCoeff_map, hw0 m, map_zero]
  choose cI hcb hcI using fun I => hspan (monomial I 1) (hasBoundedCoeffs_monomial I)
  have hcInt : ∀ I k J, ‖coeff J (cI I k)‖ ≤ 1 := fun I k J =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hcb I k) J).trans ((hiso (cI I) (hcb I) k).trans (by
      rw [← hcI I]; exact supNorm_monomial_one_le_one I))
  have hdec := finite_setOf_le_norm_coeff_coord_monomial hw hc1 hspan hiso hrad cI hcb hcI
  obtain ⟨B, hB⟩ := hf
  set B0 := max B 0 with hB0
  have hB0n : 0 ≤ B0 := le_max_right _ _
  have hfB : ∀ I, ‖coeff I f‖ ≤ B0 := fun I => (hB I).trans (le_max_left _ _)
  let t : Fin d → (Fin j →₀ ℕ) → (Fin j →₀ ℕ) → Q := fun k J I => coeff I f * i (coeff J (cI I k))
  have hsum : ∀ k J, Summable (t k J) := by
    intro k J
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => ?_
    refine (hdec k J (ε / (B0 + 1)) (by positivity)).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [div_le_iff₀ (by positivity)]
    calc ε ≤ ‖t k J I‖ := hI
      _ = ‖coeff I f‖ * ‖coeff J (cI I k)‖ := by simp only [t, norm_mul, hi]
      _ ≤ (B0 + 1) * ‖coeff J (cI I k)‖ :=
          mul_le_mul_of_nonneg_right ((hfB I).trans (by linarith)) (norm_nonneg _)
      _ = _ := mul_comm _ _
  let c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun k J => ∑' I, t k J I
  have hcoef : ∀ k J, coeff J (c k) = ∑' I, t k J I := fun k J => rfl
  refine ⟨c, fun k => ⟨B0, fun J => ?_⟩, ?_⟩
  · rw [hcoef]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB0n fun I => ?_
    simp only [t, norm_mul, hi]
    calc ‖coeff I f‖ * ‖coeff J (cI I k)‖ ≤ B0 * 1 :=
          mul_le_mul (hfB I) (hcInt I k J) (norm_nonneg _) hB0n
      _ = B0 := mul_one _
  ext K
  obtain ⟨D, β, hform⟩ := exists_coeff_sum_subst_mul_eq_sum (fun m => map i (w m)) hw' (fun k => map i (bas k)) K
  rw [hform c]
  have hI : ∀ I, ∑ k, ∑ e ∈ D, t k e I * β k e = if I = K then coeff K f else 0 := by
    intro I
    have h1 := hform (fun k => C (coeff I f) * map i (cI I k))
    rw [sum_subst_map_C_mul_map_eq i hw0 (cI I) (coeff I f), ← hcI I, coeff_C_mul, coeff_map, coeff_monomial,
      apply_ite i, map_one, map_zero, mul_ite, mul_one, mul_zero] at h1
    rw [show (∑ k, ∑ e ∈ D, t k e I * β k e) = ∑ k, ∑ e ∈ D,
        coeff e (C (coeff I f) * map i (cI I k)) * β k e by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
      rw [coeff_C_mul, coeff_map]]
    rw [← h1]
    by_cases hKI : K = I
    · subst hKI; simp
    · rw [if_neg (Ne.symm hKI), if_neg hKI]
  have hsw : ∀ k e, ∑' I, t k e I * β k e = (∑' I, t k e I) * β k e := fun k e => tsum_mul_right
  simp_rw [hcoef, ← hsw]
  have step1 : ∀ k, ∑ e ∈ D, ∑' I, t k e I * β k e = ∑' I, ∑ e ∈ D, t k e I * β k e := fun k =>
    (Summable.tsum_finsetSum fun e _ => (hsum k e).mul_right _).symm
  rw [Finset.sum_congr rfl fun k _ => step1 k,
    ← Summable.tsum_finsetSum (fun k _ => summable_sum fun e _ => (hsum k e).mul_right _)]
  rw [tsum_congr hI, tsum_ite_eq]

end
end Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution
