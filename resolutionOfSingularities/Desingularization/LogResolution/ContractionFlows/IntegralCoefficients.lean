import Desingularization.LogResolution.ContractionFlows.BoundedSubstitutionSum
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j d p : ℕ}

lemma hasIntegralCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) := by
  classical
  intro I
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma hasIntegralCoeffs_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f ^ n) := by
  induction n with
  | zero =>
    classical
    intro I
    rw [pow_zero, coeff_one]
    split_ifs
    · simp
    · simp
  | succ n ih =>
    rw [pow_succ]
    exact hasIntegralCoeffs_mul ih hf

lemma hasIntegralCoeffs_sum {ι : Type} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (h : ∀ x ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f x)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∑ x ∈ s, f x) := fun I => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => h x hx I

theorem exists_supNorm_pow_sub_subst_map_le (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) [CompleteSpace Q] [Fact p.Prime] [CharP P p]
    [CharP Q p] (hP : Desingularization.AbsorbingWords.SphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) (hbas : ∀ k, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas k))
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i'))
    {e : ℕ} {c0 : ℝ} (hc1 : c0 < 1)
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst (fun m => map i (w m)) g) ≤ c0 := by
  have := charP_polydiscSeries (P := Q) (j := j) (p := p)
  have hc0 := nonneg_of_supNorm_pow_sub_subst_le hrad
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hs := hasSubst_of_constantCoeff_zero hw0
  have hw' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map i (w m)) ∧ constantCoeff (map i (w m)) = 0 := fun m =>
    ⟨Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.hasIntegralCoeffs_map i hi (hw m).1, by rw [constantCoeff_map, (hw m).2, map_zero]⟩
  have hs' := hasSubst_of_constantCoeff_zero fun m => (hw' m).2
  obtain ⟨c, hcb, hfc⟩ := exists_sum_subst_map_eq_of_hasBoundedCoeffs i hi hw hspan hiso hc1 hrad f ⟨1, hf⟩
  have hcI : ∀ k, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c k) := fun k J =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hcb k) J).trans ((supNorm_le_supNorm_sum_subst_map_mul i hi hP honto hw hbas hiso c hcb k).trans (by
      rw [← hfc]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf))
  choose g hg hgc using fun k => hrad (bas k) (hbas k)
  refine ⟨∑ k, c k ^ p ^ e * map i (g k), hasIntegralCoeffs_sum _ _ fun k _ =>
    hasIntegralCoeffs_mul (hasIntegralCoeffs_pow (hcI k) _) (Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.hasIntegralCoeffs_map i hi (hg k)), ?_⟩
  have heq : f ^ p ^ e - subst (fun m => map i (w m)) (∑ k, c k ^ p ^ e * map i (g k)) =
      ∑ k, subst (fun m => map i (w m)) (c k ^ p ^ e) *
        map i (bas k ^ p ^ e - subst w (g k)) := by
    rw [hfc, sum_pow_char_pow, ← coe_substAlgHom hs', map_sum, coe_substAlgHom,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [subst_mul hs', mul_pow, subst_pow hs', map_sub, map_subst hs, map_pow]
    ring
  rw [heq]
  have hrb : ∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bas k ^ p ^ e - subst w (g k)) := fun k =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow ⟨1, hbas k⟩ _) (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw ⟨1, hg k⟩)
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hc0 fun K => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc0 fun k _ => ?_
  classical
  have h1 := Desingularization.NilpotentDerivations.OrderIdeals.hasIntegralCoeffs_subst hw' (hasIntegralCoeffs_pow (hcI k) (p ^ e))
  have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one hc0 h1 (fun I => by
    rw [Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.norm_coeff_map i hi]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hrb k) I).trans (hgc k)) K
  simpa using h2

end
end Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution
