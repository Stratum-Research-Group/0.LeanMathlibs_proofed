import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.QuotientSpanning
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.MonomialDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j d p : ℕ}

lemma isIntegral_mul {f g : series j Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f * g) := by
  classical
  intro I
  simpa using norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma isIntegral_pow {f : series j Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (n : ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f ^ n) := by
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
    exact isIntegral_mul ih hf

lemma isIntegral_sum {ι : Type} (s : Finset ι) (f : ι → series j Q) (h : ∀ x ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f x)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (∑ x ∈ s, f x) := fun I => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => h x hx I

theorem isRadical_quotient (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) [CompleteSpace Q] [Fact p.Prime] [CharP P p]
    [CharP Q p] (hP : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    {w : Fin j → series j P} {bas : Fin d → series j P}
    (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) (hbas : ∀ k, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (bas k))
    (hspan : ∀ f : series j P, IsBounded f → ∃ c : Fin d → series j P, (∀ i, IsBounded (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i,
      supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i'))
    {e : ℕ} {c0 : ℝ} (hc1 : c0 < 1)
    (hrad : ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (f : series j Q) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) :
    ∃ g : series j Q, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ p ^ e - subst (fun m => map i (w m)) g) ≤ c0 := by
  have := charP_powerSeries (P := Q) (j := j) (p := p)
  have hc0 := constant_nonneg hrad
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hs := hasSubst_of_constantCoeff_zero hw0
  have hw' : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map i (w m)) ∧ constantCoeff (map i (w m)) = 0 := fun m =>
    ⟨Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility.isIntegral_map i hi (hw m).1, by rw [constantCoeff_map, (hw m).2, map_zero]⟩
  have hs' := hasSubst_of_constantCoeff_zero fun m => (hw' m).2
  obtain ⟨c, hcb, hfc⟩ := span_quotient_eq_top i hi hw hspan hiso hc1 hrad f ⟨1, hf⟩
  have hcI : ∀ k, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c k) := fun k J =>
    (norm_coeff_le_supNorm (hcb k) J).trans ((norm_quotient_le i hi hP honto hw hbas hiso c hcb k).trans (by
      rw [← hfc]; exact supNorm_le zero_le_one hf))
  choose g hg hgc using fun k => hrad (bas k) (hbas k)
  refine ⟨∑ k, c k ^ p ^ e * map i (g k), isIntegral_sum _ _ fun k _ =>
    isIntegral_mul (isIntegral_pow (hcI k) _) (Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility.isIntegral_map i hi (hg k)), ?_⟩
  have heq : f ^ p ^ e - subst (fun m => map i (w m)) (∑ k, c k ^ p ^ e * map i (g k)) =
      ∑ k, subst (fun m => map i (w m)) (c k ^ p ^ e) *
        map i (bas k ^ p ^ e - subst w (g k)) := by
    rw [hfc, sum_pow_char_pow, ← coe_substAlgHom hs', map_sum, coe_substAlgHom,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [subst_mul hs', mul_pow, subst_pow hs', map_sub, map_subst hs, map_pow]
    ring
  rw [heq]
  have hrb : ∀ k, IsBounded (bas k ^ p ^ e - subst w (g k)) := fun k =>
    hasBoundedCoeffs_sub (hasBoundedCoeffs_pow ⟨1, hbas k⟩ _) (InitialFormDecomposition.isBounded_subst hw ⟨1, hg k⟩)
  refine supNorm_le hc0 fun K => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc0 fun k _ => ?_
  classical
  have h1 := InitialFormDecomposition.isIntegral_subst hw' (isIntegral_pow (hcI k) (p ^ e))
  have := norm_coeff_mul_le zero_le_one hc0 h1 (fun I => by
    rw [Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility.norm_coeff_map i hi]; exact (norm_coeff_le_supNorm (hrb k) I).trans (hgc k)) K
  simpa using this

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.MonomialDecomposition
