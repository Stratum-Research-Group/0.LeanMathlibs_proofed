import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.MonomialDecompositionUniqueness
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.MonomialDecomposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d p : ℕ} {w : Fin j → series j P}
  {bas : Fin d → series j P}

lemma charP_powerSeries [CharP P p] : CharP (series j P) p :=
  charP_of_injective_algebraMap (algebraMap P (series j P)).injective p

lemma isIntegral_X (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j P) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

lemma constant_nonneg {e : ℕ} {c0 : ℝ}
    (hrad : ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ p ^ e - subst w g) ≤ c0) :
    0 ≤ c0 := by
  obtain ⟨g, -, hg⟩ := hrad 0 (fun I => by simp)
  exact (supNorm_nonneg _).trans hg

lemma norm_decomposition_le
    (hspan : ∀ f : series j P, IsBounded f → ∃ c : Fin d → series j P, (∀ i, IsBounded (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i,
      supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i'))
    {h : series j P} (hh : IsBounded h) : ∃ a : Fin d → series j P, (∀ i, IsBounded (a i)) ∧
      h = ∑ i, subst w (a i) * bas i ∧ ∀ i, supNorm (a i) ≤ supNorm h := by
  obtain ⟨a, ha, rfl⟩ := hspan h hh
  exact ⟨a, ha, rfl, hiso a ha⟩

lemma X_pow_eq_mul_add (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) [Fact p.Prime] {e : ℕ} {c0 : ℝ}
    (hrad : ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (m : Fin j) : ∃ gp : series j P, IsBounded gp ∧ constantCoeff gp = 0 ∧
      IsBounded ((X m : series j P) ^ p ^ e - subst w gp) ∧ supNorm ((X m : series j P) ^ p ^ e - subst w gp) ≤ c0 := by
  have hc0 := constant_nonneg hrad
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hs := hasSubst_of_constantCoeff_zero hw0
  obtain ⟨g, hg, hgc⟩ := hrad (X m) (isIntegral_X m)
  have hgb : IsBounded g := ⟨1, hg⟩
  refine ⟨g - C (constantCoeff g), hasBoundedCoeffs_sub hgb (hasBoundedCoeffs_C _), by simp, ?_, ?_⟩
  · exact hasBoundedCoeffs_sub (hasBoundedCoeffs_pow (hasBoundedCoeffs_X m) _) (InitialFormDecomposition.isBounded_subst hw (hasBoundedCoeffs_sub hgb (hasBoundedCoeffs_C _)))
  have hrb : IsBounded ((X m : series j P) ^ p ^ e - subst w g) :=
    hasBoundedCoeffs_sub (hasBoundedCoeffs_pow (hasBoundedCoeffs_X m) _) (InitialFormDecomposition.isBounded_subst hw hgb)
  have e1 : (X m : series j P) ^ p ^ e - subst w (g - C (constantCoeff g)) =
      ((X m : series j P) ^ p ^ e - subst w g) + C (constantCoeff g) := by
    rw [subst_sub hs, subst_C]; ring
  rw [e1]
  refine supNorm_le hc0 fun K => ?_
  by_cases hK : K = 0
  · subst hK
    have hpe : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [coeff_zero_eq_constantCoeff_apply, map_add, map_sub, map_pow, constantCoeff_X,
      zero_pow hpe, InitialFormDecomposition.constantCoeff_subst hw0, constantCoeff_C]
    simpa using hc0
  · rw [map_add, coeff_C, if_neg hK, add_zero]
    exact (norm_coeff_le_supNorm hrb K).trans hgc

lemma norm_le_of_ge (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) [Fact p.Prime] [CharP P p]
    {e : ℕ} {c0 : ℝ}
    (hspan : ∀ f : series j P, IsBounded f → ∃ c : Fin d → series j P, (∀ i, IsBounded (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i,
      supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i'))
    (hrad : ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (cI : (Fin j →₀ ℕ) → Fin d → series j P) (hcb : ∀ I k, IsBounded (cI I k))
    (hcI : ∀ I, (MvPowerSeries.monomial I 1 : series j P) = ∑ k, subst w (cI I k) * bas k)
    (t : ℕ) (J : Fin j →₀ ℕ) (hJ : J.degree < p ^ t) (I : Fin j →₀ ℕ) (m : Fin j)
    (hI : p ^ e * p ^ t ≤ I m) (k : Fin d) : ‖coeff J (cI I k)‖ ≤ c0 ^ p ^ t := by
  classical
  have := charP_powerSeries (P := P) (j := j) (p := p)
  have hc0 := constant_nonneg hrad
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hs := hasSubst_of_constantCoeff_zero hw0
  obtain ⟨gp, hgb, hg0, hrb, hr⟩ := X_pow_eq_mul_add hw hrad m
  set r' := (X m : series j P) ^ p ^ e - subst w gp with hr'
  set T := p ^ e * p ^ t with hT
  set I' := I - Finsupp.single m T with hI'
  have hIeq : I = Finsupp.single m T + I' := by
    rw [hI', add_tsub_cancel_of_le]; exact Finsupp.single_le_iff.2 hI
  have hmon : (MvPowerSeries.monomial I 1 : series j P) = (X m) ^ T * MvPowerSeries.monomial I' 1 := by
    rw [X_pow_eq, monomial_mul_monomial, one_mul, ← hIeq]
  have hXT : (X m : series j P) ^ T = subst w (gp ^ p ^ t) + r' ^ p ^ t := by
    have : (X m : series j P) ^ p ^ e = subst w gp + r' := by rw [hr']; ring
    rw [hT, pow_mul, this, add_pow_char_pow, subst_pow hs]
  have hmb : IsBounded (MvPowerSeries.monomial I' 1 : series j P) := ⟨1, fun K => by
    rw [coeff_monomial]; split_ifs <;> simp⟩
  have hmN : supNorm (MvPowerSeries.monomial I' 1 : series j P) ≤ 1 := supNorm_le zero_le_one fun K => by
    rw [coeff_monomial]; split_ifs <;> simp
  obtain ⟨a, ha, haeq, hale⟩ := norm_decomposition_le hspan hiso (hasBoundedCoeffs_mul (hasBoundedCoeffs_pow hrb (p ^ t)) hmb)
  have hasmall : ∀ k, supNorm (a k) ≤ c0 ^ p ^ t := fun k => by
    refine (hale k).trans ((supNorm_mul_le (hasBoundedCoeffs_pow hrb _) hmb).trans ?_)
    rw [supNorm_pow hrb]
    calc supNorm r' ^ p ^ t * supNorm (MvPowerSeries.monomial I' 1 : series j P) ≤ c0 ^ p ^ t * 1 :=
          mul_le_mul (pow_le_pow_left₀ (supNorm_nonneg _) hr _) hmN (supNorm_nonneg _)
            (pow_nonneg hc0 _)
      _ = _ := mul_one _
  have hMonomialEq : (MvPowerSeries.monomial I 1 : series j P) =
      ∑ k, subst w (gp ^ p ^ t * cI I' k + a k) * bas k := by
    rw [hmon, hXT, add_mul, haeq, hcI I', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [subst_add hs, subst_mul hs]; ring
  have hb2 : ∀ k, IsBounded (gp ^ p ^ t * cI I' k + a k) := fun k =>
    hasBoundedCoeffs_add (hasBoundedCoeffs_mul (hasBoundedCoeffs_pow hgb _) (hcb I' k)) (ha k)
  have heq := decomposition_unique hw0 hiso (hcb I) hb2 ((hcI I).symm.trans hMonomialEq)
  rw [heq]
  have hsupp : support (p ^ t) (gp ^ p ^ t * cI I' k) := by
    have h1 := ((support_eq_singleton_of_constant hg0).pow (p ^ t)).mul (show support 0 (cI I' k) from
      fun J hJ => absurd hJ (Nat.not_lt_zero _))
    simpa using h1
  show ‖coeff J (gp ^ p ^ t * cI I' k + a k)‖ ≤ _
  rw [map_add, hsupp J hJ, zero_add]
  exact (norm_coeff_le_supNorm (ha k) J).trans (hasmall k)

theorem tendsto_coeff_zero (hw : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m) ∧ constantCoeff (w m) = 0) [Fact p.Prime] [CharP P p]
    {e : ℕ} {c0 : ℝ} (hc1 : c0 < 1)
    (hspan : ∀ f : series j P, IsBounded f → ∃ c : Fin d → series j P, (∀ i, IsBounded (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i,
      supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i'))
    (hrad : ∀ f : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → ∃ g : series j P, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g ∧ supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (cI : (Fin j →₀ ℕ) → Fin d → series j P) (hcb : ∀ I k, IsBounded (cI I k))
    (hcI : ∀ I, (MvPowerSeries.monomial I 1 : series j P) = ∑ k, subst w (cI I k) * bas k)
    (k : Fin d) (J : Fin j →₀ ℕ) (ε : ℝ) (hε : 0 < ε) :
    {I | ε ≤ ‖coeff J (cI I k)‖}.Finite := by
  have hc0 := constant_nonneg hrad
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hε hc1
  set t := max J.degree n0 with ht
  have hpt : t < p ^ t := Nat.lt_pow_self hp
  have hJ : J.degree < p ^ t := lt_of_le_of_lt (le_max_left _ _) hpt
  have hsmall : c0 ^ p ^ t < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hc0 hc1.le (by omega)) hn0
  refine (finite_setOf_degree_le (j * (p ^ e * p ^ t))).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq] at hI ⊢
  by_contra hdeg
  have hex : ∃ m, p ^ e * p ^ t ≤ I m := by
    by_contra hno
    push Not at hno
    apply hdeg
    rw [Finsupp.degree_eq_sum]
    calc ∑ m, I m ≤ ∑ _m : Fin j, p ^ e * p ^ t := Finset.sum_le_sum fun m _ => (hno m).le
      _ = j * (p ^ e * p ^ t) := by simp
  obtain ⟨m, hm⟩ := hex
  have := norm_le_of_ge hw hspan hiso hrad cI hcb hcI t J hJ I m hm k
  linarith

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.MonomialDecomposition
