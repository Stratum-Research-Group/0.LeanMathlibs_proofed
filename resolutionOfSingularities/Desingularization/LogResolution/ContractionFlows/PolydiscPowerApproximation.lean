import Desingularization.LogResolution.ContractionFlows.MonomialSubstitution
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d p : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma charP_polydiscSeries [CharP P p] : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p :=
  charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).injective p

lemma hasIntegralCoeffs_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma nonneg_of_supNorm_pow_sub_subst_le {e : ℕ} {c0 : ℝ}
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c0) :
    0 ≤ c0 := by
  obtain ⟨g, -, hg⟩ := hrad 0 (fun I => by simp)
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans hg

lemma exists_decomposition_supNorm_le
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i'))
    {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h) : ∃ a : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) ∧
      h = ∑ i, subst w (a i) * bas i ∧ ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (a i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm h := by
  obtain ⟨a, ha, rfl⟩ := hspan h hh
  exact ⟨a, ha, rfl, hiso a ha⟩

lemma exists_X_pow_sub_subst_supNorm_le (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) [Fact p.Prime] {e : ℕ} {c0 : ℝ}
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (m : Fin j) : ∃ gp : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs gp ∧ constantCoeff gp = 0 ∧
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ e - subst w gp) ∧ Desingularization.NonarchimedeanAnalysis.supNorm ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ e - subst w gp) ≤ c0 := by
  have hc0 := nonneg_of_supNorm_pow_sub_subst_le hrad
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hs := hasSubst_of_constantCoeff_zero hw0
  obtain ⟨g, hg, hgc⟩ := hrad (X m) (hasIntegralCoeffs_X m)
  have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hg⟩
  refine ⟨g - C (constantCoeff g), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hgb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), by simp, ?_, ?_⟩
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) _) (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hgb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)))
  have hrb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ e - subst w g) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) _) (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw hgb)
  have e1 : (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ e - subst w (g - C (constantCoeff g)) =
      ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ e - subst w g) + C (constantCoeff g) := by
    rw [subst_sub hs, subst_C]; ring
  rw [e1]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hc0 fun K => ?_
  by_cases hK : K = 0
  · subst hK
    have hpe : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [coeff_zero_eq_constantCoeff_apply, map_add, map_sub, map_pow, constantCoeff_X,
      zero_pow hpe, Desingularization.NilpotentDerivations.OrderIdeals.constantCoeff_subst_of_constantCoeff_eq_zero hw0, constantCoeff_C]
    simpa using hc0
  · rw [map_add, coeff_C, if_neg hK, add_zero]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hrb K).trans hgc

lemma norm_coeff_coord_monomial_le_pow (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) [Fact p.Prime] [CharP P p]
    {e : ℕ} {c0 : ℝ}
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i'))
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (cI : (Fin j →₀ ℕ) → Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hcb : ∀ I k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (cI I k))
    (hcI : ∀ I, (monomial I 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ k, subst w (cI I k) * bas k)
    (t : ℕ) (J : Fin j →₀ ℕ) (hJ : J.degree < p ^ t) (I : Fin j →₀ ℕ) (m : Fin j)
    (hI : p ^ e * p ^ t ≤ I m) (k : Fin d) : ‖coeff J (cI I k)‖ ≤ c0 ^ p ^ t := by
  classical
  have := charP_polydiscSeries (P := P) (j := j) (p := p)
  have hc0 := nonneg_of_supNorm_pow_sub_subst_le hrad
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hs := hasSubst_of_constantCoeff_zero hw0
  obtain ⟨gp, hgb, hg0, hrb, hr⟩ := exists_X_pow_sub_subst_supNorm_le hw hrad m
  set r' := (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ e - subst w gp with hr'
  set T := p ^ e * p ^ t with hT
  set I' := I - Finsupp.single m T with hI'
  have hIeq : I = Finsupp.single m T + I' := by
    rw [hI', add_tsub_cancel_of_le]; exact Finsupp.single_le_iff.2 hI
  have hmon : (monomial I 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (X m) ^ T * monomial I' 1 := by
    rw [X_pow_eq, monomial_mul_monomial, one_mul, ← hIeq]
  have hXT : (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ T = subst w (gp ^ p ^ t) + r' ^ p ^ t := by
    have : (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p ^ e = subst w gp + r' := by rw [hr']; ring
    rw [hT, pow_mul, this, add_pow_char_pow, subst_pow hs]
  have hmb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomial I' 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ⟨1, fun K => by
    rw [coeff_monomial]; split_ifs <;> simp⟩
  have hmN : Desingularization.NonarchimedeanAnalysis.supNorm (monomial I' 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun K => by
    rw [coeff_monomial]; split_ifs <;> simp
  obtain ⟨a, ha, haeq, hale⟩ := exists_decomposition_supNorm_le hspan hiso (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hrb (p ^ t)) hmb)
  have hasmall : ∀ k, Desingularization.NonarchimedeanAnalysis.supNorm (a k) ≤ c0 ^ p ^ t := fun k => by
    refine (hale k).trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hrb _) hmb).trans ?_)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hrb]
    calc Desingularization.NonarchimedeanAnalysis.supNorm r' ^ p ^ t * Desingularization.NonarchimedeanAnalysis.supNorm (monomial I' 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ c0 ^ p ^ t * 1 :=
          mul_le_mul (pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hr _) hmN (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
            (pow_nonneg hc0 _)
      _ = _ := mul_one _
  have hMonomialEq : (monomial I 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      ∑ k, subst w (gp ^ p ^ t * cI I' k + a k) * bas k := by
    rw [hmon, hXT, add_mul, haeq, hcI I', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [subst_add hs, subst_mul hs]; ring
  have hb2 : ∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (gp ^ p ^ t * cI I' k + a k) := fun k =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hgb _) (hcb I' k)) (ha k)
  have heq := eq_of_sum_subst_mul_eq hw0 hiso (hcb I) hb2 ((hcI I).symm.trans hMonomialEq)
  rw [heq]
  have hsupp : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (p ^ t) (gp ^ p ^ t * cI I' k) := by
    have h1 := ((hasOrderAtLeast_one_of_constantCoeff_eq_zero hg0).pow (p ^ t)).mul (show Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 0 (cI I' k) from
      fun J hJ => absurd hJ (Nat.not_lt_zero _))
    simpa using h1
  show ‖coeff J (gp ^ p ^ t * cI I' k + a k)‖ ≤ _
  rw [map_add, hsupp J hJ, zero_add]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (ha k) J).trans (hasmall k)

theorem finite_setOf_le_norm_coeff_coord_monomial (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) [Fact p.Prime] [CharP P p]
    {e : ℕ} {c0 : ℝ} (hc1 : c0 < 1)
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i'))
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (cI : (Fin j →₀ ℕ) → Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hcb : ∀ I k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (cI I k))
    (hcI : ∀ I, (monomial I 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ k, subst w (cI I k) * bas k)
    (k : Fin d) (J : Fin j →₀ ℕ) (ε : ℝ) (hε : 0 < ε) :
    {I | ε ≤ ‖coeff J (cI I k)‖}.Finite := by
  have hc0 := nonneg_of_supNorm_pow_sub_subst_le hrad
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one hε hc1
  set t := max J.degree n0 with ht
  have hpt : t < p ^ t := Nat.lt_pow_self hp
  have hJ : J.degree < p ^ t := lt_of_le_of_lt (le_max_left _ _) hpt
  have hsmall : c0 ^ p ^ t < ε :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hc0 hc1.le (by omega)) hn0
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (j * (p ^ e * p ^ t))).subset fun I hI => ?_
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
  have := norm_coeff_coord_monomial_le_pow hw hspan hiso hrad cI hcb hcI t J hJ I m hm k
  linarith

end
end Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution
