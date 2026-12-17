import Desingularization.SemistableReduction.TaylorPolydiscs.IsometricCoefficientMap
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]
  [CharP P p] [PerfectRing P p]

noncomputable def exponentFinsupp (I : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

@[simp] lemma exponentFinsupp_apply (I : Fin j → Fin p) (m : Fin j) : exponentFinsupp I m = (I m : ℕ) := rfl

noncomputable def monomialOfExponent (I : Fin j → Fin p) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := ∏ m, X m ^ (I m : ℕ)

lemma monomialOfExponent_eq (I : Fin j → Fin p) : (monomialOfExponent I : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = monomial (exponentFinsupp I) 1 := by
  classical
  unfold monomialOfExponent
  simp_rw [X_pow_eq]
  have key : ∀ s : Finset (Fin j),
      (∏ m ∈ s, (monomial (Finsupp.single m (I m : ℕ)) (1 : P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
        monomial (∑ m ∈ s, Finsupp.single m (I m : ℕ)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, monomial_mul_monomial, Finset.sum_insert ha, one_mul]
  have hs : ∑ m, Finsupp.single m (I m : ℕ) = exponentFinsupp I := by
    ext m
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [key, hs]

lemma norm_coeff_expand_le {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {C : ℝ} (hC : 0 ≤ C) (hh : ∀ K, ‖coeff K h‖ ≤ C) (L : Fin j →₀ ℕ) :
    ‖coeff L (expand p hp.out.ne_zero h)‖ ≤ C := by
  by_cases hd : ∀ m, p ∣ L m
  · have hL : L = p • (Finsupp.equivFunOnFinite.symm fun m => L m / p) := by
      ext m
      simp [Nat.mul_div_cancel' (hd m)]
    rw [hL, coeff_expand_smul]
    exact hh _
  · push Not at hd
    obtain ⟨m, hm⟩ := hd
    rw [coeff_expand_of_not_dvd p hp.out.ne_zero h hm, norm_zero]
    exact hC

theorem exists_eq_sum_monomial_mul_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ a : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
    (∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a I) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (a I) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm f) ∧ f = ∑ I, monomialOfExponent I * a I ^ p := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have : ExpChar P p := ExpChar.prime hp.out
  let h : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I K => coeff (exponentFinsupp I + p • K) f
  have hh : ∀ I K, coeff K (h I) = coeff (exponentFinsupp I + p • K) f := fun I K => rfl
  let a : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => map ((frobeniusEquiv P p).symm : P →+* P) (h I)
  have hpow : ∀ I, a I ^ p = expand p hp0 (h I) := by
    intro I
    rw [← map_frobenius_expand p hp0 (f := a I), map_expand, map_map]
    have hc : (frobenius P p).comp ((frobeniusEquiv P p).symm : P →+* P) = RingHom.id P := by
      ext x
      exact frobenius_apply_frobeniusEquiv_symm P p x
    rw [hc, map_id]
    rfl
  have hS : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have hb : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a I) := by
    intro I
    refine ⟨max 1 (Desingularization.NonarchimedeanAnalysis.supNorm f), fun K => ?_⟩
    set y := (frobeniusEquiv P p).symm (coeff K (h I))
    have hy : coeff K (a I) = y := by simp [a, coeff_map, y]
    rw [hy]
    by_cases h1 : ‖y‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      refine le_trans ?_ (le_max_right _ _)
      have hyp : ‖y‖ ^ p = ‖coeff K (h I)‖ := by
        rw [← norm_pow]
        congr 1
        exact frobeniusEquiv_symm_pow_p P p _
      calc ‖y‖ ≤ ‖y‖ ^ p := le_self_pow₀ h1.le hp0
        _ = _ := hyp
        _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _
  refine ⟨a, fun I => ⟨hb I, ?_⟩, ?_⟩
  · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow (hb I), hpow]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hS (norm_coeff_expand_le hS (fun K => by rw [hh]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _))
  · ext J
    rw [map_sum]
    simp_rw [hpow, monomialOfExponent_eq, coeff_monomial_mul]
    let I₀ : Fin j → Fin p := fun m => ⟨J m % p, Nat.mod_lt _ hp.out.pos⟩
    let K₀ : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => J m / p
    have hJ : exponentFinsupp I₀ + p • K₀ = J := by
      ext m
      simp [I₀, K₀, Nat.mod_add_div]
    rw [Finset.sum_eq_single I₀]
    · have hle : exponentFinsupp I₀ ≤ J := by
        rw [← hJ]
        exact le_self_add
      rw [if_pos hle, one_mul]
      have hsub : J - exponentFinsupp I₀ = p • K₀ := by rw [← hJ, add_tsub_cancel_left]
      rw [hsub, coeff_expand_smul, hh, hJ]
    · intro I _ hI
      split_ifs with hle
      · have hex : ∃ m, ¬ p ∣ (J - exponentFinsupp I) m := by
          by_contra hc
          push Not at hc
          apply hI
          funext m
          apply Fin.ext
          have h1 := hc m
          rw [Finsupp.tsub_apply, exponentFinsupp_apply] at h1
          have h2 : (I m : ℕ) ≤ J m := by
            have := hle m
            simpa using this
          have h3 : (I m : ℕ) < p := (I m).2
          show (I m : ℕ) = J m % p
          have h4 : (I m : ℕ) % p = J m % p := (Nat.modEq_iff_dvd' h2).mpr h1
          rwa [Nat.mod_eq_of_lt h3] at h4
        obtain ⟨m, hm⟩ := hex
        rw [coeff_expand_of_not_dvd p hp0 _ hm, mul_zero]
      · rfl
    · intro h'
      exact absurd (Finset.mem_univ _) h'

end
end Desingularization.SemistableReduction.UniversalPolydiscs.AdmissibleSubstitutions
