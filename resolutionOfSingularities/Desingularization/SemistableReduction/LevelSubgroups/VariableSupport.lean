import Desingularization.SemistableReduction.LevelSubgroups.VirtualCoordinates
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TangentSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity

section
variable {σ : Type} {R : Type u} [CommRing R]

lemma onlyIn_mul {S : Set σ} {f g : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset S g) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (f * g) := by
  classical
  intro J hJ m hm
  rw [coeff_mul] at hJ
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  have h1 := left_ne_zero_of_mul hne
  have h2 := right_ne_zero_of_mul hne
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [← hx'] at hm
  rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
  · exact hf _ h1 m h
  · exact hg _ h2 m h

lemma onlyIn_one (S : Set σ) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (1 : MvPowerSeries σ R) := by
  classical
  intro J hJ m hm
  rw [coeff_one] at hJ
  split_ifs at hJ with h0
  · subst h0; simp at hm
  · exact absurd rfl hJ

lemma onlyIn_pow {S : Set σ} {f : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (e : ℕ) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (f ^ e) := by
  induction e with
  | zero => rw [pow_zero]; exact onlyIn_one S
  | succ e ih => rw [pow_succ]; exact onlyIn_mul ih hf

lemma onlyIn_C_add_X {S : Set σ} (c : R) {m : σ} (hm : m ∈ S) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (C c + X m : MvPowerSeries σ R) := by
  classical
  intro J hJ l hl
  rw [map_add, coeff_C, coeff_X] at hJ
  by_cases h0 : J = 0
  · subst h0; simp at hl
  · rw [if_neg h0, zero_add] at hJ
    split_ifs at hJ with h1
    · subst h1
      have := Finsupp.support_single_subset hl
      rw [Finset.mem_singleton] at this
      rw [this]; exact hm
    · exact absurd rfl hJ

end

section
variable {P : Type u} [NormedField P] {n : ℕ}

lemma onlyIn_cmp_C_add_X {S : Set (Fin n)} (a : Fin n → P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => C (a l) + X l) f) := by
  intro J hJ m hm
  by_contra hmS
  apply hJ
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine (tsum_congr fun I => ?_).trans tsum_zero
  by_cases hI : coeff I f = 0
  · rw [hI, zero_mul]
  · have hIS := hf I hI
    have hmono : Desingularization.NonarchimedeanAnalysis.VarsSubset S (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun l => C (a l) + X l) I) := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
      refine Finset.prod_induction _ (Desingularization.NonarchimedeanAnalysis.VarsSubset S) (fun _ _ => onlyIn_mul) (onlyIn_one S) fun x hx => ?_
      exact onlyIn_pow (onlyIn_C_add_X _ (hIS x hx)) _
    by_contra hne
    exact hmS (hmono J (right_ne_zero_of_mul hne) m hm)

end

end Desingularization.SemistableReduction.AnalyticFrames.TangentSubstitution
