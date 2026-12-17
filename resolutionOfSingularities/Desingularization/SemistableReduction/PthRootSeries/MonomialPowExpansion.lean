import Desingularization.SemistableReduction.PthRootSeries.QuotientBaseChange
import Desingularization.ReductionOrder.AdmissibleSubst
import Desingularization.SemistableReduction.PthRootSeries.RemainderDecomposition
import Desingularization.SemistableReduction.TaylorPolydiscs.IsometricCoefficientMap
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.MonomialPowerDecomposition

section
variable {R : Type u} [CommRing R] {j d : ℕ}

noncomputable abbrev monomialPow (a : Fin j → MvPowerSeries (Fin j) R) (e : Fin j →₀ ℕ) :
    MvPowerSeries (Fin j) R := e.prod fun s n => a s ^ n

lemma finite_support_coeff_monomialPow (a : Fin j → MvPowerSeries (Fin j) R) (ha : ∀ m, constantCoeff (a m) = 0)
    (K : Fin j →₀ ℕ) : (Function.support fun e : Fin j →₀ ℕ => coeff K (monomialPow a e)).Finite := by
  have h := coeff_subst_finite (hasSubst_of_constantCoeff_zero ha)
    (fun _ => (1 : R) : MvPowerSeries (Fin j) R) K
  refine Set.Finite.subset h fun e he => ?_
  simp only [Function.mem_support, ne_eq] at he ⊢
  intro h0
  apply he
  have h1 : coeff e (fun _ => (1 : R) : MvPowerSeries (Fin j) R) = 1 := rfl
  rw [h1, one_smul] at h0
  exact h0

theorem exists_coeff_sum_subst_mul_eq_sum_coeff (a : Fin j → MvPowerSeries (Fin j) R) (ha : ∀ m, constantCoeff (a m) = 0)
    (b : Fin d → MvPowerSeries (Fin j) R) (K : Fin j →₀ ℕ) :
    ∃ (D : Finset (Fin j →₀ ℕ)) (β : Fin d → (Fin j →₀ ℕ) → R), ∀ c : Fin d → MvPowerSeries (Fin j) R,
      coeff K (∑ k, subst a (c k) * b k) = ∑ k, ∑ e ∈ D, coeff e (c k) * β k e := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha
  let D : Finset (Fin j →₀ ℕ) :=
    (Finset.HasAntidiagonal.antidiagonal K).biUnion fun q => (finite_support_coeff_monomialPow a ha q.1).toFinset
  refine ⟨D, fun k e => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal K, coeff q.1 (monomialPow a e) * coeff q.2 (b k),
    fun c => ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [coeff_subst hs, finsum_eq_sum_of_support_subset _ (s := D) ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_eq_mul]; ring
  · intro e he
    simp only [Function.mem_support, ne_eq] at he
    have hne : coeff q.1 (monomialPow a e) ≠ 0 := fun h0 => he (by simp only [monomialPow] at h0; rw [h0, smul_zero])
    simp only [D, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion]
    exact ⟨q, hq, by simpa using hne⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

theorem eq_of_sum_subst_mul_eq (hw : ∀ m, constantCoeff (w m) = 0)
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i'))
    {a b : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (b i))
    (h : ∑ i, subst w (a i) * bas i = ∑ i, subst w (b i) * bas i) : a = b := by
  have hs := hasSubst_of_constantCoeff_zero hw
  funext i
  have h0 : ∑ i', subst w (a i' - b i') * bas i' = 0 := by
    simp_rw [subst_sub hs, sub_mul]
    rw [Finset.sum_sub_distrib, h, sub_self]
  have := hiso (fun i => a i - b i) (fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (ha i) (hb i)) i
  rw [h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
  exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (ha i) (hb i)) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)))

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma supp_one_of_constantCoeff_eq_zero {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : constantCoeff g = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := by
  intro J hJ
  have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
  subst this; simpa using hg

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.MonomialPowerDecomposition
