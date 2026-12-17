import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.QuotientPoints
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SupNormSubstitution
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoordinateDecomposition
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientMap
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.MonomialDecomposition

section
variable {R : Type u} [CommRing R] {j d : ℕ}

noncomputable abbrev monomialAlgebra (a : Fin j → MvPowerSeries (Fin j) R) (e : Fin j →₀ ℕ) :
    MvPowerSeries (Fin j) R := e.prod fun s n => a s ^ n

lemma finite_monomials (a : Fin j → MvPowerSeries (Fin j) R) (ha : ∀ m, constantCoeff (a m) = 0)
    (K : Fin j →₀ ℕ) : (Function.support fun e : Fin j →₀ ℕ => coeff K (monomialAlgebra a e)).Finite := by
  have h := coeff_subst_finite (hasSubst_of_constantCoeff_zero ha)
    (fun _ => (1 : R) : MvPowerSeries (Fin j) R) K
  refine Set.Finite.subset h fun e he => ?_
  simp only [Function.mem_support, ne_eq] at he ⊢
  intro h0
  apply he
  have h1 : coeff e (fun _ => (1 : R) : MvPowerSeries (Fin j) R) = 1 := rfl
  rw [h1, one_smul] at h0
  exact h0

theorem coeff_eq (a : Fin j → MvPowerSeries (Fin j) R) (ha : ∀ m, constantCoeff (a m) = 0)
    (b : Fin d → MvPowerSeries (Fin j) R) (K : Fin j →₀ ℕ) :
    ∃ (D : Finset (Fin j →₀ ℕ)) (β : Fin d → (Fin j →₀ ℕ) → R), ∀ c : Fin d → MvPowerSeries (Fin j) R,
      coeff K (∑ k, subst a (c k) * b k) = ∑ k, ∑ e ∈ D, coeff e (c k) * β k e := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha
  let D : Finset (Fin j →₀ ℕ) :=
    (Finset.HasAntidiagonal.antidiagonal K).biUnion fun q => (finite_monomials a ha q.1).toFinset
  refine ⟨D, fun k e => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal K, coeff q.1 (monomialAlgebra a e) * coeff q.2 (b k),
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
    have hne : coeff q.1 (monomialAlgebra a e) ≠ 0 := fun h0 => he (by simp only [monomialAlgebra] at h0; rw [h0, smul_zero])
    simp only [D, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion]
    exact ⟨q, hq, by simpa using hne⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ} {w : Fin j → series j P}
  {bas : Fin d → series j P}

theorem decomposition_unique (hw : ∀ m, constantCoeff (w m) = 0)
    (hiso : ∀ c : Fin d → series j P, (∀ i, IsBounded (c i)) → ∀ i,
      supNorm (c i) ≤ supNorm (∑ i', subst w (c i') * bas i'))
    {a b : Fin d → series j P} (ha : ∀ i, IsBounded (a i)) (hb : ∀ i, IsBounded (b i))
    (h : ∑ i, subst w (a i) * bas i = ∑ i, subst w (b i) * bas i) : a = b := by
  have hs := hasSubst_of_constantCoeff_zero hw
  funext i
  have h0 : ∑ i', subst w (a i' - b i') * bas i' = 0 := by
    simp_rw [subst_sub hs, sub_mul]
    rw [Finset.sum_sub_distrib, h, sub_self]
  have := hiso (fun i => a i - b i) (fun i => hasBoundedCoeffs_sub (ha i) (hb i)) i
  rw [h0, supNorm_zero] at this
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sub (ha i) (hb i)) (le_antisymm this (supNorm_nonneg _)))

end

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma support_eq_singleton_of_constant {g : series j P} (hg : constantCoeff g = 0) : support 1 g := by
  intro J hJ
  have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
  subst this; simpa using hg

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.MonomialDecomposition
