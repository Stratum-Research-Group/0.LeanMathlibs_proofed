import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
import Desingularization.CompleteValuedFields.VanishesBelowDegree
import Desingularization.LogResolution.ContractionFlows.BaseFiberSubstitution
import Desingularization.LogResolution.ContractionFlows.IndependenceOfVariable
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem eq_baseToAll_fiberCoeff_zero (hj : j + 1 ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
    (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j + 1} f) : f = DeckTransformations.baseToAll hj (DeckTransformations.fiberCoeff hj f 0) := by
  classical
  ext I
  rw [coeff_baseToAll]
  split_ifs with hv
  · rw [coeff_fiberCoeff]; congr 1; rw [← hv, joinExponent_basePart_fiberPart]
  · by_contra hne
    apply hv
    ext y
    rw [fiberPart_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hy
    have := hf I hne y.1 (Finsupp.mem_support_iff.2 hy)
    have := y.2; simp only [Set.mem_setOf_eq] at *; omega

theorem subst_baseToAll {m : ℕ} (hj : j ≤ n) (τ : Fin n → MvPowerSeries (Fin m) P)
    (hτ : ∀ i, constantCoeff (τ i) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst τ (DeckTransformations.baseToAll hj f) = subst (fun l => τ (Fin.castLE hj l)) f := by
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_X_castLE hj) (hasSubst_of_constantCoeff_zero hτ)]
  congr 1; funext l; rw [subst_X (hasSubst_of_constantCoeff_zero hτ)]

theorem subst_baseFiberPowSubst_baseToAll (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) :
    subst (baseFiberPowSubst hj c q) (DeckTransformations.baseToAll hj g) = DeckTransformations.baseToAll hj (subst c g) := by
  have hs := hasSubst_baseFiberPowSubst hj c q hq hc0
  rw [subst_baseToAll hj _ (fun m => by
    have := hs.const_coeff m
    exact (isNilpotent_iff_eq_zero.1 this)) g]
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc0) (hasSubst_X_castLE hj)]
  congr 1; funext l; rw [baseFiberPowSubst_castLE]; rfl

theorem varsSubset_baseToAll_of_varsSubset_ne_last (hj : j + 1 ≤ n) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P)
    (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset {l : Fin (j + 1) | l ≠ Fin.last j} g) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (DeckTransformations.baseToAll hj g) := by
  classical
  intro I hI m hm
  rw [coeff_baseToAll] at hI
  split_ifs at hI with hv
  · simp only [Set.mem_setOf_eq]
    by_cases hmj : (m : ℕ) < j + 1
    · have hb : basePart hj I ⟨m, hmj⟩ ≠ 0 := by
        rw [basePart_apply]; exact Finsupp.mem_support_iff.1 hm
      have := hg _ hI ⟨m, hmj⟩ (Finsupp.mem_support_iff.2 hb)
      simp only [Set.mem_setOf_eq, ne_eq, Fin.ext_iff, Fin.val_last] at this
      omega
    · exfalso
      have h1 : fiberPart (j := j + 1) I ⟨m, by omega⟩ = I m := fiberPart_apply I _
      rw [hv] at h1
      exact Finsupp.mem_support_iff.1 hm h1.symm
  · exact absurd rfl hI

theorem hasBoundedCoeffs_baseToAll (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseToAll hj g) := by
  classical
  obtain ⟨B, hB⟩ := hg
  refine ⟨max B 0, fun I => ?_⟩
  rw [coeff_baseToAll]; split_ifs
  · exact (hB _).trans (le_max_left _ _)
  · simp
end

section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [CharP P p] {m : ℕ}

theorem isKilledByHasseDerivatives_pow (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P →ₐ[P] MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) (i : Fin m) (N : ℕ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    IsKilledByHasseDerivatives T i (p ^ N) (g ^ p ^ N) := by
  intro n' h0 h1
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p := charP_mvPowerSeries
  rw [map_pow, pow_pow_eq_expand_map_iterateFrobenius (p := p) N]
  refine coeff_expand_of_not_dvd (p ^ N) (pow_ne_zero N hp.out.ne_zero) _ (i := i) ?_
  rw [Finsupp.single_eq_same]
  intro hd; exact absurd (Nat.le_of_dvd h0 hd) (by omega)
end
end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
