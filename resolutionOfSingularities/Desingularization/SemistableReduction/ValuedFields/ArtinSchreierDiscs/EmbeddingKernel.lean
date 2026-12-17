import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NonlinearPartOrder
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.JoinOfVariables
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.VariableFree
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem embed_coeffMap_zero (hj : j + 1 ≤ n) (f : series n P)
    (hf : SupportedIn {m' : Fin n | (m' : ℕ) < j + 1} f) : f = AffineSemistableModels.chartLift hj (AffineSemistableModels.coordinateValuation hj f 0) := by
  classical
  ext I
  rw [coeff_embed]
  split_ifs with hv
  · rw [coeff_coeffMap]
    congr 1
    rw [← hv, join_components]
  · by_contra hne
    apply hv
    ext y
    rw [component_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hy
    have h1 := hf I hne y.1 (Finsupp.mem_support_iff.2 hy)
    have h2 := y.2
    simp only [Set.mem_setOf_eq] at *
    omega

theorem subst_embed {m : ℕ} (hj : j ≤ n) (τ : Fin n → MvPowerSeries (Fin m) P)
    (hτ : ∀ i, MvPowerSeries.constantCoeff (τ i) = 0) (f : series j P) :
    subst τ (AffineSemistableModels.chartLift hj f) = subst (fun l => τ (Fin.castLE hj l)) f := by
  unfold AffineSemistableModels.chartLift
  rw [subst_comp_subst_apply (hasSubst_embed_X hj) (hasSubst_of_constantCoeff_zero hτ)]
  congr 1
  funext l
  rw [subst_X (hasSubst_of_constantCoeff_zero hτ)]

theorem subst_constantCoeff_embed (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, MvPowerSeries.constantCoeff (c m) = 0) (g : series (j + 1) P) :
    subst (constantCoeff hj c q) (AffineSemistableModels.chartLift hj g) = AffineSemistableModels.chartLift hj (subst c g) := by
  have hs := hasSubst_constantCoeff hj c q hq hc0
  rw [subst_embed hj _ (fun m => by
    have h := hs.const_coeff m
    exact (isNilpotent_iff_eq_zero.1 h)) g]
  unfold AffineSemistableModels.chartLift
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc0) (hasSubst_embed_X hj)]
  congr 1
  funext l
  rw [constantCoeff_castLE]
  rfl

theorem dependsOnlyOn_embed (hj : j + 1 ≤ n) (g : series (j + 1) P)
    (hg : SupportedIn {l : Fin (j + 1) | l ≠ Fin.last j} g) :
    SupportedIn {m' : Fin n | (m' : ℕ) < j} (AffineSemistableModels.chartLift hj g) := by
  classical
  intro I hI m hm
  rw [coeff_embed] at hI
  split_ifs at hI with hv
  · simp only [Set.mem_setOf_eq]
    by_cases hmj : (m : ℕ) < j + 1
    · have hb : basePart hj I ⟨m, hmj⟩ ≠ 0 := by
        rw [basePart_apply]
        exact Finsupp.mem_support_iff.1 hm
      have h := hg _ hI ⟨m, hmj⟩ (Finsupp.mem_support_iff.2 hb)
      simp only [Set.mem_setOf_eq, ne_eq, Fin.ext_iff, Fin.val_last] at h
      omega
    · exfalso
      have h1 : valuationPart (j := j + 1) I ⟨m, by omega⟩ = I m := component_apply I _
      rw [hv] at h1
      exact Finsupp.mem_support_iff.1 hm h1.symm
  · exact absurd rfl hI

theorem hasBoundedCoeffs_embed (hj : j ≤ n) {g : series j P} (hg : IsBounded g) : IsBounded (AffineSemistableModels.chartLift hj g) := by
  classical
  obtain ⟨B, hB⟩ := hg
  refine ⟨max B 0, fun I => ?_⟩
  rw [coeff_embed]
  split_ifs
  · exact (hB _).trans (le_max_left _ _)
  · simp
end

section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [CharP P p] {m : ℕ}

theorem pow_mem_kernel (T : series m P →ₐ[P] MvPowerSeries (Fin m) (series m P)) (i : Fin m) (N : ℕ) (g : series m P) :
    Annihilates T i (p ^ N) (g ^ p ^ N) := by
  intro n' h0 h1
  have : CharP (series m P) p := charP_powerSeries
  rw [map_pow, pow_eq_expand (p := p) N]
  refine coeff_expand_of_not_dvd (p ^ N) (pow_ne_zero N hp.out.ne_zero) _ (i := i) ?_
  rw [Finsupp.single_eq_same]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)
end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
