import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LinearPartLift
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

section
variable {σ τ : Type} {R : Type u} [CommRing R] (e : σ ↪ τ)

open Classical in
noncomputable def inclusionEquiv (t : τ) : MvPowerSeries σ R :=
  if h : ∃ s, e s = t then X (Classical.choose h) else 0

lemma coordinateVector_apply (s : σ) : inclusionEquiv (R := R) e (e s) = X s := by
  have h : ∃ s', e s' = e s := ⟨s, rfl⟩
  rw [inclusionEquiv, dif_pos h]
  congr 1
  exact e.injective (Classical.choose_spec h)

lemma coordinateVector_of_not_mem (t : τ) (h : t ∉ Set.range e) : inclusionEquiv (R := R) e t = 0 := by
  rw [inclusionEquiv, dif_neg]
  rintro ⟨s, rfl⟩
  exact h ⟨s, rfl⟩

lemma constantCoeff_inclusion (t : τ) : constantCoeff (inclusionEquiv (R := R) e t) = 0 := by
  by_cases h : t ∈ Set.range e
  · obtain ⟨s, rfl⟩ := h
    rw [coordinateVector_apply, constantCoeff_X]
  · rw [coordinateVector_of_not_mem e t h, map_zero]

lemma prod_coordinateVector_embDomain (x : σ →₀ ℕ) :
    ((Finsupp.embDomain e x).prod fun s k => inclusionEquiv (R := R) e s ^ k) = MvPowerSeries.monomial x 1 := by
  rw [Finsupp.prod_embDomain, MvPowerSeries.monomial_one_eq]
  simp only [coordinateVector_apply]

lemma prod_coordinateVector_of_not_mem (d : τ →₀ ℕ) (hd : d ∉ Set.range (Finsupp.embDomain e)) :
    (d.prod fun s k => inclusionEquiv (R := R) e s ^ k) = 0 := by
  classical
  have hns : ¬ (↑d.support ⊆ Set.range e) := by
    intro hs
    exact hd ⟨_, Finsupp.embDomain_comapDomain hs⟩
  rw [Set.not_subset] at hns
  obtain ⟨t, ht, htr⟩ := hns
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero ht ?_
  rw [coordinateVector_of_not_mem e t htr, zero_pow (Finsupp.mem_support_iff.1 ht)]

theorem vanishOutside_eq_subst [Finite τ] (f : MvPowerSeries τ R) :
    killCompl e f = subst (inclusionEquiv e) f := by
  classical
  have hs : HasSubst (inclusionEquiv (R := R) e) := hasSubst_of_constantCoeff_zero (constantCoeff_inclusion e)
  ext x
  rw [coeff_killCompl, coeff_subst hs, finsum_eq_single _ (Finsupp.embDomain e x)]
  · rw [prod_coordinateVector_embDomain, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    by_cases hr : d ∈ Set.range (Finsupp.embDomain e)
    · obtain ⟨d', rfl⟩ := hr
      rw [prod_coordinateVector_embDomain, coeff_monomial, if_neg, smul_zero]
      rintro rfl
      exact hd rfl
    · rw [prod_coordinateVector_of_not_mem e d hr, map_zero, smul_zero]

theorem vanishOutside_subst [Finite τ] {ι : Type} [Finite ι] (A : ι → MvPowerSeries τ R)
    (hA : ∀ m, constantCoeff (A m) = 0) (f : MvPowerSeries ι R) :
    killCompl e (subst A f) = subst (fun m => killCompl e (A m)) f := by
  rw [vanishOutside_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hA)
    (hasSubst_of_constantCoeff_zero (constantCoeff_inclusion e))]
  congr 1
  funext m
  rw [vanishOutside_eq_subst]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n j : ℕ}

def evaluation (n j : ℕ) : valuationVector n j ↪ Fin n := Function.Embedding.subtype _

lemma fiber_eq_vanishOutside (f : series n Q) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f = killCompl (evaluation n j) f := by
  ext I
  rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
  rfl

lemma fiber_lift (hj : j ≤ n) (f : series j Q) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (AffineSemistableModels.chartLift hj f) = C (constantCoeff f) := by
  ext I
  rw [fiber_eq_vanishOutside, coeff_killCompl, coeff_C]
  split_ifs with hI
  · subst hI
    rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, ConjugacyPartitions.constantCoeff_lift]
  · rw [UniversalSplitting.JacobianInverse.lift_eq, coeff_rename_eq_zero]
    rintro ⟨I', hI'⟩
    obtain ⟨l, hl⟩ : ∃ l, I l ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have h1 : (Finsupp.embDomain (evaluation n j) I) l.1 ≠ 0 := by
      rw [show l.1 = evaluation n j l from rfl, Finsupp.embDomain_apply_self]
      exact hl
    rw [← hI', Finsupp.mapDomain_of_notMem_range] at h1
    · exact h1 rfl
    · rintro ⟨y, hy⟩
      have h2 := l.2
      rw [← hy] at h2
      exact absurd y.2 (not_lt.2 h2)

lemma fiber_map (g : Q →+* Q) (f : series n Q) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (map g f) = map g (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f) := by
  ext I
  rfl

theorem fiber_subst (hj : j ≤ n) (τ : Fin n → series n Q) (hτ : ∀ m, constantCoeff (τ m) = 0)
    (σ : Fin j → series j Q) (hσ : ∀ m, constantCoeff (σ m) = 0)
    (hτσ : ∀ m, τ (Fin.castLE hj m) = AffineSemistableModels.chartLift hj (σ m)) (f : series n Q) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (subst τ f) = subst (fun l : valuationVector n j => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (τ l.1)) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) f) := by
  have hρ : ∀ l : valuationVector n j, constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (τ l.1)) = 0 := fun l => by
    rw [fiber_eq_vanishOutside, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hτ]
  rw [fiber_eq_vanishOutside, vanishOutside_subst _ τ hτ, fiber_eq_vanishOutside, vanishOutside_eq_subst,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_inclusion _))
      (hasSubst_of_constantCoeff_zero hρ)]
  congr 1
  funext m
  by_cases hm : j ≤ (m : ℕ)
  · have hme : m = evaluation n j ⟨m, hm⟩ := rfl
    rw [hme, coordinateVector_apply, subst_X (hasSubst_of_constantCoeff_zero hρ), ← fiber_eq_vanishOutside]
    rfl
  · have hm' : m = Fin.castLE hj ⟨m, not_le.1 hm⟩ := rfl
    have hnr : m ∉ Set.range (evaluation n j) := by
      rintro ⟨y, hy⟩
      rw [← hy] at hm
      exact hm y.2
    rw [coordinateVector_of_not_mem _ _ hnr, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hρ), map_zero, hm', hτσ,
      ← fiber_eq_vanishOutside, fiber_lift, hσ, map_zero]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConjugacyPartitions
