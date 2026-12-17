import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HomogeneousDenominator
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem isHomogeneous_mul {G : TorusGrading k K j} {a b : K} (ha : IsHomogeneous G a) (hb : IsHomogeneous G b) : IsHomogeneous G (a * b) := by
  obtain ⟨l, hl⟩ := ha
  obtain ⟨l', hl'⟩ := hb
  exact ⟨l + l', G.mul _ _ _ _ hl hl'⟩

theorem isHomogeneous_prod {G : TorusGrading k K j} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsHomogeneous G (f i)) :
    IsHomogeneous G (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using G.one⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isHomogeneous_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [FaithfulSMul k K]

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem spanIn_subset_of_le {A R : Subalgebra k K} (hle : A ≤ R) {S : Set K} : spanIn A S ⊆ spanIn R S := by
  intro x hx
  rw [← spanIn_spanIn_of_le hle S]
  exact Submodule.subset_span hx

theorem exists_isHomogeneous_isUnitIn_spanIn_eq_singleton (hb : ChartAxioms k) (hg : GradingProperties k) {G : TorusGrading k K j} {A Rs : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hi : G.IsHomogeneous A) (hRs : Rs ∈ spec A) (S0 : Set K) (hS0A : S0 ⊆ A) (hS0h : ∀ s ∈ S0, IsHomogeneous G s) {m0 : K}
    (hm0h : IsHomogeneous G m0) (hm : spanIn Rs S0 = spanIn Rs {m0}) :
    ∃ H ∈ A, IsHomogeneous G H ∧ IsUnitIn Rs H ∧ ∀ R' ∈ spec A, IsUnitIn R' H → spanIn R' S0 = spanIn R' {m0} := by
  classical
  obtain ⟨hN, -, -, -⟩ := hb.chart hA
  obtain ⟨T, hTS, hTf, hTeq⟩ := hb.fin_span hN hS0A
  have hm0S : m0 ∈ spanIn Rs S0 := by rw [hm]; exact Submodule.subset_span rfl
  obtain ⟨h0, h0A, h0h, h0U, h0m⟩ := hg.denom hi hRs hS0h hm0h hm0S
  have hT : ∀ t ∈ T, ∃ h, h ∈ A ∧ IsHomogeneous G h ∧ IsUnitIn Rs h ∧ h * t ∈ spanIn A {m0} := by
    intro t ht
    have htm : t ∈ spanIn Rs {m0} := by rw [← hm]; exact Submodule.subset_span (hTS ht)
    obtain ⟨h, hA', hh, hu, hmem⟩ := hg.denom hi hRs (by rintro f rfl; exact hm0h) (hS0h t (hTS ht)) htm
    exact ⟨h, hA', hh, hu, hmem⟩
  choose! hh hhA hhH hhU hhm using hT
  set F := hTf.toFinset
  refine ⟨h0 * ∏ t ∈ F, hh t, A.mul_mem h0A (A.prod_mem fun t ht => hhA t ((hTf.mem_toFinset).1 ht)),
    isHomogeneous_mul h0h (isHomogeneous_prod F hh fun t ht => hhH t ((hTf.mem_toFinset).1 ht)),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_mul h0U (isUnitIn_prod F hh fun t ht => hhU t ((hTf.mem_toFinset).1 ht)), ?_⟩
  intro R' hR' hU'
  have hAR : A ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR'
  have hprodA : (∏ t ∈ F, hh t) ∈ A := A.prod_mem fun t ht => hhA t ((hTf.mem_toFinset).1 ht)
  have hU0 : IsUnitIn R' h0 := isUnitIn_left_of_mul hU' (hAR h0A) (hAR hprodA)
  have hUt : ∀ t ∈ T, IsUnitIn R' (hh t) := by
    intro t ht
    have htF : t ∈ F := (hTf.mem_toFinset).2 ht
    have e : h0 * ∏ t ∈ F, hh t = hh t * (h0 * ∏ s ∈ F.erase t, hh s) := by
      rw [← Finset.mul_prod_erase F hh htF]; ring
    rw [e] at hU'
    exact isUnitIn_left_of_mul hU' (hAR (hhA t ht)) (R'.mul_mem (hAR h0A) (hAR (A.prod_mem fun s hs =>
      hhA s ((hTf.mem_toFinset).1 (Finset.mem_of_mem_erase hs)))))
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    intro s hs
    have h1 : s ∈ spanIn A T := by rw [hTeq]; exact Submodule.subset_span hs
    have h2 : s ∈ spanIn R' T := spanIn_subset_of_le hAR h1
    refine spanIn_subset_of_subset (fun t ht => ?_) h2
    exact mem_spanIn_of_isUnitIn_mul (hUt t ht) (spanIn_subset_of_le hAR (hhm t ht))
  · apply spanIn_subset_of_subset
    rintro _ rfl
    exact mem_spanIn_of_isUnitIn_mul hU0 (spanIn_subset_of_le hAR h0m)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
