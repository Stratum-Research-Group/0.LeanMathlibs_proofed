import Desingularization.SemistableReduction.LogChartAlgebra.SpectrumOfAway
namespace Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero _ ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem exists_le_away_of_fg {A B R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hB : B.FG) (hBR : B ≤ R) :
    ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ B ≤ away A f := by
  obtain ⟨t, rfl⟩ := hB
  obtain ⟨f, hf, hu, ht⟩ := exists_isUnitIn_subset_away hR t.finite_toSet (fun x hx => hBR (Algebra.subset_adjoin hx))
  exact ⟨f, hf, hu, Algebra.adjoin_le ht⟩

theorem exists_away_eq_away_of_mem_spec {A B R : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hB : Desingularization.LogRegularModels.IsAffineChart B) (hRA : R ∈ Desingularization.LogRegularModels.spec A)
    (hRB : R ∈ Desingularization.LogRegularModels.spec B) : ∃ f ∈ A, ∃ g ∈ B, Desingularization.LogRegularModels.IsUnitIn R f ∧ Desingularization.LogRegularModels.IsUnitIn R g ∧ away A f = away B g := by
  obtain ⟨f1, hf1, hu1, hB1⟩ := exists_le_away_of_fg hRA hB.1 (le_of_mem_spec hRB)
  obtain ⟨g1, hg1, hv1, hA1⟩ := exists_le_away_of_fg hRB hA.1 (le_of_mem_spec hRA)
  have hf0 := hu1.2.1
  have hg0 := hv1.2.1
  obtain ⟨m, hm⟩ := (mem_away_iff hg1 hg0).1 (hA1 hf1)
  obtain ⟨g, hgd⟩ : ∃ g, g = g1 * (g1 ^ m * f1) := ⟨_, rfl⟩
  have hg : g ∈ B := hgd ▸ mul_mem hg1 hm
  obtain ⟨n, hn⟩ := (mem_away_iff hf1 hf0).1 (hB1 hg)
  obtain ⟨f, hfd⟩ : ∃ f, f = f1 * (f1 ^ n * g) := ⟨_, rfl⟩
  have hf : f ∈ A := hfd ▸ mul_mem hf1 hn
  have hgU : Desingularization.LogRegularModels.IsUnitIn R g := hgd ▸ isUnitIn_mul hv1 (isUnitIn_mul (isUnitIn_pow hv1 m) hu1)
  have hfU : Desingularization.LogRegularModels.IsUnitIn R f := hfd ▸ isUnitIn_mul hu1 (isUnitIn_mul (isUnitIn_pow hu1 n) hgU)
  have hg0' := hgU.2.1
  refine ⟨f, hf, g, hg, hfU, hgU, le_antisymm ?_ ?_⟩
  · have hf1i : f1⁻¹ ∈ away B g := by
      have : f1⁻¹ = g1 ^ (m + 1) * g⁻¹ := by rw [hgd]; field_simp; ring
      rw [this]; exact mul_mem (le_away B g (pow_mem hg1 _)) (inv_mem_away B g)
    have hg1i : g1⁻¹ ∈ away B g := by
      have : g1⁻¹ = (g1 ^ m * f1) * g⁻¹ := by rw [hgd]; field_simp
      rw [this]; exact mul_mem (le_away B g hm) (inv_mem_away B g)
    have hAg : A ≤ away B g := hA1.trans (away_le_of_inv_mem (le_away B g) hg1i)
    apply away_le_of_inv_mem hAg
    have : f⁻¹ = f1⁻¹ ^ (n + 1) * g⁻¹ := by rw [hfd, mul_inv, mul_inv, ← inv_pow]; ring
    rw [this]; exact mul_mem (pow_mem hf1i _) (inv_mem_away B g)
  · have hf1i : f1⁻¹ ∈ away A f := by
      have : f1⁻¹ = (f1 ^ n * g) * f⁻¹ := by rw [hfd]; field_simp
      rw [this]; exact mul_mem (le_away A f hn) (inv_mem_away A f)
    have hBf : B ≤ away A f := hB1.trans (away_le_of_inv_mem (le_away A f) hf1i)
    apply away_le_of_inv_mem hBf
    have : g⁻¹ = f1 ^ (n + 1) * f⁻¹ := by rw [hfd]; field_simp; ring
    rw [this]; exact mul_mem (le_away A f (pow_mem hf1 _)) (inv_mem_away A f)

theorem exists_finite_subset_covering_spec {A : Subalgebra k K} {T : Set K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hT : T ⊆ A) :
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, (∃ f ∈ T, Desingularization.LogRegularModels.IsUnitIn R f) → ∃ f ∈ T', Desingularization.LogRegularModels.IsUnitIn R f := by
  have hN : IsNoetherianRing A := isNoetherianRing_of_fg hA.1
  obtain ⟨T', hT', hfin, he⟩ := exists_finite_subset_spanIn_eq hN hT
  refine ⟨T', hT', hfin, ?_⟩
  rintro R ⟨p, hp, rfl⟩ ⟨f, hf, hu⟩
  by_contra hcon
  push Not at hcon
  have hsub : ∀ x ∈ Desingularization.LogRegularModels.spanIn A T', ∃ a ∈ p, x = (a : K) := by
    intro x hx
    unfold Desingularization.LogRegularModels.spanIn at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine ⟨⟨x, hT (hT' hx)⟩, ?_, rfl⟩
      by_contra h
      exact hcon x hx (isUnitIn_localizationAt h)
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add x y _ _ a b =>
      obtain ⟨a, ha, rfl⟩ := a
      obtain ⟨b, hb, rfl⟩ := b
      exact ⟨a + b, add_mem ha hb, rfl⟩
    | smul r x _ a =>
      obtain ⟨a, ha, rfl⟩ := a
      exact ⟨r * a, p.mul_mem_left _ ha, rfl⟩
  have hfs : f ∈ Desingularization.LogRegularModels.spanIn A T' := by rw [he]; exact subset_span hf
  obtain ⟨a, ha, rfl⟩ := hsub f hfs
  exact not_isUnitIn_localizationAt_of_mem hp ha hu
end Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras
