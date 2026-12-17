import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SpecLocalizationAway
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  refine ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact mul_mem ha.2.2 hb.2.2

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  refine ⟨pow_mem ha.1 n, pow_ne_zero _ ha.2.1, ?_⟩
  rw [← inv_pow]
  exact pow_mem ha.2.2 n

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem exists_le_localizationAway_of_fg {A B R : Subalgebra k K} (hR : R ∈ spec A) (hB : B.FG) (hBR : B ≤ R) :
    ∃ f ∈ A, IsUnitIn R f ∧ B ≤ localizationAway A f := by
  obtain ⟨t, rfl⟩ := hB
  obtain ⟨f, hf, hu, ht⟩ :=
    exists_subset_localizationAway_of_finite hR t.finite_toSet (fun x hx => hBR (Algebra.subset_adjoin hx))
  exact ⟨f, hf, hu, Algebra.adjoin_le ht⟩

theorem exists_localizationAway_eq_of_mem_spec {A B R : Subalgebra k K} (hA : IsAffineChart A) (hB : IsAffineChart B) (hRA : R ∈ spec A)
    (hRB : R ∈ spec B) : ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ localizationAway A f = localizationAway B g := by
  obtain ⟨f1, hf1, hu1, hB1⟩ := exists_le_localizationAway_of_fg hRA hB.1 (le_of_mem_spec hRB)
  obtain ⟨g1, hg1, hv1, hA1⟩ := exists_le_localizationAway_of_fg hRB hA.1 (le_of_mem_spec hRA)
  have hf0 := hu1.2.1
  have hg0 := hv1.2.1
  obtain ⟨m, hm⟩ := (mem_localizationAway_iff hg1 hg0).1 (hA1 hf1)
  obtain ⟨g, hgd⟩ : ∃ g, g = g1 * (g1 ^ m * f1) := ⟨_, rfl⟩
  have hg : g ∈ B := hgd ▸ mul_mem hg1 hm
  obtain ⟨n, hn⟩ := (mem_localizationAway_iff hf1 hf0).1 (hB1 hg)
  obtain ⟨f, hfd⟩ : ∃ f, f = f1 * (f1 ^ n * g) := ⟨_, rfl⟩
  have hf : f ∈ A := hfd ▸ mul_mem hf1 hn
  have hgU : IsUnitIn R g := hgd ▸ isUnitIn_mul hv1 (isUnitIn_mul (isUnitIn_pow hv1 m) hu1)
  have hfU : IsUnitIn R f := hfd ▸ isUnitIn_mul hu1 (isUnitIn_mul (isUnitIn_pow hu1 n) hgU)
  have hg0' := hgU.2.1
  refine ⟨f, hf, g, hg, hfU, hgU, le_antisymm ?_ ?_⟩
  · have hf1i : f1⁻¹ ∈ localizationAway B g := by
      have : f1⁻¹ = g1 ^ (m + 1) * g⁻¹ := by rw [hgd]; field_simp; ring
      rw [this]
      exact mul_mem (le_localizationAway B g (pow_mem hg1 _)) (inv_mem_localizationAway B g)
    have hg1i : g1⁻¹ ∈ localizationAway B g := by
      have : g1⁻¹ = (g1 ^ m * f1) * g⁻¹ := by rw [hgd]; field_simp
      rw [this]
      exact mul_mem (le_localizationAway B g hm) (inv_mem_localizationAway B g)
    have hAg : A ≤ localizationAway B g := hA1.trans (localizationAway_le (le_localizationAway B g) hg1i)
    apply localizationAway_le hAg
    have : f⁻¹ = f1⁻¹ ^ (n + 1) * g⁻¹ := by
      rw [hfd, mul_inv, mul_inv, ← inv_pow]; ring
    rw [this]
    exact mul_mem (pow_mem hf1i _) (inv_mem_localizationAway B g)
  · have hf1i : f1⁻¹ ∈ localizationAway A f := by
      have : f1⁻¹ = (f1 ^ n * g) * f⁻¹ := by rw [hfd]; field_simp
      rw [this]
      exact mul_mem (le_localizationAway A f hn) (inv_mem_localizationAway A f)
    have hBf : B ≤ localizationAway A f := hB1.trans (localizationAway_le (le_localizationAway A f) hf1i)
    apply localizationAway_le hBf
    have : g⁻¹ = f1 ^ (n + 1) * f⁻¹ := by rw [hfd]; field_simp; ring
    rw [this]
    exact mul_mem (le_localizationAway A f (pow_mem hf1 _)) (inv_mem_localizationAway A f)

theorem exists_finite_subcover_isUnitIn {A : Subalgebra k K} {T : Set K} (hA : IsAffineChart A) (hT : T ⊆ A) :
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f := by
  have hN : IsNoetherianRing A := isNoetherianRing_of_fg hA.1
  obtain ⟨T', hT', hfin, he⟩ := exists_finite_spanIn_eq hN hT
  refine ⟨T', hT', hfin, ?_⟩
  rintro R ⟨p, hp, rfl⟩ ⟨f, hf, hu⟩
  by_contra hcon
  push Not at hcon
  have hsub : ∀ x ∈ spanIn A T', ∃ a ∈ p, x = (a : K) := by
    intro x hx
    unfold spanIn at hx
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
  have hfs : f ∈ spanIn A T' := by rw [he]; exact subset_span hf
  obtain ⟨a, ha, rfl⟩ := hsub f hfs
  exact not_isUnitIn_localizationAt_of_mem hp ha hu
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.AffineChartLocalization
