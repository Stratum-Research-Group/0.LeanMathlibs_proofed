import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecOfAway
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UniformizerPowerMultiples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero _ ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem le_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt A p

theorem exists_le_away_of_fg {A B R : Subalgebra vk.integer K} (hR : R ∈ spec A) (hB : B.FG) (hBR : B ≤ R) :
    ∃ f ∈ A, IsUnitIn R f ∧ B ≤ away A f := by
  obtain ⟨t, rfl⟩ := hB
  obtain ⟨f, hf, hu, ht⟩ := exists_subset_away_of_finite hR t.finite_toSet (fun x hx => hBR (Algebra.subset_adjoin hx))
  exact ⟨f, hf, hu, Algebra.adjoin_le ht⟩

theorem exists_away_eq_away {A B R : Subalgebra vk.integer K} (hA : IsAffineChart A) (hB : IsAffineChart B) (hRA : R ∈ spec A)
    (hRB : R ∈ spec B) : ∃ f ∈ A, ∃ g ∈ B, IsUnitIn R f ∧ IsUnitIn R g ∧ away A f = away B g := by
  obtain ⟨f1, hf1, hu1, hB1⟩ := exists_le_away_of_fg hRA hB.1 (le_of_mem_spec hRB)
  obtain ⟨g1, hg1, hv1, hA1⟩ := exists_le_away_of_fg hRB hA.1 (le_of_mem_spec hRA)
  have hf0 := hu1.2.1
  have hg0 := hv1.2.1
  obtain ⟨m, hm⟩ := (mem_away hg1 hg0).1 (hA1 hf1)
  obtain ⟨g, hgd⟩ : ∃ g, g = g1 * (g1 ^ m * f1) := ⟨_, rfl⟩
  have hg : g ∈ B := hgd ▸ mul_mem hg1 hm
  obtain ⟨n, hn⟩ := (mem_away hf1 hf0).1 (hB1 hg)
  obtain ⟨f, hfd⟩ : ∃ f, f = f1 * (f1 ^ n * g) := ⟨_, rfl⟩
  have hf : f ∈ A := hfd ▸ mul_mem hf1 hn
  have hgU : IsUnitIn R g := hgd ▸ isUnitIn_mul hv1 (isUnitIn_mul (isUnitIn_pow hv1 m) hu1)
  have hfU : IsUnitIn R f := hfd ▸ isUnitIn_mul hu1 (isUnitIn_mul (isUnitIn_pow hu1 n) hgU)
  have hg0' := hgU.2.1
  refine ⟨f, hf, g, hg, hfU, hgU, le_antisymm ?_ ?_⟩
  · have hf1i : f1⁻¹ ∈ away B g := by
      have : f1⁻¹ = g1 ^ (m + 1) * g⁻¹ := by rw [hgd]; field_simp; ring
      rw [this]; exact mul_mem (le_away B g (pow_mem hg1 _)) (inv_mem_away B g)
    have hg1i : g1⁻¹ ∈ away B g := by
      have : g1⁻¹ = (g1 ^ m * f1) * g⁻¹ := by rw [hgd]; field_simp
      rw [this]; exact mul_mem (le_away B g hm) (inv_mem_away B g)
    have hAg : A ≤ away B g := hA1.trans (away_le (le_away B g) hg1i)
    apply away_le hAg
    have : f⁻¹ = f1⁻¹ ^ (n + 1) * g⁻¹ := by rw [hfd, mul_inv, mul_inv, ← inv_pow]; ring
    rw [this]; exact mul_mem (pow_mem hf1i _) (inv_mem_away B g)
  · have hf1i : f1⁻¹ ∈ away A f := by
      have : f1⁻¹ = (f1 ^ n * g) * f⁻¹ := by rw [hfd]; field_simp
      rw [this]; exact mul_mem (le_away A f hn) (inv_mem_away A f)
    have hBf : B ≤ away A f := hB1.trans (away_le (le_away A f) hf1i)
    apply away_le hBf
    have : g⁻¹ = f1 ^ (n + 1) * f⁻¹ := by rw [hfd]; field_simp; ring
    rw [this]; exact mul_mem (le_away A f (pow_mem hf1 _)) (inv_mem_away A f)

theorem exists_finite_subset_isUnitIn_cover {A : Subalgebra vk.integer K} {T : Set K} (hA : IsAffineChart A) (hT : T ⊆ A) :
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f :=
  exists_finite_subset_forall_isUnitIn hA hT

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers
