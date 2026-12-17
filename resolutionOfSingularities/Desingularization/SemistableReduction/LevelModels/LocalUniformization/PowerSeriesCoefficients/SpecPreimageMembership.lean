import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentRingAway
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_of_apply_mem_of_mem_spec (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] L) (W : Subalgebra vk.integer K) {ι : Type} [Fintype ι] (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) {R' : Subalgebra vk.integer L} (hR' : R' ∈ spec (laurentRingAway i W v))
    (hunit : ∀ f ∈ W, IsUnitIn R' (i f) → IsUnitIn W f) {x : K} (hx : i x ∈ R') : x ∈ W := by
  obtain ⟨D, hD⟩ : ∃ D, D = W.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = ∏ a, v a := ⟨_, rfl⟩
  have hR'' : R' ∈ spec (away D m) := by erw [hD, hmd]; exact hR'
  have hm : m ∈ D := by
    erw [hmd, hD]; exact prod_mem fun a _ => mem_sup_adjoin_range (W.map (i.restrictScalars vk.integer)) v a
  have hm0 : m ≠ 0 := by erw [hmd]; exact Finset.prod_ne_zero_iff.2 fun a _ => hv.ne_zero a
  obtain ⟨hl', hle, hdiv⟩ := (hB.spec_iff).1 hR''
  have hDa : D ≤ away D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : m⁻¹ ∈ R' := hle (Algebra.subset_adjoin (Or.inr rfl))
  have hS : ∀ x ∈ W.map (i.restrictScalars vk.integer), x ∈ i.fieldRange := mem_fieldRange_of_mem_map i W
  have hSD : ∀ y ∈ W.map (i.restrictScalars vk.integer), y ∈ D := fun y hy => by
    erw [hD]; exact (le_sup_left : W.map (i.restrictScalars vk.integer) ≤ _) hy
  have hSR : ∀ y ∈ W.map (i.restrictScalars vk.integer), y ∈ R' := fun y hy => hle (hDa (hSD y hy))
  have hvR : ∀ a, v a ∈ R' := fun a =>
    hle (hDa (by erw [hD]; exact mem_sup_adjoin_range (W.map (i.restrictScalars vk.integer)) v a))
  obtain ⟨c, hc, s, hs, hsu, hxe⟩ := hdiv (i x) hx
  obtain ⟨n1, hn1⟩ := (hB.mem_away hm hm0).1 hc
  obtain ⟨n2, hn2⟩ := (hB.mem_away hm hm0).1 hs
  have hcD : m ^ (n1 + n2) * c ∈ D := by
    erw [pow_add, mul_comm (m ^ n1), mul_assoc]; exact mul_mem (pow_mem hm _) hn1
  have hsD : m ^ (n1 + n2) * s ∈ D := by
    erw [pow_add, mul_assoc]; exact mul_mem (pow_mem hm _) hn2
  erw [hD, ← mem_adjoin_iff_mem_sup, Algebra.adjoin_range_eq_range_aeval] at hcD hsD
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hcD
  obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 hsD
  have hs0 : s ≠ 0 := hsu.2.1
  have key : i x * MvPolynomial.aeval v P = MvPolynomial.aeval v Q := by
    erw [hP, hQ, hxe]; field_simp
  have hU : IsUnitIn R' (m ^ (n1 + n2) * s) := by
    refine ⟨mul_mem (pow_mem (hle (hDa hm)) _) hsu.1, mul_ne_zero (pow_ne_zero _ hm0) hs0, ?_⟩
    erw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem hinv _) hsu.2.2
  obtain ⟨d, hd⟩ : ∃ d, IsUnitIn R' ((MvPolynomial.coeff d P : W.map (i.restrictScalars vk.integer)) : L) := by
    by_contra hall
    push Not at hall
    have := aeval_mem_nonunitsIn hB hl' (W.map (i.restrictScalars vk.integer)) v hvR P fun d =>
      ⟨hSR _ (MvPolynomial.coeff d P).2, hall d⟩
    erw [hP] at this
    exact this.2 hU
  have hce := mul_coeff_eq_coeff_of_mul_aeval_eq i (W.map (i.restrictScalars vk.integer)) hS v hv (i x) ⟨x, rfl⟩ P Q key d
  obtain ⟨b, hb, hbe⟩ := Subalgebra.mem_map.1 (MvPolynomial.coeff d P).2
  obtain ⟨a, ha, hae⟩ := Subalgebra.mem_map.1 (MvPolynomial.coeff d Q).2
  erw [← hbe, ← hae, ← map_mul] at hce
  erw [← hbe] at hd
  have hxb : x * b = a := i.toRingHom.injective hce
  have hbu : IsUnitIn W b := hunit b hb hd
  have e : x = a * b⁻¹ := by erw [← hxb, mul_assoc, mul_inv_cancel₀ hbu.2.1, mul_one]
  erw [e]
  exact mul_mem ha hbu.2.2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
