import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.StatementDefinitionsSupplement
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace TranscendenceDegreeBounds

theorem ne_zero_of_span_eq_maximalIdeal_of_ringKrullDim_eq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {m : ℕ}
    (z : Fin m → R) (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R)
    (hd : ringKrullDim R = m) (i : Fin m) : z i ≠ 0 := by
  classical
  intro hzi
  have h0 : (0 : R) ∈ Set.range z := ⟨i, hzi⟩
  have hsp : Ideal.span (Set.range z \ {0}) = IsLocalRing.maximalIdeal R := by
    rw [← hz]
    exact Submodule.span_sdiff_singleton_zero
  have hdimle := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [hd] at hdimle
  have hm : m ≤ Submodule.spanFinrank (IsLocalRing.maximalIdeal R) := by exact_mod_cast hdimle
  have henc := Submodule.spanFinrank_span_le_encard (R := R) (Set.range z \ {0})
  have hsp' : Submodule.span R (Set.range z \ {0}) = IsLocalRing.maximalIdeal R := hsp
  rw [hsp'] at henc
  have hadd := Set.encard_sdiff_singleton_add_one h0
  have hrange : (Set.range z).encard ≤ m := by
    rw [← Set.image_univ]
    refine (Set.encard_image_le z Set.univ).trans ?_
    simp
  have h1 : (m : ℕ∞) ≤ (Set.range z \ {0}).encard := (Nat.cast_le.mpr hm).trans henc
  have h2 : (m : ℕ∞) + 1 ≤ m := by
    calc (m : ℕ∞) + 1 ≤ (Set.range z \ {0}).encard + 1 := add_le_add_left h1 1
      _ = (Set.range z).encard := hadd
      _ ≤ m := hrange
  exact absurd ((ENat.add_one_le_iff (ENat.natCast_ne_top m)).mp h2) (lt_irrefl _)

end TranscendenceDegreeBounds
open TranscendenceDegreeBounds

theorem existsRegularCenterMonomializing {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) :
    Desingularization.SemistableReduction.Charts.ExistsRegularCenterMonomializing k Ω w := by
  classical
  intro n hn K hK htr Ψ hΨ
  set Ψ' : Finset K := Ψ.subtype (· ∈ K) with hΨ'
  have h0 : (0 : K) ∉ Ψ' := by
    intro h
    rw [Finset.mem_subtype] at h
    exact (hΨ _ h).2 rfl
  obtain ⟨R, m, z, hRM, hmono⟩ := hn K (Desingularization.restrict w K) hK htr Ψ' h0
  unfold Desingularization.IsRegularLocalModel at hRM
  obtain ⟨hreg, hess, hfrac, hle, hmax, hspan, hdim⟩ := hRM
  haveI := hreg
  let φ : R →ₐ[k] Ω := (IntermediateField.val K).comp R.val
  have hφ : ∀ r : R, φ r = ((r : K) : Ω) := fun r => rfl
  have hinj : Function.Injective φ := fun a b h => Subtype.val_injective (Subtype.val_injective h)
  have hv : ∀ r : R, Desingularization.restrict w K (r : K) = w (φ r) := fun r => rfl
  have hunit : ∀ t : R, IsUnit t ↔ w (φ t) = 1 := by
    intro t
    have e1 : IsUnit t ↔ t ∉ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    rw [e1, hmax t, hv, not_lt]
    have := hle t
    rw [hv] at this
    exact ⟨fun h => le_antisymm this h, fun h => h.ge⟩
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff k R).mp hess
  let A : Subalgebra k R := Algebra.adjoin k (σ : Set R)
  let B : Subalgebra k Ω := A.map φ
  have hmemL : ∀ f : Ω, f ∈ Desingularization.SemistableReduction.LocalMonomialization.localizationAtCenterSubalgebra w B ↔
      ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := fun f => Iff.rfl
  have hrep : ∀ r : R, ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ φ r = g / h := by
    intro r
    obtain ⟨t, htA, htu, hrt⟩ := hσ r
    have hw : w (φ t) = 1 := (hunit t).mp htu
    have hne : φ t ≠ 0 := by
      intro h; rw [h, map_zero] at hw; exact zero_ne_one hw
    refine ⟨φ (r * t), Subalgebra.mem_map.mpr ⟨_, hrt, rfl⟩, φ t, Subalgebra.mem_map.mpr ⟨_, htA, rfl⟩, hw, ?_⟩
    rw [map_mul, mul_div_cancel_right₀ _ hne]
  have hloc : ∀ f : Ω, f ∈ Desingularization.SemistableReduction.LocalMonomialization.localizationAtCenterSubalgebra w B ↔
      ∃ r : R, φ r = f := by
    intro f
    rw [hmemL]
    constructor
    · rintro ⟨g, hg, h, hh, hw, rfl⟩
      obtain ⟨g', -, rfl⟩ := Subalgebra.mem_map.mp hg
      obtain ⟨h', -, rfl⟩ := Subalgebra.mem_map.mp hh
      have hu : IsUnit h' := (hunit h').mpr hw
      refine ⟨g' * ↑(hu.unit⁻¹), ?_⟩
      rw [map_mul, map_units_inv, IsUnit.unit_spec, div_eq_mul_inv]
    · rintro ⟨r, rfl⟩
      exact hrep r
  have hLeq : Desingularization.SemistableReduction.LocalMonomialization.localizationAtCenterSubalgebra w B =
      R.map (IntermediateField.val K) := by
    ext f
    rw [hloc, Subalgebra.mem_map]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨B, m, fun i => φ (z i), ?_, ?_, ?_, ?_, ?_⟩
  · 
    refine ⟨(Subalgebra.fg_adjoin_finset σ).map φ, ?_, ?_⟩
    · intro f hf
      obtain ⟨g, -, rfl⟩ := Subalgebra.mem_map.mp hf
      rw [← hv]; exact hle g
    · intro f
      constructor
      · intro hf
        obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := R) (⟨f, hf⟩ : K)
        have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
        have hfe : f = φ x / φ y := by
          have := congrArg (fun q : K => (q : Ω)) hxy
          simp only [IntermediateField.coe_div] at this
          rw [← this]; rfl
        obtain ⟨g1, hg1, h1, hh1, hw1, e1⟩ := hrep x
        obtain ⟨g2, hg2, h2, hh2, hw2, e2⟩ := hrep y
        have hn1 : h1 ≠ 0 := by intro h; rw [h, map_zero] at hw1; exact zero_ne_one hw1
        have hn2 : h2 ≠ 0 := by intro h; rw [h, map_zero] at hw2; exact zero_ne_one hw2
        have hφy : φ y ≠ 0 := (map_ne_zero_iff φ hinj).mpr hy0
        have hg2' : g2 ≠ 0 := by
          intro h; rw [h, zero_div] at e2; exact hφy e2
        refine ⟨g1 * h2, mul_mem hg1 hh2, h1 * g2, mul_mem hh1 hg2, ?_⟩
        rw [hfe, e1, e2]
        field_simp
      · rintro ⟨g, hg, h, hh, rfl⟩
        obtain ⟨g', -, rfl⟩ := Subalgebra.mem_map.mp hg
        obtain ⟨h', -, rfl⟩ := Subalgebra.mem_map.mp hh
        exact div_mem (g' : K).2 (h' : K).2
  · intro i
    have hzm : z i ∈ IsLocalRing.maximalIdeal R := hspan ▸ Ideal.subset_span ⟨i, rfl⟩
    refine ⟨(hloc _).mpr ⟨z i, rfl⟩, ?_, ?_⟩
    · rw [← hv]; exact (hmax _).mp hzm
    · exact (map_ne_zero_iff φ hinj).mpr
        (TranscendenceDegreeBounds.ne_zero_of_span_eq_maximalIdeal_of_ringKrullDim_eq z hspan hdim i)
  · intro f hf hwf
    obtain ⟨r, rfl⟩ := (hloc f).mp hf
    have hr : r ∈ IsLocalRing.maximalIdeal R := (hmax r).mpr (by rw [hv]; exact hwf)
    rw [← hspan] at hr
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hr
    refine ⟨fun i => φ (c i), fun i => (hloc _).mpr ⟨c i, rfl⟩, ?_⟩
    rw [← hc, map_sum]
    simp only [smul_eq_mul, map_mul]
  · rw [hLeq, ← hdim]
    exact (ringKrullDim_eq_of_ringEquiv
      (Subalgebra.equivMapOfInjective R (IntermediateField.val K) Subtype.val_injective).toRingEquiv).symm
  · intro ψ hψ
    have hψK : ψ ∈ K := (hΨ ψ hψ).1
    have hmem : (⟨ψ, hψK⟩ : K) ∈ Ψ' := by rw [Finset.mem_subtype]; exact hψ
    obtain ⟨e, a, hea⟩ := hmono _ hmem
    refine ⟨φ (e : R), (hloc _).mpr ⟨_, rfl⟩, (hunit _).mp e.isUnit, a, ?_⟩
    have := congrArg (fun q : K => (q : Ω)) hea
    simp only at this
    rw [this]
    unfold Desingularization.SemistableReduction.LocalMonomialization.laurentMonomial
    simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, hφ]
    congr 1

end Desingularization.SemistableReduction.Charts
