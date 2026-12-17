import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_eq_of_span_eq {R : Subalgebra k K} {S T : Set K} (h : span R S = span R T) : spanIn R S = spanIn R T := by
  unfold spanIn; rw [h]

theorem span_eq_of_spanIn_eq {R : Subalgebra k K} {S T : Set K} (h : spanIn R S = spanIn R T) : span R S = span R T :=
  SetLike.coe_injective h

theorem mem_span_singleton_iff {R : Subalgebra k K} {a x : K} : x ∈ span R {a} ↔ ∃ r ∈ R, x = r * a := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem exists_unitGenerator_of_span_eq_mul (hb : ChartAxioms k) {R' O : Subalgebra k K} (hL : IsLocalSubalgebra R') (hR'O : R' ≤ O) {S : Set K} {f j g0 : K}
    (e : ℕ) (hS : S ⊆ R') (hf : f ∈ nonUnitsIn O) (hg0 : g0 ∈ S) (hg0u : IsUnitIn O g0) (hj0 : j ≠ 0)
    (hspan : span R' {j} = span R' S * (span R' S ^ e ⊔ span R' {f})) :
    ∃ g ∈ S, g ≠ 0 ∧ IsUnitIn O g ∧ (∀ s ∈ S, s / g ∈ R') ∧ f / g ^ e ∈ R' ∧ IsUnitIn R' (j / g ^ (e + 1)) := by
  obtain ⟨a, ha0, ha⟩ := hb.princ_factor hL hj0 hspan.symm
  obtain ⟨g, hgS, hg0', hg⟩ := hb.gen_of_princ hL ha0 (spanIn_eq_of_span_eq ha)
  have hI : span R' S = span R' {g} := span_eq_of_spanIn_eq hg
  have hspan2 : span R' {j} = (span R' S ^ e ⊔ span R' {f}) * span R' S := by rw [hspan, mul_comm]
  obtain ⟨b, hb0, hbJ⟩ := hb.princ_factor hL hj0 hspan2.symm
  have hJ : span R' S ^ e ⊔ span R' {f} = span R' ({g ^ e, f} : Set K) := by
    rw [hI, span_pow, Set.singleton_pow, ← span_union]; rfl
  rw [hJ] at hbJ
  obtain ⟨t, ht, ht0, htT⟩ := hb.gen_of_princ hL hb0 (spanIn_eq_of_span_eq hbJ)
  have hg0g : g0 ∈ span R' {g} := hI ▸ subset_span hg0
  obtain ⟨r', hr', hr'g⟩ := mem_span_singleton_iff.1 hg0g
  have hgO : g ∈ O := hR'O (hS hgS)
  have hgU : IsUnitIn O g := by
    refine ⟨hgO, hg0', ?_⟩
    have : g⁻¹ = r' * g0⁻¹ := by
      rw [hr'g, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
      intro h0; rw [h0, zero_mul] at hr'g; exact hg0u.2.1 hr'g
    rw [this]; exact mul_mem (hR'O hr') hg0u.2.2
  have hft : f / g ^ e ∈ R' := by
    rcases ht with rfl | ht
    · exact NormalizedBlowupProperties.div_mem_of_spanIn_eq_singleton ht0 htT (Or.inr rfl)
    · rw [Set.mem_singleton_iff] at ht; subst ht
      exfalso
      have hge : g ^ e ∈ span R' {t} := span_eq_of_spanIn_eq htT ▸ subset_span (Or.inl rfl)
      obtain ⟨r, hr, hrg⟩ := mem_span_singleton_iff.1 hge
      have hu : IsUnitIn O (g ^ e) := by
        refine ⟨pow_mem hgO _, pow_ne_zero _ hg0', ?_⟩
        rw [← inv_pow]; exact pow_mem hgU.2.2 _
      apply hf.2
      refine ⟨hf.1, ht0, ?_⟩
      have : t⁻¹ = r * (g ^ e)⁻¹ := by
        rw [hrg, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
        intro h0; rw [h0, zero_mul] at hrg; exact hu.2.1 hrg
      rw [this]; exact mul_mem (hR'O hr) hu.2.2
  refine ⟨g, hgS, hg0', hgU, fun s hs => NormalizedBlowupProperties.div_mem_of_spanIn_eq_singleton hg0' hg hs, hft, ?_⟩
  have hfin : span R' ({g ^ e, f} : Set K) = span R' {g ^ e} := by
    apply le_antisymm
    · rw [span_le]; rintro x (hx | hx)
      · rw [hx]; exact subset_span rfl
      · rw [Set.mem_singleton_iff.1 hx]
        refine mem_span_singleton_iff.2 ⟨f / g ^ e, hft, ?_⟩
        rw [div_mul_cancel₀]; exact pow_ne_zero _ hg0'
    · exact span_mono (by intro x hx; rw [Set.mem_singleton_iff] at hx; exact Or.inl hx)
  rw [hJ, hfin, hI, span_mul_span, Set.singleton_mul_singleton, ← pow_succ'] at hspan
  have h1 : j ∈ span R' {g ^ (e + 1)} := hspan ▸ mem_span_singleton_self j
  have h2 : g ^ (e + 1) ∈ span R' {j} := hspan ▸ mem_span_singleton_self _
  obtain ⟨r1, hr1, e1⟩ := mem_span_singleton_iff.1 h1
  obtain ⟨r2, hr2, e2⟩ := mem_span_singleton_iff.1 h2
  have hgp : g ^ (e + 1) ≠ 0 := pow_ne_zero _ hg0'
  have hq : j / g ^ (e + 1) = r1 := by rw [e1, mul_div_cancel_right₀ _ hgp]
  refine ⟨hq ▸ hr1, by rw [hq]; intro h0; rw [h0, zero_mul] at e1; exact hj0 e1, ?_⟩
  have : (j / g ^ (e + 1))⁻¹ = r2 := by
    rw [inv_div, e2, mul_div_cancel_right₀ _ hj0]
  rw [this]; exact hr2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover
