import Foliation.Curves.GlobalStep.PointOfNormalizedBlowup
import Foliation.Compat.Patching.NormalizedBlowupIntegrallyClosed

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem map_zero_of_multiplicativeOn {S : Subalgebra k L} {vt : L → ℝ}
    (hm : ∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b))
    (hn : ∀ a ∈ nonUnits S, vt a < 1) : vt 0 = 0 := by
  have h0 : (0 : L) ∈ nonUnits S := ⟨S.zero_mem, fun h => h.2.1 rfl⟩
  have h1 := hn 0 h0
  have h2 := (hm 0 S.zero_mem 0 S.zero_mem).1
  rw [mul_zero] at h2
  have : vt 0 * (1 - vt 0) = 0 := by rw [mul_sub, mul_one, ← h2, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

theorem exists_fraction_with_value_ne_zero [Desingularization.PerfectBaseField k] (At S : Subalgebra k L) (hAtN : IsNormal At) (hAtS : At ≤ S)
    (vt : L → ℝ) (hv1 : vt 1 = 1) (hvS : ∀ a ∈ S, 0 ≤ vt a ∧ vt a ≤ 1)
    (hm : ∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b))
    (hn : ∀ a ∈ nonUnits S, vt a < 1)
    (G : Set L) (hGAt : G ⊆ At) (j : L) (hjAt : j ∈ At) (hvj : vt j ≠ 0)
    (R : Subalgebra k L) (hR : R ∈ spec At) (hd : Dominates S R)
    (hST : S ∈ spec (normalization (Algebra.adjoin k ((R : Set L) ∪ (fun f => f / j) '' spanIn R G)))) :
    ∀ z ∈ S, ∃ x ∈ At, ∃ y ∈ At, vt y ≠ 0 ∧ z = x / y := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  have h0 := map_zero_of_multiplicativeOn hm hn
  let Q := semivaluationSupport At S hAtS vt h0 hvS hm
  have hQ : Q.IsPrime := semivaluationSupport_isPrime At S hAtS vt h0 hv1 hvS hm
  set Al := localizationAt At Q with hAl
  have hAlN : IsNormal Al := fun x hx => Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hQ hAtN x hx
  have hAtAl : ∀ a ∈ At, a ∈ Al := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hinvAl : ∀ b ∈ At, vt b ≠ 0 → b⁻¹ ∈ Al := fun b hb hv =>
    Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, fun h => hv ((mem_semivaluationSupport (hAS := hAtS) ⟨b, hb⟩).1 h), rfl⟩)
  have hRAl : R ≤ Al := by
    intro x hx
    obtain ⟨a, ha, b, hb', hu, rfl⟩ := (Localizations.mem_spec_iff.1 hR).2.2 x hx
    rw [div_eq_mul_inv]
    exact Al.mul_mem (hAtAl a ha)
      (hinvAl b hb' (map_ne_zero_of_isUnitIn_of_multiplicativeOn hv1 hm (Localizations.IsUnitIn.mono hd.1 hu)))
  have hspanAl : ∀ y ∈ spanIn R G, y ∈ Al := by
    intro y hy
    unfold spanIn at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hAtAl x (hGAt hx)
    | zero => exact Al.zero_mem
    | add x y _ _ hx hy => exact Al.add_mem hx hy
    | smul a x _ hx => rw [Algebra.smul_def]; exact Al.mul_mem (hRAl a.2) hx
  have hT0 : Algebra.adjoin k ((R : Set L) ∪ (fun f => f / j) '' spanIn R G) ≤ Al := by
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨y', hy', rfl⟩)
    · exact hRAl hy
    · show y' / j ∈ Al
      rw [div_eq_mul_inv]; exact Al.mul_mem (hspanAl y' hy') (hinvAl j hjAt hvj)
  have hTAl := NormalizedBlowupChartDescription.normalize_le hb hT0 hAlN
  have hfrac : ∀ x ∈ Al, ∃ a ∈ At, ∃ b ∈ At, vt b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb', hu, rfl⟩ := (Localizations.isLocalizationOf_localizationAt hQ).2 x hx
    refine ⟨a, ha, b, hb', fun h => ?_, rfl⟩
    exact (Localizations.mem_iff_not_isUnitIn_localizationAt hQ ⟨b, hb'⟩).1 ((mem_semivaluationSupport (hAS := hAtS) ⟨b, hb'⟩).2 h) hu
  have hSAl : S ≤ Al := by
    intro z hz
    obtain ⟨a, ha, b, hbT, hu, rfl⟩ := (Localizations.mem_spec_iff.1 hST).2.2 z hz
    obtain ⟨x, hx, y, hy, hvy, hby⟩ := hfrac b (hTAl hbT)
    have hb0 : b ≠ 0 := hu.2.1
    have hvb : vt b ≠ 0 := map_ne_zero_of_isUnitIn_of_multiplicativeOn hv1 hm hu
    have hy0 : y ≠ 0 := fun h => hvy (by rw [h, h0])
    have hxby : x = b * y := by rw [hby]; field_simp
    have hvx : vt x ≠ 0 := by
      rw [hxby, (hm b hu.1 y (hAtS hy)).1]; exact mul_ne_zero hvb hvy
    have hbinv : b⁻¹ = y * x⁻¹ := by rw [hby, inv_div, div_eq_mul_inv]
    rw [div_eq_mul_inv, hbinv]
    exact Al.mul_mem (hTAl ha) (Al.mul_mem (hAtAl y hy) (hinvAl x hx hvx))
  intro z hz
  exact hfrac z (hSAl hz)

end

end Foliation.Curves.GlobalStep
