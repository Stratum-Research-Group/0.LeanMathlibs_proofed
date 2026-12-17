import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ConormalMinors
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MinorsIdealIsStable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_mono_subalgebra {A B : Subalgebra k K} (h : A ≤ B) {S : Set K} : spanIn A S ⊆ spanIn B S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x x' _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul a x _ h1 =>
    have := Submodule.smul_mem (Submodule.span B S) (⟨a, h a.2⟩ : B) h1
    simpa [Subalgebra.smul_def, spanIn] using this

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ spanIn R S) :
    a * x ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨a, ha⟩ : R) hx
  simpa [Subalgebra.smul_def, spanIn] using this

theorem spanIn_idem (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

theorem isCosupportedIn_of_one_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J π : IdealSheaf k K}
    (hJ : IsCoherentIdeal W J) (hπ : IsCoherentIdeal W π) (h : ∀ R ∈ W, (1 : K) ∈ π R → (1 : K) ∈ J R) : IsCosupportedIn W J π := by
  intro R hR f hf
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨Sπ, -, hSπA, -, hSπ⟩ := hπ A hA hAW
  obtain ⟨SJ, -, -, -, hSJ⟩ := hJ A hA hAW
  have hloc : IsLocalizationOf A R := (hB.spec_iff.1 hRA).2
  rw [hSπ R hRA] at hf
  have hfR : f ∈ R := spanIn_subset_of_subset (fun x hx => hloc.1 (hSπA hx)) hf
  obtain ⟨b, hbA, hbu, hbf⟩ := (hB.span_loc hloc).1 hf
  have hgA : b * f ∈ A := spanIn_subset_of_subset hSπA hbf
  refine ⟨hfR, ?_⟩
  by_cases hg0 : b * f = 0
  · refine ⟨1, ?_⟩
    have : f = 0 := (mul_eq_zero.1 hg0).resolve_left hbu.2.1
    rw [this, pow_one]; exact Submodule.zero_mem _
  have h1 : ∀ R₂ ∈ spec (localizationAway A (b * f)), (1 : K) ∈ spanIn R₂ SJ := by
    intro R₂ hR₂
    rw [(hB.away_chart hA hgA hg0).2] at hR₂
    obtain ⟨hR₂A, hR₂u⟩ := hR₂
    have hR₂W : R₂ ∈ W := hAW hR₂A
    have hAR₂ : A ≤ R₂ := (hB.spec_iff.1 hR₂A).2.1
    rw [← hSJ R₂ hR₂A]
    refine h R₂ hR₂W ?_
    rw [hSπ R₂ hR₂A]
    have := mul_mem_spanIn hR₂u.2.2 (spanIn_mono_subalgebra hAR₂ hbf)
    rwa [inv_mul_cancel₀ hR₂u.2.1] at this
  obtain ⟨n, hn⟩ := (hB.span_away hgA hg0).1 (hB.span_local.2 h1)
  refine ⟨n, ?_⟩
  rw [hSJ R hRA, spanIn_idem]
  rw [mul_one] at hn
  have := mul_mem_spanIn (pow_mem hbu.2.2 n) (spanIn_mono_subalgebra hloc.1 hn)
  have e : b⁻¹ ^ n * (b * f) ^ n = f ^ n := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hbu.2.1, one_pow, one_mul]
  rwa [e] at this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MinorsIdealIsStable
