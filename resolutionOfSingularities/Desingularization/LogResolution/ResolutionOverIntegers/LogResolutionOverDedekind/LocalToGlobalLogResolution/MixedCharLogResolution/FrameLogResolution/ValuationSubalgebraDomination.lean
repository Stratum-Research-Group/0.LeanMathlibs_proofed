import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SplitChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialSpans
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncBoundaryIdealSucc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_le_of_mem_nonUnitsIn {O η : Subalgebra k K} (hval : IsValuationSubalgebra O) [IsNoetherianRing O] (hOη : O ≤ η) {x : K}
    (hx0 : x ≠ 0) (hxO : x ∈ nonUnitsIn O) (hxη : x ∈ nonUnitsIn η) : η ≤ O := by
  intro y hy
  by_contra hyO
  have hy0 : y ≠ 0 := by rintro rfl; exact hyO O.zero_mem
  have hzO : y⁻¹ ∈ O := by
    rcases hval y with h | h
    · exact absurd h hyO
    · exact h
  set z' : O := ⟨y⁻¹, hzO⟩ with hz'
  set x' : O := ⟨x, hxO.1⟩ with hx'
  have hI : Ideal.span {z'} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    apply hyO
    obtain ⟨u, hu⟩ := htop
    have e : ((u⁻¹ : Oˣ) : O) * z' = 1 := by rw [← hu]; exact u.inv_mul
    have e2 : (((u⁻¹ : Oˣ) : O) : K) * y⁻¹ = 1 := congrArg Subtype.val e
    have e3 : y = (((u⁻¹ : Oˣ) : O) : K) := by field_simp at e2; rw [e2]
    rw [e3]; exact ((u⁻¹ : Oˣ) : O).2
  have hK := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {z'}) hI
  have hx'0 : x' ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, hn⟩ : ∃ n, x' ∉ Ideal.span {z'} ^ n := by
    by_contra hc; push Not at hc
    apply hx'0
    have : x' ∈ ⨅ i, Ideal.span {z'} ^ i := (Submodule.mem_iInf _).2 hc
    rw [hK] at this; exact this
  rw [Ideal.span_singleton_pow] at hn
  have hq : x * y ^ n ∉ O := by
    intro hq
    apply hn
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨x * y ^ n, hq⟩, Subtype.ext ?_⟩
    show x * y ^ n * (y⁻¹) ^ n = x
    rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), mul_one]
  have hinv : (x * y ^ n)⁻¹ ∈ O := by
    rcases hval (x * y ^ n) with h | h
    · exact absurd h hq
    · exact h
  have hxinv : x⁻¹ = (x * y ^ n)⁻¹ * y ^ n := by
    field_simp
  apply hxη.2
  refine ⟨hxη.1, hx0, ?_⟩
  rw [hxinv]; exact η.mul_mem (hOη hinv) (η.pow_mem hy n)

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h1 : Dominates R₁ R₂) (h2 : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_spec_of_isValuationSubalgebra_of_le {X : PointSpace k K} (hX : IsNormalVariety X) {A O : Subalgebra k K}
    (hover : ∀ R₁ ∈ spec A, ∃ R₀ ∈ X, Dominates R₁ R₀) (hO : O ∈ X) (hval : IsValuationSubalgebra O) (hle : A ≤ O) :
    O ∈ spec A := by
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨R₁, ⟨hR₁, hdom⟩, -⟩ := hB.centre (hB.val hval).1 hle
  obtain ⟨R₀, hR₀, hd₀⟩ := hover R₁ hR₁
  have e := hX.2 R₀ hR₀ O hO O hval (dominates_trans hdom hd₀) ⟨le_rfl, subset_rfl⟩
  subst e
  have : R₁ = R₀ := le_antisymm hdom.1 hd₀.1
  rw [← this]; exact hR₁

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
