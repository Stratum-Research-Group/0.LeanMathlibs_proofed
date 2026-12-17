import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.SpanInSingleton
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.RadicalBoundaryEquations

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

def IsPrimeSpanSingletonIn (R : Subalgebra k K) (x : K) : Prop :=
  ∀ a b : K, a ∈ R → b ∈ R → a * b ∈ spanIn R {x} → a ∈ spanIn R {x} ∨ b ∈ spanIn R {x}

theorem one_notMem_spanIn_singleton {x : K} (hx : x ∈ nonUnitsIn R) : (1 : K) ∉ spanIn R {x} := by
  intro h
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 h
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero] at e
    exact one_ne_zero e
  have er : r = x⁻¹ := eq_inv_of_mul_eq_one_left e.symm
  exact hx.2 ⟨hx.1, hx0, er ▸ hr⟩

theorem mem_spanIn_singleton_of_pow_mem {x : K} (hpr : IsPrimeSpanSingletonIn R x) (hx : x ∈ nonUnitsIn R) {a : K} (ha : a ∈ R) :
    ∀ n : ℕ, a ^ n ∈ spanIn R {x} → a ∈ spanIn R {x}
  | 0, h => absurd (by simpa using h) (one_notMem_spanIn_singleton hx)
  | n + 1, h => by
    rw [pow_succ] at h
    rcases hpr _ _ (R.pow_mem ha n) ha h with h1 | h1
    · exact mem_spanIn_singleton_of_pow_mem hpr hx ha n h1
    · exact h1

end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {R : Subalgebra k K}

theorem mem_spec_of_isValuationSubalgebra_of_le {X : PointSpace k K} (hX : IsNormalVariety X) {chart O : Subalgebra k K} (hsub : spec chart ⊆ X)
    (hO : O ∈ X) (hval : IsValuationSubalgebra O) (hle : chart ≤ O) : O ∈ spec chart := by
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨R1, ⟨hR1, hdom⟩, -⟩ := hB.centre (hB.val hval).1 hle
  have e := hX.2 R1 (hsub hR1) O hO O hval hdom ⟨le_rfl, subset_rfl⟩
  rw [← e]
  exact hR1

theorem exists_isUnitIn_mul_mem_of_mem_spec {chart O : Subalgebra k K} (hOA : O ∈ spec chart) (hAR : chart ≤ R) :
    ∀ t ∈ O, ∃ s ∈ R, IsUnitIn O s ∧ s * t ∈ R := by
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨-, -, hfr⟩ := hB.spec_iff.1 hOA
  intro t ht
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hfr t ht
  refine ⟨b, hAR hb, hu, ?_⟩
  rw [show b * (a / b) = a by field_simp [hu.2.1]]
  exact hAR ha

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K}

theorem mem_spanIn_singleton_of_mem_nonUnitsIn {O : Subalgebra k K} (hRO : R ≤ O) (hval : IsValuationSubalgebra O) [IsNoetherianRing O]
    (hcen : ∀ t ∈ O, ∃ s ∈ R, IsUnitIn O s ∧ s * t ∈ R) {x : K} (hxO : x ∈ nonUnitsIn O) (hx0 : x ≠ 0)
    (hpr : IsPrimeSpanSingletonIn R x) (hxnu : x ∈ nonUnitsIn R) {z : K} (hz : z ∈ R) (hzO : z ∈ nonUnitsIn O) : z ∈ spanIn R {x} := by
  by_cases hz0 : z = 0
  · subst hz0
    exact mem_spanIn_singleton_iff.2 ⟨0, R.zero_mem, by ring⟩
  set z' : O := ⟨z, hRO hz⟩ with hz'
  set x' : O := ⟨x, hRO hxnu.1⟩ with hx'
  have hI : Ideal.span {z'} ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    exact hzO.2 ((NormalAffineChart.isUnitIn_iff_isUnit z').2 htop)
  have hK := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {z'}) hI
  have hx'0 : x' ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, hn⟩ : ∃ n, x' ∉ Ideal.span {z'} ^ n := by
    by_contra hc
    push Not at hc
    apply hx'0
    have : x' ∈ ⨅ i, Ideal.span {z'} ^ i := (Submodule.mem_iInf _).2 hc
    rw [hK] at this
    exact this
  rw [Ideal.span_singleton_pow] at hn
  have hq : x / z ^ n ∉ O := by
    intro hq
    apply hn
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨x / z ^ n, hq⟩, Subtype.ext ?_⟩
    show x / z ^ n * z ^ n = x
    field_simp
  have hinv : z ^ n / x ∈ O := by
    rcases hval (x / z ^ n) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  obtain ⟨s, hsR, hsU, hsm⟩ := hcen _ hinv
  have e : s * z ^ n = (s * (z ^ n / x)) * x := by field_simp
  have hmem : s * z ^ n ∈ spanIn R {x} := by
    rw [e]
    exact mem_spanIn_singleton_iff.2 ⟨_, hsm, rfl⟩
  rcases hpr _ _ hsR (R.pow_mem hz n) hmem with h | h
  · exfalso
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 h
    exact (mul_mem_nonUnitsIn (hRO hr) hxO).2 hsU
  · exact mem_spanIn_singleton_of_pow_mem hpr hxnu hz n h

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.RadicalBoundaryEquations
