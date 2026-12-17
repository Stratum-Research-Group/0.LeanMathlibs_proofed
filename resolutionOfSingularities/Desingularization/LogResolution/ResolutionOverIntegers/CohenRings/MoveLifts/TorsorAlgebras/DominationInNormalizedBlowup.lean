import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnitsInAndPrimeFactorization
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
namespace MonomialPullback

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties 

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.eq_of_dominates_of_mem_normalizedBlowup (hb : ChartAxioms k) (hv : VarietyProperties k) (hi : IdealSheafProperties k) {W : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W)
    (hJ : IsCoherentIdeal W J) : ∀ R₁ ∈ normalizedBlowup W J, ∀ R₂ ∈ normalizedBlowup W J, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) →
      Dominates O R₁ → Dominates O R₂ → R₁ = R₂ := by
  intro R₁ h₁ R₂ h₂ O hO hd₁ hd₂
  obtain ⟨R, hR, -, -, -, -, -, -, hR₁⟩ := id h₁
  obtain ⟨R', hR', -, -, -, -, -, -, hR₂⟩ := id h₂
  have e : R = R' := hW.2 R hR R' hR' O hO (dominates_trans hR₁ hd₁) (dominates_trans hR₂ hd₂)
  subst e
  obtain ⟨-, -, T, -, -, hT⟩ := hi.at_pt (isOpenSubspace_self hv hW) hJ hR
  obtain ⟨s₁, hs₁, hs10, k₁⟩ := (mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hT).1 ⟨h₁, hR₁.1⟩
  obtain ⟨s₂, hs₂, hs20, k₂⟩ := (mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hT).1 ⟨h₂, hR₂.1⟩
  have k₁' := mem_spec_normalizedBlowupChart_of_dominates hb hs₁ hs₂ k₁ k₂ hd₁ hd₂ hs10 hs20
  have hOl : IsLocalSubalgebra O := (hb.val hO).1
  exact (hb.centre hOl ((le_of_mem_spec k₂).trans hd₂.1)).unique ⟨k₁', hd₁⟩ ⟨k₂, hd₂⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.exists_mem_spec_dominates_spanIn_eq (hb : ChartAxioms k) {V : PointSpace k K} {aa : IdealSheaf k K} (haa : IsCoherentIdeal V aa) {A : Subalgebra k K}
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAV : spec A ⊆ V) {O : Subalgebra k K} (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O)
    {R₁ : Subalgebra k K} (h₁ : R₁ ∈ spec A) (hle : R₁ ≤ O) {m : K} (hm : aa R₁ = spanIn R₁ {m}) :
    ∃ Q ∈ spec A, Dominates O Q ∧ aa Q = spanIn Q {m} := by
  have hAO : A ≤ O := (le_of_mem_spec h₁).trans hle
  obtain ⟨Q, ⟨hQ, hdQ⟩, -⟩ := hb.centre (hb.val hO).1 hAO
  obtain ⟨p, hp, hpU, hQe, -⟩ := hb.atPrime (le_of_mem_spec hQ) hQ
  obtain ⟨p₁, hp₁, hp₁U, hRe, -⟩ := hb.atPrime (le_of_mem_spec h₁) h₁
  have hpp : p ≤ p₁ := by
    intro a ha
    rw [hp₁U]
    intro hU
    rw [hpU] at ha
    exact ha (isUnitIn_of_dominates hdQ (le_of_mem_spec hQ a.2) (isUnitIn_mono hle hU))
  have hRQ : R₁ ≤ Q := by rw [hQe, hRe]; exact localizationAt_anti hpp
  obtain ⟨S, -, -, -, hS⟩ := haa A hA hAV
  refine ⟨Q, hQ, hdQ, ?_⟩
  rw [hS Q hQ]
  have h1 := hS R₁ h₁
  apply Set.Subset.antisymm
  · apply Domination.spanIn_subset_of_subset_spanIn
    intro s hs
    have : s ∈ spanIn R₁ {m} := by rw [← hm, h1]; exact Submodule.subset_span hs
    exact Domination.spanIn_subset_spanIn_of_le hRQ _ this
  · apply Domination.spanIn_subset_of_subset_spanIn
    intro s hs
    rw [Set.mem_singleton_iff.1 hs]
    have : m ∈ spanIn R₁ S := by rw [← h1, hm]; exact Submodule.subset_span (Set.mem_singleton _)
    exact Domination.spanIn_subset_spanIn_of_le hRQ _ this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_div_of_spanIn_eq_of_dominates (hb : ChartAxioms k) {V : PointSpace k K}
    (hsep : ∀ R₁ ∈ V, ∀ R₂ ∈ V, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) →
      Dominates O R₁ → Dominates O R₂ → R₁ = R₂)
    (hVo : ∀ R ∈ V, ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) {aa : IdealSheaf k K} (haa : IsCoherentIdeal V aa)
    {O : Subalgebra k K} (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) {R₁ R₂ : Subalgebra k K} (h₁ : R₁ ∈ V) (h₂ : R₂ ∈ V)
    (hle₁ : R₁ ≤ O) (hle₂ : R₂ ≤ O) {m₁ m₂ : K} (hm₁ : aa R₁ = spanIn R₁ {m₁}) (hm₂ : aa R₂ = spanIn R₂ {m₂})
    (h0₁ : m₁ ≠ 0) (h0₂ : m₂ ≠ 0) : IsUnitIn O (m₁ / m₂) := by
  obtain ⟨A₁, hA₁, hR₁, hA₁V⟩ := hVo R₁ h₁
  obtain ⟨A₂, hA₂, hR₂, hA₂V⟩ := hVo R₂ h₂
  obtain ⟨Q₁, hQ₁, hd₁, e₁⟩ := exists_mem_spec_dominates_spanIn_eq hb haa hA₁ hA₁V hO hR₁ hle₁ hm₁
  obtain ⟨Q₂, hQ₂, hd₂, e₂⟩ := exists_mem_spec_dominates_spanIn_eq hb haa hA₂ hA₂V hO hR₂ hle₂ hm₂
  have hQ : Q₁ = Q₂ := hsep Q₁ (hA₁V hQ₁) Q₂ (hA₂V hQ₂) O hO hd₁ hd₂
  subst hQ
  have e : spanIn Q₁ {m₁} = spanIn Q₁ {m₂} := e₁.symm.trans e₂
  have i1 : m₁ ∈ Submodule.span Q₁ ({m₂} : Set K) := by
    show m₁ ∈ spanIn Q₁ {m₂}
    rw [← e]; exact Submodule.subset_span (Set.mem_singleton _)
  have i2 : m₂ ∈ Submodule.span Q₁ ({m₁} : Set K) := by
    show m₂ ∈ spanIn Q₁ {m₁}
    rw [e]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 i1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 i2
  have hc' : m₁ / m₂ = c := by
    rw [← hc]; show (c : K) * m₂ / m₂ = c; exact mul_div_cancel_right₀ _ h0₂
  have hd' : m₂ / m₁ = d := by
    rw [← hd]; show (d : K) * m₁ / m₁ = d; exact mul_div_cancel_right₀ _ h0₁
  refine isUnitIn_mono hd₁.1 ⟨?_, div_ne_zero h0₁ h0₂, ?_⟩
  · rw [hc']; exact c.2
  · rw [inv_div, hd']; exact d.2

end

end MonomialPullback
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
