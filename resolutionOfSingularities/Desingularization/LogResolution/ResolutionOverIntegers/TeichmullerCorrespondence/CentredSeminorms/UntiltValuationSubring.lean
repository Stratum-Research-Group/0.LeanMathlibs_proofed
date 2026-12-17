import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.IsAlgClosed.Basic
set_option synthInstance.maxHeartbeats 200000
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace UntiltValuationSubring
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Polynomial
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem untiltRingNorm_one (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltRingNorm V ξ 1 = 1 := by
  have h := (ChartDistanceProperties.untiltFieldIsValued V ξ hξ).1 1
  rw [map_one] at h
  rw [h]
  exact (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem untiltFieldNorm_one (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)] :
    untiltFieldNorm V ξ 1 = 1 := by
  have h := (ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.2.2.2.2.1 1
  rw [map_one] at h
  rw [h, untiltRingNorm_one V hξ]

theorem mem_range_or_inv_mem_range (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)]
    (c : UntiltField V ξ) :
    c ∈ (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).range ∨ c⁻¹ ∈ (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).range := by
  obtain ⟨-, -, hmul, -, h0, -, hle⟩ := ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  by_cases hc : c = 0
  · left; exact ⟨0, by simp [hc]⟩
  rcases le_total (untiltFieldNorm V ξ c) 1 with h | h
  · left; exact (hle c).1 h
  · right
    apply (hle c⁻¹).1
    have h1 : untiltFieldNorm V ξ c * untiltFieldNorm V ξ c⁻¹ = 1 := by
      rw [← hmul, mul_inv_cancel₀ hc, untiltFieldNorm_one V hξ]
    by_contra hgt
    push Not at hgt
    have : 1 < untiltFieldNorm V ξ c * untiltFieldNorm V ξ c⁻¹ :=
      calc (1 : NNReal) < untiltFieldNorm V ξ c⁻¹ := hgt
        _ = 1 * untiltFieldNorm V ξ c⁻¹ := (one_mul _).symm
        _ ≤ untiltFieldNorm V ξ c * untiltFieldNorm V ξ c⁻¹ := by gcongr
    rw [h1] at this
    exact lt_irrefl _ this

noncomputable def untiltValuationSubring (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)] :
    ValuationSubring (UntiltField V ξ) :=
  { (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).range with mem_or_inv_mem' := mem_range_or_inv_mem_range V hξ }

theorem mem_untiltValuationSubring_iff (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)]
    (c : UntiltField V ξ) :
    c ∈ untiltValuationSubring V hξ ↔ ∃ y : UntiltRing V ξ, c = algebraMap (UntiltRing V ξ) (UntiltField V ξ) y := by
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, hy.symm⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩

theorem untiltValuationSubring_valuation_lt_one_iff (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)]
    (y : UntiltRing V ξ) :
    (untiltValuationSubring V hξ).valuation (algebraMap (UntiltRing V ξ) (UntiltField V ξ) y) < 1 ↔ untiltRingNorm V ξ y < 1 := by
  obtain ⟨-, -, hmul, -, h0, hCO, hle⟩ := ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  have hmem : algebraMap (UntiltRing V ξ) (UntiltField V ξ) y ∈ untiltValuationSubring V hξ := ⟨y, rfl⟩
  have := (untiltValuationSubring V hξ).valuation_lt_one_iff ⟨_, hmem⟩
  simp only at this
  rw [← this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hyle : untiltRingNorm V ξ y ≤ 1 := by rw [← hCO]; exact (hle _).2 ⟨y, rfl⟩
  constructor
  · intro hnu
    by_contra hge
    have hy1 : untiltRingNorm V ξ y = 1 := le_antisymm hyle (not_lt.mp hge)
    have hy0 : algebraMap (UntiltRing V ξ) (UntiltField V ξ) y ≠ 0 := by
      intro h; rw [← h0, hCO, hy1] at h; exact one_ne_zero h
    have hinv : (algebraMap (UntiltRing V ξ) (UntiltField V ξ) y)⁻¹ ∈ untiltValuationSubring V hξ := by
      apply (hle _).1
      have h1 : untiltFieldNorm V ξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) y) *
          untiltFieldNorm V ξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) y)⁻¹ = 1 := by
        rw [← hmul, mul_inv_cancel₀ hy0, untiltFieldNorm_one V hξ]
      rw [hCO, hy1, one_mul] at h1
      exact h1.le
    apply hnu
    refine ⟨⟨⟨_, hmem⟩, ⟨_, hinv⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · show algebraMap (UntiltRing V ξ) (UntiltField V ξ) y * (algebraMap (UntiltRing V ξ) (UntiltField V ξ) y)⁻¹ = 1
      exact mul_inv_cancel₀ hy0
    · show (algebraMap (UntiltRing V ξ) (UntiltField V ξ) y)⁻¹ * algebraMap (UntiltRing V ξ) (UntiltField V ξ) y = 1
      exact inv_mul_cancel₀ hy0
  · intro hlt hu
    obtain ⟨u, hu⟩ := hu
    have hcm := (u⁻¹ : (untiltValuationSubring V hξ)ˣ).1.2
    obtain ⟨c, hc⟩ := (mem_untiltValuationSubring_iff V hξ _).1 hcm
    have e : (u : untiltValuationSubring V hξ) * u⁻¹ = 1 := u.mul_inv
    have e' : algebraMap (UntiltRing V ξ) (UntiltField V ξ) y * algebraMap (UntiltRing V ξ) (UntiltField V ξ) c = 1 := by
      rw [← hc]
      have := congrArg Subtype.val e
      simpa [hu] using this
    have hn := congrArg (untiltFieldNorm V ξ) e'
    rw [hmul, hCO, hCO, untiltFieldNorm_one V hξ] at hn
    have hcle : untiltRingNorm V ξ c ≤ 1 := by rw [← hCO]; exact (hle _).2 ⟨c, rfl⟩
    have : untiltRingNorm V ξ y * untiltRingNorm V ξ c < 1 :=
      calc untiltRingNorm V ξ y * untiltRingNorm V ξ c ≤ untiltRingNorm V ξ y * 1 := by gcongr
        _ = untiltRingNorm V ξ y := mul_one _
        _ < 1 := hlt
    rw [hn] at this
    exact lt_irrefl _ this

theorem isAlgClosed_untiltField (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) [IsDomain (UntiltRing V ξ)]
    (hAC : MonicPolynomialsHaveRoots V) : IsAlgClosed (UntiltField V ξ) := by
  refine IsAlgClosed.of_exists_root _ (fun f hmon hirr => ?_)
  have hdeg : 0 < f.natDegree := Irreducible.natDegree_pos hirr
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (UntiltRing V ξ)) f
  set g := IsLocalization.integerNormalization (nonZeroDivisors (UntiltRing V ξ)) f
  have hb0 : algebraMap (UntiltRing V ξ) (UntiltField V ξ) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (UntiltRing V ξ) _)).2 (nonZeroDivisors.ne_zero hbM)
  have hgdeg : g.natDegree = f.natDegree := by
    have : (g.map (algebraMap (UntiltRing V ξ) (UntiltField V ξ))).natDegree = f.natDegree := by
      rw [hb, Polynomial.natDegree_smul_of_smul_regular]
      intro x y hxy
      simp only [Algebra.smul_def] at hxy
      exact mul_left_cancel₀ hb0 hxy
    rw [← this, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (UntiltRing V ξ) _)]
  have hg0 : g ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hgdeg; omega
  have hmonh := Polynomial.monic_integralNormalization hg0
  have hhdeg : 0 < g.integralNormalization.natDegree := by
    rw [Polynomial.natDegree_integralNormalization]; omega
  obtain ⟨y, hy⟩ := ChartDistanceProperties.untiltRingMonicHasRoot V hAC ξ hξ _ hmonh hhdeg
  set a := algebraMap (UntiltRing V ξ) (UntiltField V ξ) g.leadingCoeff
  have ha0 : a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (UntiltRing V ξ) _)).2
      (Polynomial.leadingCoeff_ne_zero.2 hg0)
  refine ⟨algebraMap (UntiltRing V ξ) _ y / a, ?_⟩
  have key := Polynomial.integralNormalization_eval₂_leadingCoeff_mul
    (by omega : 1 ≤ g.natDegree)
    (algebraMap (UntiltRing V ξ) (UntiltField V ξ)) (algebraMap (UntiltRing V ξ) _ y / a)
  rw [mul_div_cancel₀ _ ha0, Polynomial.eval₂_at_apply, hy, map_zero] at key
  have h2 : g.eval₂ (algebraMap (UntiltRing V ξ) (UntiltField V ξ)) (algebraMap (UntiltRing V ξ) _ y / a) = 0 := by
    rcases mul_eq_zero.1 key.symm with h | h
    · exact absurd (pow_eq_zero_iff'.1 h).1 ha0
    · exact h
  rw [← Polynomial.eval_map, hb, Polynomial.eval_smul, Algebra.smul_def] at h2
  exact (mul_eq_zero.1 h2).resolve_left hb0

end

end UntiltValuationSubring
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
