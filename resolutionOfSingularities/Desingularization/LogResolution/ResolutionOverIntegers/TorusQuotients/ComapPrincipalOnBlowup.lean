import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealPrincipality
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise
universe u

namespace WeightZeroPowerIdeal
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem pow_mem_spanIn_singleton_pow_of_mem_pow {R : Subalgebra k K} {S : Set K} {a : K} {m : ℕ} (hS : ∀ s ∈ S, s ^ m ∈ spanIn R {a}) (n : ℕ) :
    ∀ x ∈ S ^ n, x ^ m ∈ spanIn R {a ^ n} := by
  induction n with
  | zero =>
    intro p hp; rw [pow_zero, Set.mem_one] at hp; subst hp; rw [one_pow, pow_zero]
    exact Submodule.subset_span rfl
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.1 hp
    obtain ⟨x, hx, hx'⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn (ih b hb)
    obtain ⟨y, hy, hy'⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn (hS c hc)
    rw [mul_pow, hx', hy', show x * a ^ n * (y * a) = (x * y) * a ^ (n + 1) by ring]
    exact mul_mem_spanIn_singleton (mul_mem hx hy)
end
end WeightZeroPowerIdeal

variable (k : Type u) [CommRing k]

theorem idealPrincipalOfComapMemBlowup_of_chartAxioms (hB : ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hN : NormalizedBlowupProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k)
    (hK : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) : IdealPrincipalOfComapMemBlowup k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp H Q hQl hQn R0 hR0 hQR0 hP
  have hr : 0 < r := H.2.2.2.2.1
  have hVv := TorsorBlowupDescent.isNormalVariety_of_torsorDescentHypotheses hV hN H
  obtain ⟨R, hR, jb, hjb, hjb0, Bn, hBn, hPB, hPR⟩ := hP
  have hR0V := comapBaseMemOfTorsorPoint_of_comapBaseMemSpecOfTorsorChart k (comapBaseMemSpecOfTorsorChart_of_krullDomainProperty k hB hK) K K' j F W V' Nn Dd r T F' Jp H R0 hR0
  have hPd : Dominates (comapBase (K := K) Q) (comapBase (K := K) R0) := TorsorBlowupDescent.dominates_comapBase hQR0
  have hRe : comapBase (K := K) R0 = R := hV.dom_eq hVv hR0V hR (TorsorBlowupDescent.isLocalSubalgebra_comapBase hQl) hPd hPR
  obtain ⟨S0, -, hS0g, hS0⟩ := WeightZeroPowerIdeal.exists_spanIn_eq_pow_mul_isUnitIn_weightZeroPowIdeal hB hV hK hnf hni hG hI hN H hR0
  rw [hRe] at hS0
  set jq : K' := algebraMap K K' jb with hjq
  have hjq0 : jq ≠ 0 := (_root_.map_ne_zero _).2 hjb0
  have hJP : ∀ f ∈ weightZeroPowIdeal F'.X Jp r R, algebraMap K K' f ∈ spanIn Q {jq} := by
    intro f hf
    have h1 : f / jb ∈ comapBase (K := K) Q := by
      apply RadiusTorsor.le_of_mem_spec hPB
      rw [hBn]
      exact RadiusTorsor.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
    have h2 : algebraMap K K' f = algebraMap K K' (f / jb) * jq := by
      rw [hjq, ← map_mul]; congr 1; field_simp
    rw [h2]; exact WeightZeroPowerIdeal.mul_mem_spanIn_singleton h1
  have hs : ∀ s ∈ S0, s ^ r ∈ spanIn Q {jq} := by
    intro s hsS
    obtain ⟨f, hf, e, he, hfe⟩ := hS0 s hsS
    obtain ⟨y, hy, hy'⟩ := RadiusTorsor.exists_eq_mul_of_mem_spanIn (hJP f hf)
    have he0 := he.2.1
    have h3 : s ^ r = (y * e⁻¹) * jq := by
      rw [mul_right_comm, ← hy', hfe]; field_simp
    rw [h3]; exact WeightZeroPowerIdeal.mul_mem_spanIn_singleton (mul_mem hy (hQR0.1 he.2.2))
  have hx : S0 ^ r ⊆ spanIn Q {jq} := by
    intro x hxS
    have h4 : x ^ r ∈ spanIn Q {jq ^ r} := WeightZeroPowerIdeal.pow_mem_spanIn_singleton_pow_of_mem_pow hs r x hxS
    have h5 : x ∈ idealIntegralClosure Q {jq} := by
      refine (hIc.pow hr).1 ?_
      rw [Submodule.span_pow, Set.singleton_pow]
      change x ^ r ∈ idealIntegralClosure Q (spanIn Q {jq ^ r})
      rw [(hIc.span (R := Q) (I := {jq ^ r})).2.1]
      exact (hIc.span (R := Q) (I := {jq ^ r})).2.2.1 h4
    rwa [hIc.princ hQn] at h5
  set I : Submodule Q K' := Submodule.span Q S0 with hIdef
  have hIr : I ^ r = Submodule.span Q {jq} := by
    apply le_antisymm
    · rw [hIdef, Submodule.span_pow]; exact Submodule.span_le.2 hx
    · rw [Submodule.span_singleton_le_iff_mem, hIdef, Submodule.span_pow]
      have h6 : jq ∈ idealPow Jp r R0 := hjb.2 R0 hR0 hRe.ge
      rw [WeightZeroPowerIdeal.idealPow_eq_spanIn_pow hS0g] at h6
      exact RadiusTorsor.spanIn_mono hQR0.1 subset_rfl h6
  have hmul : I * I ^ (r - 1) = Submodule.span Q {jq} := by
    rw [← pow_succ', Nat.sub_add_cancel hr, hIr]
  obtain ⟨a, -, ha⟩ := hB.princ_factor hQl hjq0 hmul
  refine ⟨a, ?_⟩
  rw [hS0g, WeightZeroPowerIdeal.spanIn_spanIn_of_le hQR0.1]
  show ((I : Submodule Q K') : Set K') = _
  rw [ha]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
