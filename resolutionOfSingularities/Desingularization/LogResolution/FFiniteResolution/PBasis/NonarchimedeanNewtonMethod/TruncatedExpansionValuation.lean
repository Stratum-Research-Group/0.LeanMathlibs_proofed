import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.ExpandedSystem
import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.JacobianSeparability
open scoped NNReal
open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

section
variable (p : ℕ) {E : Type*} [Field E] (K0 : Subfield E)
variable {kst : Type*} [Field kst] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {Jc : Type*} [Fintype Jc] {eI : Jc → α ⊕ β → ℕ} {ex : kst → Jc → kst} {c0 : α → K0} {alK : kst → K0}
variable {γ J : Type*} [Fintype γ] [DecidableEq γ] [Fintype J]
variable {P : γ ⊕ β → J → MvPolynomial γ kst} {T : J → K0}
variable (w : Valuation E ℝ≥0)

theorem valuation_sub_aeval_truncatedExpansion_le [hp : Fact p.Prime] [CharP E p] (s : α ⊕ β → kst) (χ : kst →+* E)
    (hex : ∀ c, c = ∑ I, (∏ i, s i ^ eI I i) * ex c I ^ p) {ρ0 : ℝ≥0} (hρ : ρ0 ≤ 1)
    (hcl : ∀ c, w (χ c - alK c) ≤ ρ0) (hc0 : ∀ i, (c0 i : E) = χ (s (Sum.inl i))) (hs1 : ∀ i, w (χ (s i)) ≤ 1)
    (n : ℕ) (c : kst) :
    w (χ c - aeval (fun k => χ (s (Sum.inr k))) (truncatedExpansion p K0 eI ex c0 alK n c)) ≤ ρ0 ^ (n + 1) := by
  induction n generalizing c with
  | zero => rw [aeval_truncatedExpansion_zero]; simpa using hcl c
  | succ n ih =>
    have hV : taylorPoint K0 c0 (fun k => χ (s (Sum.inr k))) = fun i => χ (s i) := by
      funext i; cases i with
      | inl i => simp [taylorPoint, hc0]
      | inr k => simp [taylorPoint]
    have e : χ c = ∑ I, (∏ i, taylorPoint K0 c0 (fun k => χ (s (Sum.inr k))) i ^ eI I i) * χ (ex c I) ^ p := by
      conv_lhs => rw [hex c]
      rw [map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hV, map_mul, map_pow, map_prod]
      simp only [map_pow]
    have h0 : ∀ i, w (c0 i : E) ≤ 1 := fun i => by rw [hc0]; exact hs1 _
    rw [aeval_truncatedExpansion_succ]
    conv_lhs => rw [e]
    rw [← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le w fun I _ => ?_
    rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
    calc _ ≤ 1 * (ρ0 ^ (n + 1)) ^ p := mul_le_mul' (valuation_prod_taylorPoint_pow_le_one w h0 (fun k => hs1 _) I) (pow_le_pow_left' (ih _) _)
      _ ≤ ρ0 ^ (n + 1 + 1) := by
        rw [one_mul, ← pow_mul]
        exact pow_le_pow_of_le_one zero_le hρ (by have := hp.out.two_le; nlinarith)

theorem valuation_aeval_systemRightSide_sub_self_le [Fact p.Prime] [CharP E p] (s : α ⊕ β → kst) (χ : kst →+* E)
    (hex : ∀ c, c = ∑ I, (∏ i, s i ^ eI I i) * ex c I ^ p) {ρ0 : ℝ≥0} (hρ : ρ0 ≤ 1)
    (hcl : ∀ c, w (χ c - alK c) ≤ ρ0) (hc0 : ∀ i, (c0 i : E) = χ (s (Sum.inl i))) (hs1 : ∀ i, w (χ (s i)) ≤ 1)
    (g : γ → E) (hP : ∀ j, Sum.elim g (fun k => χ (s (Sum.inr k))) j = ∑ I, (T I : E) * (eval₂ χ g (P j I)) ^ p)
    {B Tb : ℝ≥0} (hB : 1 ≤ B) (hg : ∀ i, w (g i) ≤ B) (hT : ∀ I, w (T I : E) ≤ Tb)
    (Dm : ℕ) (hdeg : ∀ j I, ∀ m ∈ (P j I).support, ∑ i ∈ m.support, m i ≤ Dm) (n : ℕ) (j : γ ⊕ β) :
    w (aeval (Sum.elim g (fun k => χ (s (Sum.inr k)))) (systemRightSide p K0 eI ex c0 alK P T n j) -
      Sum.elim g (fun k => χ (s (Sum.inr k))) j) ≤ Tb * (B ^ Dm * ρ0 ^ (n + 1)) ^ p := by
  rw [aeval_systemRightSide]
  conv_lhs => rw [hP j]
  rw [← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le w fun I _ => ?_
  rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
  refine mul_le_mul' (hT I) (pow_le_pow_left' ?_ _)
  rw [aeval_expandedPolynomial, eval₂_eq, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le w fun m hm => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← sub_mul, map_mul, Valuation.map_sub_swap]
  calc _ ≤ ρ0 ^ (n + 1) * B ^ Dm :=
        mul_le_mul' (valuation_sub_aeval_truncatedExpansion_le p K0 w s χ hex hρ hcl hc0 hs1 n _)
          (valuation_prod_pow_le_of_sum_le w (V := Sum.elim g (fun k => χ (s (Sum.inr k)))) hB (fun i => by simpa using hg i) m
            (hdeg j I m hm))
    _ = B ^ Dm * ρ0 ^ (n + 1) := mul_comm _ _

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
