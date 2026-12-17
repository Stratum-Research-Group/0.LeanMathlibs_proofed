import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.PointCoordinatesNearness
open Polynomial Desingularization.SemistableReduction.LocalMonomialization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {C : MonomialChart w K}
  {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P Q : C.R →ₐ[k] F)

theorem valuation_le_of_sub_le_mul {δ : ℝ≥0} (hδ : δ ≤ 1) {a : C.R} (ha : v (Q a - P a) ≤ δ * v (P a)) :
    v (Q a) ≤ v (P a) := by
  have e : Q a = P a + (Q a - P a) := by ring
  rw [e]
  refine (v.map_add _ _).trans (max_le le_rfl (ha.trans ?_))
  calc δ * v (P a) ≤ 1 * v (P a) := mul_le_mul' hδ le_rfl
    _ = v (P a) := one_mul _

theorem valuation_sub_mul_le_of_sub_le {δ : ℝ≥0} (hδ : δ ≤ 1) {a b : C.R} (ha : v (Q a - P a) ≤ δ * v (P a))
    (hb : v (Q b - P b) ≤ δ * v (P b)) : v (Q (a * b) - P (a * b)) ≤ δ * v (P (a * b)) := by
  have e : Q (a * b) - P (a * b) = (Q a - P a) * Q b + P a * (Q b - P b) := by
    simp only [map_mul]; ring
  rw [e, map_mul P, map_mul v (P a)]
  refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · calc _ ≤ (δ * v (P a)) * v (P b) := mul_le_mul' ha (valuation_le_of_sub_le_mul v P Q hδ hb)
      _ = _ := by ring
  · calc _ ≤ v (P a) * (δ * v (P b)) := mul_le_mul' le_rfl hb
      _ = _ := by ring

theorem valuation_sub_pow_le_of_sub_le {δ : ℝ≥0} (hδ : δ ≤ 1) {a : C.R} (ha : v (Q a - P a) ≤ δ * v (P a)) (n : ℕ) :
    v (Q (a ^ n) - P (a ^ n)) ≤ δ * v (P (a ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact valuation_sub_mul_le_of_sub_le v P Q hδ ih ha

end Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

theorem lipschitzOfNear_of_chartMonomialProperties {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (_hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hS : ChartHasMonicStandardPresentation k Ω w) (hM : ChartMonomialProperties k Ω w) : LipschitzOfNear k Ω w := by
  intro K C F _ _ v P Q δ hP hN hδ
  obtain ⟨-, θ, G, hstd⟩ := hS K C
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hP f).1
  have hQP := hN.1
  have hn : ∀ i, C.logNormalizer i ∈ C.R := by
    rintro (j | j)
    · exact (C.x_mem j).1
    · exact C.R.one_mem
  have ht : ∀ i, v (Q (coordsInChart C i) - P (coordsInChart C i)) ≤ δ := fun i => by
    calc _ ≤ δ * v (P ⟨C.logNormalizer i, hn i⟩) := hN.2 i (coordsInChart C i) ⟨_, hn i⟩ rfl rfl
      _ ≤ δ * 1 := mul_le_mul' le_rfl (hP1 _)
      _ = δ := mul_one _
  refine ⟨sub_le_of_coordsInChart_sub_le v P Q hstd hP1 hQP δ ht, ?_⟩
  rintro f ⟨e, he, he1, a, hfa⟩
  have he0 : e ≠ 0 := by intro h0; rw [h0] at he1; simp at he1
  have hxa : (∏ i, C.x i ^ a i) ∈ C.R := by
    have : (∏ i, C.x i ^ a i) = e⁻¹ * f := by rw [hfa, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
    rw [this]; exact C.R.mul_mem (C.inv_mem he he1) f.2
  have ha := (hM K C).1 a hxa
  let xR : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩
  have hfe : f = ⟨e, he⟩ * ∏ i, xR i ^ (a i).toNat := by
    apply Subtype.ext
    rw [hfa, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [SubmonoidClass.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg (ha i)]
  have hgx : ∀ i, v (Q (xR i) - P (xR i)) ≤ δ * v (P (xR i)) := fun i =>
    hN.2 (Sum.inl i) (xR i) (xR i) rfl rfl
  have hge : v (Q ⟨e, he⟩ - P ⟨e, he⟩) ≤ δ * v (P ⟨e, he⟩) := by
    rw [valuation_map_eq_one_of_eq_one v P hP1 _ he1, mul_one]; exact sub_le_of_coordsInChart_sub_le v P Q hstd hP1 hQP δ ht _
  have hgp : v (Q (∏ i, xR i ^ (a i).toNat) - P (∏ i, xR i ^ (a i).toNat)) ≤
      δ * v (P (∏ i, xR i ^ (a i).toNat)) :=
    Finset.prod_induction _ (fun g => v (Q g - P g) ≤ δ * v (P g))
      (fun _ _ h1 h2 => valuation_sub_mul_le_of_sub_le v P Q hδ h1 h2) (by simp)
      (fun i _ => valuation_sub_pow_le_of_sub_le v P Q hδ (hgx i) _)
  rw [hfe]; exact valuation_sub_mul_le_of_sub_le v P Q hδ hge hgp

end Desingularization.SemistableReduction.Charts
