import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.TranscendenceDegreeCount
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
include p hk

theorem valuation_algebraMap_eq_one : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1 := by
  intro c hc
  have h1 : (algebraMap k Ω c) ^ p = algebraMap k Ω c :=
    (Subfield.mem_bot_iff_pow_eq_self Ω p).1 (hk c)
  have h0 : w (algebraMap k Ω c) ≠ 0 :=
    (Valuation.ne_zero_iff w).2 ((_root_.map_ne_zero _).2 hc)
  have h2 : w (algebraMap k Ω c) ^ (p - 1) = 1 := by
    have := congrArg w h1
    rw [map_pow, ← Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le, pow_succ] at this
    exact mul_right_cancel₀ h0 (this.trans (one_mul _).symm)
  exact (pow_eq_one_iff_of_nonneg zero_le
    (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).1 h2

theorem existsChartAdjoinGaussUnits : ExistsChartAdjoinGaussUnits k Ω w := by
  have hw := valuation_algebraMap_eq_one (w := w) p hk
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  exact existsChartAdjoinGaussUnits_of_valuation_algebraMap_eq_one hw hk

theorem exists_productChart_numParamCoords_eq (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a)
    (S : Finset (Option (Fin C.r) → ℤ)) : ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), C'.c = C.c ∧ IsProductChart C a C' ∧
      (∀ κ, C.IsCenterOfFiniteType κ → C'.IsCenterOfFiniteType κ) ∧ ∀ n ∈ S, C'.IsAdaptedMonomial (laurentMonomial (fun o => Option.elim o a C.x) n) := by
  have hw := valuation_algebraMap_eq_one (w := w) p hk
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  exact exists_isProductChart_isAdaptedMonomial hw hk K C a hG S

theorem existsProductChart : ExistsProductChart k Ω w := fun K C a hG S => by
  obtain ⟨C', -, h⟩ := exists_productChart_numParamCoords_eq p hk K C a hG S
  exact ⟨C', h⟩

theorem existsProductChartCofinal : ExistsProductChartCofinal k Ω w := existsProductChartCofinal_of_existsProductChart (existsProductChart p hk)

theorem gaussAdjoinPreserves : GaussAdjoinPreserves k Ω w := by
  have hw := valuation_algebraMap_eq_one (w := w) p hk
  have hC := existsProductChartCofinal (w := w) p hk
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  intro κ K a hK hG
  refine ⟨isFinGenOverGround_sup_adjoin hw hK a, fun hE A' hA' Ψ hΨ => ?_, isThick_iff_of_isGaussTuple hk hK (isGaussTuple_fin_one_of_isGaussVariable hG) (by simp)⟩
  obtain ⟨A, hA⟩ := hK
  obtain ⟨C₀, hC₀, -⟩ := hE A hA ∅ (by simp)
  obtain ⟨C, C', -, h1, -, -, h2, h3⟩ := hC κ K a hG hE C₀ hC₀ A' hA' Ψ hΨ
  exact ⟨C', h1, h2, h3⟩

theorem isThick_iff_isThick_adjoin_of_isGaussTuple {κ : Subfield Ω} {K : IntermediateField k Ω} (h : IsFinGenOverGround κ w K) {N : ℕ} {a : Fin N → Ω}
    (hG : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple w K a) : IsThick w K ↔ IsThick w (K ⊔ adjoin k (Set.range a)) := by
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  exact isThick_iff_of_isGaussTuple hk h hG rfl

theorem trdeg_eq_numCoords_add_residueTrdeg {κ : Subfield Ω} {K : IntermediateField k Ω} (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (L : IntermediateField κ Ω)
    (hL : ∀ f, f ∈ L ↔ f ∈ K) :
    Algebra.trdeg κ L = (C.r + C.c + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) ∧ Desingularization.rationalRank (Desingularization.restrict w L) = C.r ∧ C.c = corank w L := by
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  exact ⟨(trdeg_eq_add_residueTrdeg_and_rationalRank_eq hk C hC L hL).1, (trdeg_eq_add_residueTrdeg_and_rationalRank_eq hk C hC L hL).2, numParamCoords_eq_corank hk C hC L hL⟩

theorem numParamCoords_eq_of_isCenterOfFiniteType {κ : Subfield Ω} {K : IntermediateField k Ω} (C C' : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (hC' : C'.IsCenterOfFiniteType κ) : C.c = C'.c := by
  have hK : IsFinGenOverGround κ w K := by
    obtain ⟨B, hB, -⟩ := hC
    exact ⟨B, hB⟩
  rw [(trdeg_eq_numCoords_add_residueTrdeg p hk C hC (fieldOverGround hK) fun _ => mem_fieldOverGround hK).2.2,
    (trdeg_eq_numCoords_add_residueTrdeg p hk C' hC' (fieldOverGround hK) fun _ => mem_fieldOverGround hK).2.2]

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
