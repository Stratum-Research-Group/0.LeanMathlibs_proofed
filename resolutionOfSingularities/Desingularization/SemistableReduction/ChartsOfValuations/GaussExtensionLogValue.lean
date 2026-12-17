import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.GaussExtensionInvariants
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

noncomputable def logValue (w : Valuation Ω ℝ≥0) (z : Ω) : ℝ := Real.log (w z : ℝ)

theorem coe_valuation_ne_zero {x : Ω} (hx : x ≠ 0) : ((w x : ℝ≥0) : ℝ) ≠ 0 := by
  rw [NNReal.coe_ne_zero]; exact (Valuation.ne_zero_iff w).2 hx

theorem logValue_mul {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) : logValue w (x * y) = logValue w x + logValue w y := by
  unfold logValue; rw [map_mul, NNReal.coe_mul, Real.log_mul (coe_valuation_ne_zero hx) (coe_valuation_ne_zero hy)]

theorem logValue_zpow (x : Ω) (n : ℤ) : logValue w (x ^ n) = n * logValue w x := by
  unfold logValue; rw [map_zpow₀, NNReal.coe_zpow, Real.log_zpow]

theorem logValue_inv (x : Ω) : logValue w x⁻¹ = - logValue w x := by
  unfold logValue; rw [map_inv₀, NNReal.coe_inv, Real.log_inv]

theorem logValue_eq_zero_iff {x : Ω} (hx : x ≠ 0) : logValue w x = 0 ↔ w x = 1 := by
  unfold logValue
  have hp : 0 < ((w x : ℝ≥0) : ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (coe_valuation_ne_zero hx).symm
  constructor
  · intro h
    rcases Real.log_eq_zero.1 h with h | h | h
    · exact absurd h (coe_valuation_ne_zero hx)
    · exact_mod_cast h
    · linarith
  · intro h; rw [h]; simp

theorem prod_zpow_eq_one_iff_sum_logValue_eq_zero {m : ℕ} {x : Fin m → Ω} (h0 : ∀ i, x i ≠ 0) (a : Fin m → ℤ) :
    ∏ i, w (x i) ^ a i = 1 ↔ ∑ i, (a i : ℝ) * logValue w (x i) = 0 := by
  have hne : ∏ i, x i ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h0 i)
  have e1 : ∏ i, w (x i) ^ a i = w (∏ i, x i ^ a i) := by simp [map_prod, map_zpow₀]
  have e2 : logValue w (∏ i, x i ^ a i) = ∑ i, (a i : ℝ) * logValue w (x i) := by
    unfold logValue
    rw [map_prod, NNReal.coe_prod, Real.log_prod (fun i _ => by
      rw [map_zpow₀, NNReal.coe_zpow]; exact zpow_ne_zero _ (coe_valuation_ne_zero (h0 i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zpow₀, NNReal.coe_zpow, Real.log_zpow]
  rw [e1, ← e2, logValue_eq_zero_iff hne]

theorem valIndep_iff_linearIndependent_logValue {m : ℕ} (x : Fin m → Ω) :
    Desingularization.MultiplicativelyIndependentValues w x ↔ (∀ i, x i ≠ 0) ∧ LinearIndependent ℚ (fun i => logValue w (x i)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun g hg i => ?_⟩
    have := h g ((prod_zpow_eq_one_iff_sum_logValue_eq_zero h0 g).2 (by simpa [zsmul_eq_mul] using hg))
    exact congrFun this i
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun g hg => funext fun i => h g ?_ i⟩
    have := (prod_zpow_eq_one_iff_sum_logValue_eq_zero h0 g).1 hg
    simpa [zsmul_eq_mul] using this

theorem card_le_of_valIndep_of_mem_span {r m : ℕ} (x0 : Fin r → Ω) {y : Fin m → Ω} (hy : Desingularization.MultiplicativelyIndependentValues w y)
    (hspan : ∀ j, logValue w (y j) ∈ Submodule.span ℚ (Set.range fun i => logValue w (x0 i))) : m ≤ r := by
  set S := Submodule.span ℚ (Set.range fun i => logValue w (x0 i))
  have hli := ((valIndep_iff_linearIndependent_logValue y).1 hy).2
  let y' : Fin m → S := fun j => ⟨_, hspan j⟩
  have h' : LinearIndependent ℚ y' := LinearIndependent.of_comp S.subtype hli
  have : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have h1 := h'.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := ℚ) (fun i => logValue w (x0 i))
  simpa using h1.trans h2

theorem logValue_mem_span_of_abhyankarInequality (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {x0 : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω}
    (hx0K : ∀ i, x0 i ∈ K) (hx0 : Desingularization.MultiplicativelyIndependentValues w x0) {h : Ω} (hh : h ∈ K) (h0 : h ≠ 0) :
    logValue w h ∈ Submodule.span ℚ (Set.range fun i => logValue w (x0 i)) := by
  by_contra hn
  have hv : Desingularization.MultiplicativelyIndependentValues w (Fin.cons h x0 : Fin (Desingularization.rationalRank (Desingularization.restrict w K) + 1) → Ω) := by
    rw [valIndep_iff_linearIndependent_logValue]
    refine ⟨fun i => Fin.cases h0 (fun j => hx0.1 j) i, ?_⟩
    have e : (fun i => logValue w ((Fin.cons h x0 : Fin (Desingularization.rationalRank (Desingularization.restrict w K) + 1) → Ω) i)) =
        Fin.cons (logValue w h) (fun i => logValue w (x0 i)) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [e, linearIndependent_finCons]
    exact ⟨((valIndep_iff_linearIndependent_logValue x0).1 hx0).2, hn⟩
  have := le_ratRank_of_valIndep hw hA hK (fun i => Fin.cases hh (fun j => hx0K j) i) hv
  omega

end Desingularization.SemistableReduction.Charts.GaussExtensionInvariants
