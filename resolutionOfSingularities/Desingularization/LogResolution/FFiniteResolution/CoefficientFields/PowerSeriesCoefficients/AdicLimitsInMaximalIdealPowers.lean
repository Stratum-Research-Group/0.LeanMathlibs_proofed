import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationSummation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisOfAdicFiner
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CenterLocalization
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Taylor
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits

variable {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_coeff_prod_one_add_mul_le (t : Ω) (s : Multiset Ω) (hs : ∀ e ∈ s, w e * w t ≤ 1) :
    ∀ k, w ((s.map fun e => 1 + C e * X).prod.coeff k) * w t ^ k ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => intro k; rcases k with _ | k <;> simp [coeff_one]
  | cons a s ih =>
    intro k
    have ih' := ih (fun e he => hs e (Multiset.mem_cons_of_mem he))
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons]
    set P := (s.map fun e => 1 + C e * X).prod
    have e1 : (1 + C a * X) * P = P + C a * (P * X) := by ring
    rw [e1, coeff_add, coeff_C_mul]
    rcases k with _ | k
    · simpa [coeff_mul_X_zero] using ih' 0
    · rw [coeff_mul_X]
      calc w (P.coeff (k + 1) + a * P.coeff k) * w t ^ (k + 1)
          ≤ max (w (P.coeff (k + 1))) (w (a * P.coeff k)) * w t ^ (k + 1) :=
            by gcongr; exact w.map_add _ _
        _ = max (w (P.coeff (k + 1)) * w t ^ (k + 1)) ((w a * w t) * (w (P.coeff k) * w t ^ k)) := by
            rw [max_mul_of_nonneg _ _ (by positivity), map_mul]; congr 1; ring
        _ ≤ 1 := max_le (ih' _) (mul_le_one' ha (ih' k))

theorem valuation_coeff_prod_one_add_mul_lt (t : Ω) (s : Multiset Ω) (hs : ∀ e ∈ s, w e * w t < 1) :
    ∀ k, 1 ≤ k → w ((s.map fun e => 1 + C e * X).prod.coeff k) * w t ^ k < 1 := by
  induction s using Multiset.induction_on with
  | empty => intro k hk; rcases k with _ | k
             · omega
             · simp [coeff_one]
  | cons a s ih =>
    intro k hk
    have hs' : ∀ e ∈ s, w e * w t < 1 := fun e he => hs e (Multiset.mem_cons_of_mem he)
    have ih' := ih hs'
    have hle := valuation_coeff_prod_one_add_mul_le w t s (fun e he => (hs' e he).le)
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons]
    set P := (s.map fun e => 1 + C e * X).prod
    have e1 : (1 + C a * X) * P = P + C a * (P * X) := by ring
    rw [e1, coeff_add, coeff_C_mul]
    rcases k with _ | k
    · omega
    · rw [coeff_mul_X]
      calc w (P.coeff (k + 1) + a * P.coeff k) * w t ^ (k + 1)
          ≤ max (w (P.coeff (k + 1))) (w (a * P.coeff k)) * w t ^ (k + 1) :=
            by gcongr; exact w.map_add _ _
        _ = max (w (P.coeff (k + 1)) * w t ^ (k + 1)) ((w a * w t) * (w (P.coeff k) * w t ^ k)) := by
            rw [max_mul_of_nonneg _ _ (by positivity), map_mul]; congr 1; ring
        _ < 1 := max_lt (ih' _ (by omega)) (mul_lt_one_of_nonneg_of_lt_one_left (by positivity) ha (hle k))

theorem X_sub_C_eq_C_neg_mul_one_add {z : Ω} (hz : z ≠ 0) : X - C z = C (-z) * (1 + C (-z⁻¹) * X) := by
  rw [mul_add, mul_one, ← mul_assoc, ← C_mul, neg_mul_neg, mul_inv_cancel₀ hz, C_1, one_mul, C_neg]; ring

theorem exists_hasseDeriv_eval_eq_mul_coeff_prod [IsAlgClosed Ω] (f : Polynomial Ω) (a : Ω) (hfa : f.eval a = 0) (hd : (derivative f).eval a ≠ 0) :
    ∃ (L : Ω) (es : Multiset Ω), (derivative f).eval a = L ∧
      (∀ e ∈ es, ∃ ζ, ζ ≠ 0 ∧ f.eval (ζ + a) = 0 ∧ e = -ζ⁻¹) ∧
      ∀ k, (hasseDeriv (k + 1) f).eval a = L * ((es.map fun e => 1 + C e * X).prod.coeff k) := by
  classical
  set g := taylor a f with hgdef
  have hc : ∀ n, g.coeff n = (hasseDeriv n f).eval a := fun n => by rw [hgdef, taylor_coeff]
  have hg : C g.leadingCoeff * (g.roots.map (fun z => X - C z)).prod = g :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  set s0 := g.roots.filter (· = 0)
  set s1 := g.roots.filter (· ≠ 0)
  have hsplit : g.roots = s0 + s1 := (Multiset.filter_add_not _ _).symm
  have h0 : (s0.map fun z => X - C z).prod = X ^ Multiset.card s0 := by
    rw [Multiset.map_congr rfl (g := fun _ => (X : Polynomial Ω)) (fun z hz => by rw [(Multiset.mem_filter.1 hz).2]; simp),
      Multiset.map_const', Multiset.prod_replicate]
  set es := s1.map fun z => -z⁻¹
  set P := (es.map fun e => 1 + C e * X).prod
  have h1 : (s1.map fun z => X - C z).prod = C (s1.map fun z => -z).prod * P := by
    rw [Multiset.map_congr rfl (g := fun z => C (-z) * (1 + C (-z⁻¹) * X))
      (fun z hz => X_sub_C_eq_C_neg_mul_one_add (Multiset.mem_filter.1 hz).2), Multiset.prod_map_mul, map_multiset_prod,
      Multiset.map_map]
    simp only [P, es, Multiset.map_map]; rfl
  set M := (s1.map fun z => -z).prod
  set m := Multiset.card s0
  have hgeq : g = C (g.leadingCoeff * M) * (X ^ m * P) := by
    have e2 : C g.leadingCoeff * (g.roots.map (fun z => X - C z)).prod = C (g.leadingCoeff * M) * (X ^ m * P) := by
      rw [hsplit, Multiset.map_add, Multiset.prod_add, h0, h1, C_mul]; ring
    exact hg.symm.trans e2
  have hP0 : P.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_multiset_prod]; simp [P, es, Multiset.map_map, Function.comp_def, Multiset.map_const', Multiset.prod_replicate]
  have hcoef : ∀ n, g.coeff n = g.leadingCoeff * M * (if m ≤ n then P.coeff (n - m) else 0) := by
    intro n; conv_lhs => rw [hgeq]
    rw [coeff_C_mul, coeff_X_pow_mul']
  have hc1 := hcoef 1
  have hc0 := hcoef 0
  rw [hc, hasseDeriv_one] at hc1
  rw [hc, hasseDeriv_zero, LinearMap.id_apply, hfa] at hc0
  have hm1 : m ≤ 1 := by
    by_contra hm; rw [if_neg hm, mul_zero] at hc1; exact hd hc1
  have hLM : g.leadingCoeff * M ≠ 0 := by
    intro h0'; rw [h0', zero_mul] at hc1; exact hd hc1
  have hm0 : m ≠ 0 := by
    intro hm; rw [hm, if_pos le_rfl, Nat.sub_zero, hP0, mul_one] at hc0; exact hLM hc0.symm
  have hm : m = 1 := by omega
  refine ⟨g.leadingCoeff * M, es, ?_, ?_, ?_⟩
  · rw [hc1, hm, if_pos le_rfl, Nat.sub_self, hP0, mul_one]
  · intro e he
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 he
    have hz' := Multiset.mem_filter.1 hz
    have hr := (mem_roots'.1 hz'.1).2
    refine ⟨z, hz'.2, ?_, rfl⟩
    have := hr.eq_zero
    rwa [hgdef, taylor_eval] at this
  · intro k
    rw [← hc, hcoef, hm, if_pos (by omega), Nat.add_sub_cancel]

set_option maxHeartbeats 600000 in
theorem valuation_pow_mul_hasseDeriv_le_derivative [IsAlgClosed Ω] (f : Polynomial Ω) (a t : Ω) (r : ℝ≥0) (hfa : f.eval a = 0)
    (hd : (derivative f).eval a ≠ 0) (hroots : ∀ z, f.eval z = 0 → z ≠ a → r ≤ w (a - z)) (ht : w t ≤ r)
    (j : ℕ) (hj : 1 ≤ j) : w (t ^ (j - 1) * (hasseDeriv j f).eval a) ≤ w ((derivative f).eval a) := by
  obtain ⟨L, es, hL, hes, hk⟩ := exists_hasseDeriv_eval_eq_mul_coeff_prod f a hfa hd
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hb := valuation_coeff_prod_one_add_mul_le w t es (fun e he => by
    obtain ⟨z, hz0, hz, rfl⟩ := hes e he
    have hrz := hroots _ hz (by intro h; apply hz0; linear_combination h)
    have e1 : a - (z + a) = -z := by ring
    rw [e1, Valuation.map_neg] at hrz
    rw [Valuation.map_neg, map_inv₀, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ (ht.trans hrz) (by positivity)) k
  rw [Nat.add_sub_cancel, hk, hL, map_mul, map_mul, map_pow]
  calc w t ^ k * (w L * w ((es.map fun e => 1 + C e * X).prod.coeff k))
      = w L * (w ((es.map fun e => 1 + C e * X).prod.coeff k) * w t ^ k) := by ring
    _ ≤ w L * 1 := by gcongr
    _ = w L := mul_one _

set_option maxHeartbeats 600000 in
theorem valuation_pow_mul_hasseDeriv_lt_derivative [IsAlgClosed Ω] (f : Polynomial Ω) (a t : Ω) (r : ℝ≥0) (hfa : f.eval a = 0)
    (hd : (derivative f).eval a ≠ 0) (hroots : ∀ z, f.eval z = 0 → z ≠ a → r ≤ w (a - z)) (ht : w t < r)
    (j : ℕ) (hj : 2 ≤ j) : w (t ^ (j - 1) * (hasseDeriv j f).eval a) < w ((derivative f).eval a) := by
  obtain ⟨L, es, hL, hes, hk⟩ := exists_hasseDeriv_eval_eq_mul_coeff_prod f a hfa hd
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hb := valuation_coeff_prod_one_add_mul_lt w t es (fun e he => by
    obtain ⟨z, hz0, hz, rfl⟩ := hes e he
    have hrz := hroots _ hz (by intro h; apply hz0; linear_combination h)
    have e1 : a - (z + a) = -z := by ring
    rw [e1, Valuation.map_neg] at hrz
    rw [Valuation.map_neg, map_inv₀, ← div_eq_inv_mul]
    have hpos : 0 < w z := (w.pos_iff).2 hz0
    exact (div_lt_one hpos).2 (ht.trans_le hrz)) k (by omega)
  have hL0 : w L ≠ 0 := by rw [← hL]; exact (w.ne_zero_iff).2 hd
  rw [Nat.add_sub_cancel, hk, hL, map_mul, map_mul, map_pow]
  calc w t ^ k * (w L * w ((es.map fun e => 1 + C e * X).prod.coeff k))
      = w L * (w ((es.map fun e => 1 + C e * X).prod.coeff k) * w t ^ k) := by ring
    _ < w L * 1 := by gcongr
    _ = w L := mul_one _

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def PowSubDivMemOfAdjoinRamified : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σn σnn : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ)
    (rc : StepRecord p w σ.toUniformizationState) (rcn : StepRecord p w σn.toUniformizationState), IsAdjoinRootStep p w σ σn rc → IsRamifiedStepFull p w σn σnn rcn →
    rcn.j = rc.j → rcn.a = rc.a →
    ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (βn βnn : Ω),
      RefinesStateBoundary d σn.toUniformizationState → RefinesStateBoundary d σnn.toUniformizationState → IsMonomialFactorOfU d σn.toUniformizationState βn → IsMonomialFactorOfU d σnn.toUniformizationState βnn →
      QuotientsOfPairsIntegral d (stepPairsFull p w σn rcn βn βnn 0) → QuotientsOfPairsIntegral d (chartPairs p w σnn) → QuotientsOfPairsIntegral d {(βnn, (1 : Ω))} →
      (σ.U ^ p ^ rc.j - rc.a) / ((σn.U - rcn.c) ^ p ^ rc.j * d.boundaryProd) ∈ adicCompletion w d.R.toSubring

def PowSubDivMemOfAdjoinExchange : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σn σnn : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ)
    (rc : StepRecord p w σ.toUniformizationState) (rcn : StepRecord p w σn.toUniformizationState), IsAdjoinRootStep p w σ σn rc → IsExchangeStepFull p w σn σnn rcn →
    rcn.j = rc.j → rcn.a = rc.a →
    ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (βn βnn : Ω),
      RefinesStateBoundary d σn.toUniformizationState → RefinesStateBoundary d σnn.toUniformizationState → IsMonomialFactorOfU d σn.toUniformizationState βn → IsMonomialFactorOfU d σnn.toUniformizationState βnn →
      QuotientsOfPairsIntegral d (stepPairsFull p w σn rcn βn βnn 0) → QuotientsOfPairsIntegral d (chartPairs p w σnn) → QuotientsOfPairsIntegral d {(βnn, (1 : Ω))} →
      ∀ hl : rcn.Sp.ambientSubring, (hl : Ω) = rcn.h →
        (σ.U ^ p ^ rc.j - rc.a) / (rcn.b ^ p ^ rc.j * rcn.sig hl * βnn) ∈ adicCompletion w d.R.toSubring

def PowSubValLtOfAdjoinExchange : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σn σnn : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ)
    (rc : StepRecord p w σ.toUniformizationState) (rcn : StepRecord p w σn.toUniformizationState), IsAdjoinRootStep p w σ σn rc → IsExchangeStepFull p w σn σnn rcn →
    rcn.j = rc.j → rcn.a = rc.a → ∀ βnn : Ω, βnn ≠ 0 → w βnn = w σnn.U →
      ∀ hl : rcn.Sp.ambientSubring, (hl : Ω) = rcn.h →
        rcn.sig hl ≠ 0 ∧ w (rcn.b ^ p ^ rc.j * rcn.sig hl * βnn) < infDist w σ.U σ.l ^ p ^ rc.j

namespace MaxIdealPowLimits

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem infDist_le_of_subset (U : Ω) {A B : Set Ω} (hAB : A ⊆ B) (hA : A.Nonempty) : infDist w U B ≤ infDist w U A := by
  haveI : Nonempty A := hA.to_subtype
  exact le_ciInf fun c => ciInf_le (OrderBot.bddBelow _) (⟨c, hAB c.2⟩ : B)

end MaxIdealPowLimits

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem existsAdjoinRootRecordMonomial_of_powSubDivMem_of_valLt (hPowSubDivMemOfAdjoinRamified : PowSubDivMemOfAdjoinRamified.{u} p) (h34 : PowSubDivMemOfAdjoinExchange.{u} p) (hPowSubValLtOfAdjoinExchange : PowSubValLtOfAdjoinExchange.{u} p) : ExistsAdjoinRootRecordMonomial.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σn σnn rc rcn h32 h3x hj ha κ N τ d βn βnn hM1n hM1nn hM3n hNextBetaMemMaximalIdealPower
    hNotPthPower hRB hCP hβ
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hμR : d.boundaryProd ∈ d.R.toSubring := Subring.prod_mem _ fun i _ => (d.x i).2
  have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx0 i
  have hμ : d.boundaryProd ∈ adicCompletion w d.R.toSubring := mem_adicCompletion_of_mem w _ hμR
  have hfa : rc.f.eval rc.a = 0 := h32.2.2.2.2.2.2.2.2.1
  have hd : (derivative rc.f).eval rc.a ≠ 0 := h32.2.2.2.2.2.2.2.2.2.1
  have hroots := h32.2.2.2.2.2.2.2.2.2.2.1
  have hUU : σn.U = σ.U := h32.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub : (σ.l : Set Ω) ⊆ (σn.l : Set Ω) := by
    rw [h32.2.2.2.2.2.2.2.2.2.2.2.1]
    exact fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have hdist : infDist w σn.U σn.l ≤ infDist w σ.U σ.l := by
    rw [hUU]; exact infDist_le_of_subset w σ.U hsub ⟨0, σ.l.zero_mem⟩
  rcases h3x with h3 | h3
  · have hk : rcn.kind = 1 := h3.1
    have hdc : w (σn.U - rcn.c) = infDist w σn.U σn.l := h3.2.2.2.2.2.2.2.2.2.2.1
    have hne : ∀ g ∈ σn.l, w (σn.U - rcn.c) ≠ w g := h3.2.2.2.2.2.2.2.2.2.2.2.1
    have hU0 : σn.U - rcn.c ≠ 0 := by
      intro h0; exact hne 0 σn.l.zero_mem (by rw [h0])
    set t := (σn.U - rcn.c) ^ p ^ rc.j with ht
    have hwt : w t ≤ infDist w σ.U σ.l ^ p ^ rc.j := by
      rw [ht, map_pow, hdc]; exact pow_le_pow_left₀ (by positivity) hdist _
    refine ⟨t * d.boundaryProd, mul_ne_zero (pow_ne_zero _ hU0) hμ0, ?_, ?_⟩
    · exact hPowSubDivMemOfAdjoinRamified Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σn σnn rc rcn h32 h3 hj ha κ N τ d βn βnn hM1n hM1nn hM3n hNextBetaMemMaximalIdealPower
        hNotPthPower hCP hβ
    · intro j hj2
      have hle := MaxIdealPowLimits.valuation_pow_mul_hasseDeriv_le_derivative w rc.f rc.a t _ hfa hd hroots hwt j (by omega)
      have hmem : ((σn.U - rcn.c) ^ (p ^ rc.j * (j - 1)) * (hasseDeriv j rc.f).eval rc.a,
          (derivative rc.f).eval rc.a) ∈ adjoinRootRecordPairs p w σn rcn βnn rc.f rc.a (p ^ rc.j) :=
        ⟨j, hj2, Or.inl ⟨hk, rfl⟩⟩
      have h1 := (hRB _ hmem hd).1 (by rw [pow_mul]; exact hle)
      rw [pow_mul] at h1
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have e : (t * d.boundaryProd) ^ (k + 2 - 1) * (hasseDeriv (k + 2) rc.f).eval rc.a / (derivative rc.f).eval rc.a / d.boundaryProd
          = t ^ (k + 2 - 1) * (hasseDeriv (k + 2) rc.f).eval rc.a / (derivative rc.f).eval rc.a * d.boundaryProd ^ k := by
        rw [show k + 2 - 1 = k + 1 by omega]; field_simp; ring
      rw [e]
      exact mul_mem_adicCompletion w _ hw h1 ((completionSubring w _ hw).pow_mem hμ k)
  · have hk : rcn.kind = 2 := h3.1
    have hb0 : rcn.b ≠ 0 := h3.2.2.2.2.2.2.2.2.2.1
    have hex : ∃ hl : rcn.Sp.ambientSubring, (hl : Ω) = rcn.h ∧ IsMonomialInChart p w σnn.ch (rcn.sig hl) :=
      h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hl, hhl, -⟩ := hex
    have hβ0 : βnn ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hNextBetaMemMaximalIdealPower.1
    obtain ⟨hs0, hwt⟩ := hPowSubValLtOfAdjoinExchange Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σn σnn rc rcn h32 h3 hj ha βnn hβ0 hNextBetaMemMaximalIdealPower.2.1 hl hhl
    refine ⟨rcn.b ^ p ^ rc.j * rcn.sig hl * βnn, mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb0) hs0) hβ0, ?_, ?_⟩
    · exact h34 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σn σnn rc rcn h32 h3 hj ha κ N τ d βn βnn hM1n hM1nn hM3n hNextBetaMemMaximalIdealPower
        hNotPthPower hCP hβ hl hhl
    · intro j hj2
      have hlt := MaxIdealPowLimits.valuation_pow_mul_hasseDeriv_lt_derivative w rc.f rc.a _ _ hfa hd hroots hwt j hj2
      have hmem : ((rcn.b ^ p ^ rc.j * rcn.sig hl * βnn) ^ (j - 1) * (hasseDeriv j rc.f).eval rc.a,
          (derivative rc.f).eval rc.a) ∈ adjoinRootRecordPairs p w σn rcn βnn rc.f rc.a (p ^ rc.j) :=
        ⟨j, hj2, Or.inr ⟨hk, hl, hhl, rfl⟩⟩
      exact (hRB _ hmem hd).2 hlt

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace MaxIdealPowLimits

variable {p : ℕ} {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

omit [CharP Ω p] in
theorem valuation_le_one_of_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) {g : Ω} (hg : g ∈ S.ambientSubring) :
    w g ≤ 1 := by
  have hg' : g ∈ S.S.map l.val := hg
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hg'
  obtain ⟨_, _, _, hle, _⟩ := S.regm
  exact hle ⟨x, hx⟩

omit [CharP Ω p] in
theorem valuation_sub_head_le_of_valuationHasSum {a : ℕ → Ω} {s g : Ω} (hs : ValuationHasSum w a s) (h0 : a 0 = g) {c : ℝ≥0}
    (hb : ∀ i, 1 ≤ i → w (a i) ≤ c) : w (s - g) ≤ c := by
  have hg : ValuationHasSum w (fun i => if i = 0 then g else 0) g := by
    intro ε hε; refine ⟨1, fun M hM => ?_⟩
    rw [Finset.sum_ite_eq' (Finset.range M) 0 (fun _ => g), if_pos (Finset.mem_range.2 (by omega)), sub_self,
      map_zero]
    exact hε
  have h2 := ValuationSummation.valuationHasSum_sub w hs hg
  refine ValuationSummation.valuation_le_of_valuationHasSum w h2 fun i => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [h0]
  · simp only [if_neg (by omega : i ≠ 0), sub_zero]; exact hb i hi

end MaxIdealPowLimits

variable (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem powSubValLtOfAdjoinExchange : PowSubValLtOfAdjoinExchange.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σn σnn rc rcn h32 h3 hj ha βnn hβ0 hwβ hl hhl
  have hR : ∀ x : rcn.Sp.ambientSubring, w (x : Ω) ≤ 1 := fun x => valuation_le_one_of_mem_ambientSubring w rcn.Sp x.2
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have L := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ha' : (rcn.a - rcn.c ^ p ^ rcn.j) / rcn.b ^ p ^ rcn.j ∈ rcn.Sp.ambientSubring := L.1
  have hh : rcn.h = rcn.DDw 1 ((rcn.a - rcn.c ^ p ^ rcn.j) / rcn.b ^ p ^ rcn.j) := L.2.1
  have hh0 : rcn.h ≠ 0 := L.2.2.1
  have hsig : ∀ g : rcn.Sp.ambientSubring, ValuationHasSum w (fun i => rcn.DDw i (g : Ω) * rcn.δ₀ ^ i) (rcn.sig g) := L.2.2.2.1
  have hδh : w rcn.δ₀ < w rcn.h := L.2.2.2.2.2.1
  have h7 : w rcn.δ₀ * w rcn.h = w (((σn.U - rcn.c) / rcn.b) ^ p ^ rcn.j -
      (rcn.a - rcn.c ^ p ^ rcn.j) / rcn.b ^ p ^ rcn.j) := L.2.2.2.2.2.2.1
  have hU10 : rcn.wlog = false → σnn.U = rcn.wc - rcn.sig rcn.wc := L.2.2.2.2.2.2.2.2.2.1
  have hU11 : rcn.wlog = true → σnn.U = rcn.wc / rcn.sig rcn.wc - 1 := L.2.2.2.2.2.2.2.2.2.2.1
  have hb0 : rcn.b ≠ 0 := h3.2.2.2.2.2.2.2.2.2.1
  have hhat : ∀ g : rcn.Sp.ambientSubring, ∀ i, rcn.DDw i g ∈ adicCompletion w rcn.Sp.ambientSubring := fun g i => H3 i _ (mem_adicCompletion_of_mem w _ g.2)
  have hDle : ∀ g : rcn.Sp.ambientSubring, ∀ i, w (rcn.DDw i g) ≤ 1 := fun g i => valuation_le_one_of_mem_adicCompletion w _ hR (hhat g i)
  have hwh1 : w rcn.h ≤ 1 := by rw [hh]; exact hDle ⟨_, ha'⟩ 1
  have hδ1 : w rcn.δ₀ < 1 := hδh.trans_le hwh1
  have hpow : ∀ i, 1 ≤ i → w rcn.δ₀ ^ i ≤ w rcn.δ₀ := fun i hi => pow_le_of_le_one (by positivity) hδ1.le (by omega)
  have hsh : w (rcn.sig hl - hl) ≤ w rcn.δ₀ :=
    valuation_sub_head_le_of_valuationHasSum w (hsig hl) (by simp [H1 _ (mem_adicCompletion_of_mem w _ hl.2)]) fun i hi => by
      rw [map_mul, map_pow]; exact (mul_le_of_le_one_left (by positivity) (hDle hl i)).trans (hpow i hi)
  have hwsh : w (rcn.sig hl) = w rcn.h := by
    have hδhl : w rcn.δ₀ < w (hl : Ω) := by rw [hhl]; exact hδh
    have hlt : w (rcn.sig hl - hl) < w (hl : Ω) := hsh.trans_lt hδhl
    have e : rcn.sig hl = (hl : Ω) + (rcn.sig hl - hl) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w hlt, hhl]
  have hwU : w σnn.U ≤ w rcn.δ₀ := by
    cases hlog : rcn.wlog
    · rw [hU10 hlog, Valuation.map_sub_swap]
      refine valuation_sub_head_le_of_valuationHasSum w (hsig rcn.wc) (by simp [H1 _ (mem_adicCompletion_of_mem w _ rcn.wc.2)]) fun i hi => ?_
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · obtain rfl : i = 1 := by omega
        rw [H6, hlog]; simp
      · rw [H7 i h2, zero_mul, map_zero]; exact zero_le
    · have hwc0 : (rcn.wc : Ω) ≠ 0 := by
        intro h0
        have hs0 : rcn.sig rcn.wc = 0 := by
          have : rcn.wc = 0 := Subtype.ext h0
          rw [this, map_zero]
        have := σnn.hU
        rw [hU11 hlog, h0, hs0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
        exact lt_irrefl _ this
      have hb := valuation_sub_head_le_of_valuationHasSum w (hsig rcn.wc) (g := (rcn.wc : Ω)) (by simp [H1 _ (mem_adicCompletion_of_mem w _ rcn.wc.2)])
        (c := w (rcn.wc : Ω) * w rcn.δ₀) fun i hi => by
          rcases Nat.lt_or_ge i 2 with h2 | h2
          · obtain rfl : i = 1 := by omega
            rw [H6, hlog]; simp
          · rw [H7 i h2, zero_mul, map_zero]; exact zero_le
      have hwpos : 0 < w (rcn.wc : Ω) := (w.pos_iff).2 hwc0
      have hlt : w (rcn.sig rcn.wc - rcn.wc) < w (rcn.wc : Ω) :=
        hb.trans_lt (mul_lt_of_lt_one_right hwpos hδ1)
      have hws : w (rcn.sig rcn.wc) = w (rcn.wc : Ω) := by
        have e : rcn.sig rcn.wc = (rcn.wc : Ω) + (rcn.sig rcn.wc - rcn.wc) := by ring
        rw [e, Valuation.map_add_eq_of_lt_left w hlt]
      have hs0 : rcn.sig rcn.wc ≠ 0 := by
        intro h0; rw [h0, map_zero] at hws; exact hwc0 ((w.zero_iff).1 hws.symm)
      have e : (rcn.wc : Ω) / rcn.sig rcn.wc - 1 = ((rcn.wc : Ω) - rcn.sig rcn.wc) / rcn.sig rcn.wc := by
        field_simp
      rw [hU11 hlog, e, map_div₀, hws, Valuation.map_sub_swap]
      exact div_le_of_le_mul₀ (by positivity) (by positivity) (by rw [mul_comm]; exact hb)
  refine ⟨fun h0 => hh0 ((w.zero_iff).1 (by rw [← hwsh, h0, map_zero])), ?_⟩
  have h6 : w (σ.U ^ p ^ rc.j - rc.a) < infDist w σ.U σ.l ^ p ^ rc.j := h32.2.2.2.2.2.1
  have hUU : σn.U = σ.U := h32.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hj, ← ha] at h6
  rw [← hj]
  have hq : (σn.U - rcn.c) ^ p ^ rcn.j = σn.U ^ p ^ rcn.j - rcn.c ^ p ^ rcn.j := sub_pow_char_pow _ _ _
  have hid : rcn.b ^ p ^ rcn.j * (((σn.U - rcn.c) / rcn.b) ^ p ^ rcn.j -
      (rcn.a - rcn.c ^ p ^ rcn.j) / rcn.b ^ p ^ rcn.j) = σ.U ^ p ^ rcn.j - rcn.a := by
    rw [div_pow, hq, hUU]; field_simp; ring
  calc w (rcn.b ^ p ^ rcn.j * rcn.sig hl * βnn) = w rcn.b ^ p ^ rcn.j * w rcn.h * w σnn.U := by
        rw [map_mul, map_mul, map_pow, hwsh, hwβ]
    _ ≤ w rcn.b ^ p ^ rcn.j * w rcn.h * w rcn.δ₀ := by gcongr
    _ = w rcn.b ^ p ^ rcn.j * (w rcn.δ₀ * w rcn.h) := by ring
    _ = w (σ.U ^ p ^ rcn.j - rcn.a) := by rw [h7, ← hid, map_mul, map_pow]
    _ < _ := h6

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem existsAdjoinRootRecordMonomial_of_powSubDivMem (hPowSubDivMemOfAdjoinRamified : PowSubDivMemOfAdjoinRamified.{u} p) (h34 : PowSubDivMemOfAdjoinExchange.{u} p) : ExistsAdjoinRootRecordMonomial.{u} p :=
  existsAdjoinRootRecordMonomial_of_powSubDivMem_of_valLt p hPowSubDivMemOfAdjoinRamified h34 (powSubValLtOfAdjoinExchange p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_pow_sub_pow_le {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) (i : ℕ) : w (x ^ i - y ^ i) ≤ w (x - y) := by
  rw [← geom_sum₂_mul, map_mul]
  refine mul_le_of_le_one_left (by positivity) (Valuation.map_sum_le w fun k _ => ?_)
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one₀ (by positivity) hx) (pow_le_one₀ (by positivity) hy)

open Finset Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem exists_valuationHasSum_mem_adicCompletion (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) (hc : ThickLocalUniformization.IsCompleteValuation w) (μ : R)
    (hμ1 : w (μ : Ω) < 1) (g : ℕ → Ω) (v : Ω) (hv : v ∈ adicCompletion w R) (hg : ∀ i, g i ∈ adicCompletion w R) :
    ∃ s ∈ adicCompletion w R, ValuationHasSum w (fun i => g i * ((μ : Ω) * v) ^ i) s := by
  have hv1 := valuation_le_one_of_mem_adicCompletion w R hw hv
  have hg1 : ∀ i, w (g i) ≤ 1 := fun i => valuation_le_one_of_mem_adicCompletion w R hw (hg i)
  have hu : ∀ i, w (((μ : Ω) * v) ^ i) ≤ w (μ : Ω) ^ i := fun i => by
    rw [map_pow, map_mul]; exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) hv1) i
  obtain ⟨s, hs⟩ := ValuationSummation.exists_valuationHasSum_of_le_geometric w hc (r := w (μ : Ω)) hμ1
    (b := fun i => g i * ((μ : Ω) * v) ^ i) (fun k => by
      rw [map_mul]; exact (mul_le_of_le_one_left (by positivity) (hg1 k)).trans (hu k))
  refine ⟨s, ?_, hs⟩
  choose rg hrg1 hrg2 using hg
  obtain ⟨rv, hrv1, hrv2⟩ := hv
  have hμI : μ ∈ Ideal.span {x : R | w (x : Ω) < 1} := Ideal.subset_span hμ1
  refine ⟨fun N => ∑ i ∈ range N, rg i N * (μ * rv N) ^ i, fun N => ?_, fun ε hε => ?_⟩
  · have e : ∑ i ∈ range (N + 1), rg i (N + 1) * (μ * rv (N + 1)) ^ i - ∑ i ∈ range N, rg i N * (μ * rv N) ^ i =
        ∑ i ∈ range N, ((rg i (N + 1) - rg i N) * (μ * rv (N + 1)) ^ i +
          rg i N * ((μ * rv (N + 1)) ^ i - (μ * rv N) ^ i)) + rg N (N + 1) * (μ * rv (N + 1)) ^ N := by
      rw [sum_range_succ, add_sub_right_comm, ← sum_sub_distrib]
      congr 1; refine sum_congr rfl fun i _ => ?_; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun i _ => Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hrg1 i N))
      (Ideal.mul_mem_left _ _ ?_)) ?_
    · rw [← geom_sum₂_mul]; refine Ideal.mul_mem_left _ _ ?_
      rw [← mul_sub]; exact Ideal.mul_mem_left _ _ (hrv1 N)
    · refine Ideal.mul_mem_left _ _ ?_
      rw [mul_pow]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hμI N)
  · obtain ⟨I0, hI0⟩ := exists_pow_lt_of_lt_one hε hμ1
    choose Ng hNg using fun i => hrg2 i ε hε
    obtain ⟨Nv, hNv⟩ := hrv2 ε hε
    obtain ⟨Ns, hNs⟩ := hs ε hε
    refine ⟨max (max Nv Ns) ((range I0).sup Ng), fun N hN => ?_⟩
    have hNv' : Nv ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
    have hNs' : Ns ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
    have hNg' : ∀ i < I0, Ng i ≤ N := fun i hi =>
      le_trans (Finset.le_sup (f := Ng) (Finset.mem_range.2 hi)) (le_trans (le_max_right _ _) hN)
    have e : s - ((∑ i ∈ range N, rg i N * (μ * rv N) ^ i : R) : Ω) =
        (s - ∑ i ∈ range N, g i * ((μ : Ω) * v) ^ i) +
          ∑ i ∈ range N, ((g i - rg i N) * ((μ : Ω) * v) ^ i +
            (rg i N : Ω) * (((μ : Ω) * v) ^ i - ((μ : Ω) * rv N) ^ i)) := by
      push_cast
      have hs' : ∀ i ∈ range N, ((g i - (rg i N : Ω)) * ((μ : Ω) * v) ^ i +
          (rg i N : Ω) * (((μ : Ω) * v) ^ i - ((μ : Ω) * rv N) ^ i)) =
          g i * ((μ : Ω) * v) ^ i - (rg i N : Ω) * ((μ : Ω) * rv N) ^ i := fun i _ => by ring
      rw [sum_congr rfl hs', sum_sub_distrib]; ring
    rw [e]
    refine w.map_add_lt (hNs N hNs') (Valuation.map_sum_lt w hε.ne' fun i _ => w.map_add_lt ?_ ?_)
    · rw [map_mul]
      by_cases hi : i < I0
      · exact (mul_le_of_le_one_right (by positivity) ((hu i).trans (pow_le_one₀ (by positivity) hμ1.le))).trans_lt
          (hNg i N (hNg' i hi))
      · have h1 : w (g i - rg i N) ≤ 1 := by
          rw [sub_eq_add_neg]; exact (w.map_add _ _).trans (max_le (hg1 i) (by rw [Valuation.map_neg]; exact hw _))
        calc w (g i - rg i N) * w (((μ : Ω) * v) ^ i) ≤ 1 * w (μ : Ω) ^ i := mul_le_mul' h1 (hu i)
          _ ≤ w (μ : Ω) ^ I0 := by rw [one_mul]; exact pow_le_pow_of_le_one (by positivity) hμ1.le (by omega)
          _ < ε := hI0
    · rw [map_mul]
      refine (mul_le_of_le_one_left (by positivity) (hw _)).trans_lt ?_
      refine (valuation_pow_sub_pow_le w (by rw [map_mul]; exact mul_le_one' hμ1.le hv1)
        (by rw [map_mul]; exact mul_le_one' hμ1.le (hw _)) i).trans_lt ?_
      rw [← mul_sub, map_mul]
      exact (mul_le_of_le_one_left (by positivity) hμ1.le).trans_lt (hNv N hNv')

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)

def IsLimitInMaxIdealPow (N : ℕ) (x : Ω) : Prop :=
  ∃ e : ℕ → R, (∀ k, e k ∈ Ideal.span {x : R | w (x : Ω) < 1} ^ N) ∧
    (∀ k, e (k + 1) - e k ∈ Ideal.span {x : R | w (x : Ω) < 1} ^ k) ∧
    ∀ ε : ℝ≥0, 0 < ε → ∃ k₀, ∀ k, k₀ ≤ k → w (x - e k) < ε

theorem isLimitInMaxIdealPow_zero (N : ℕ) : IsLimitInMaxIdealPow w R N 0 :=
  ⟨fun _ => 0, fun _ => Ideal.zero_mem _, fun _ => by simp, fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩⟩

theorem isLimitInMaxIdealPow_add {N : ℕ} {x y : Ω} (hx : IsLimitInMaxIdealPow w R N x) (hy : IsLimitInMaxIdealPow w R N y) : IsLimitInMaxIdealPow w R N (x + y) := by
  obtain ⟨e, he1, he2, he3⟩ := hx
  obtain ⟨f, hf1, hf2, hf3⟩ := hy
  refine ⟨fun k => e k + f k, fun k => Ideal.add_mem _ (he1 k) (hf1 k), fun k => ?_, fun ε hε => ?_⟩
  · have : e (k + 1) + f (k + 1) - (e k + f k) = (e (k + 1) - e k) + (f (k + 1) - f k) := by ring
    rw [this]; exact Ideal.add_mem _ (he2 k) (hf2 k)
  · obtain ⟨k1, h1⟩ := he3 ε hε
    obtain ⟨k2, h2⟩ := hf3 ε hε
    refine ⟨max k1 k2, fun k hk => ?_⟩
    have : x + y - ((e k + f k : R) : Ω) = (x - e k) + (y - f k) := by push_cast; ring
    rw [this]; exact w.map_add_lt (h1 k (le_of_max_le_left hk)) (h2 k (le_of_max_le_right hk))

include hw in
theorem valuation_le_one_of_isLimitInMaxIdealPow {N : ℕ} {x : Ω} (hx : IsLimitInMaxIdealPow w R N x) : w x ≤ 1 := by
  obtain ⟨e, -, -, he3⟩ := hx
  obtain ⟨k, hk⟩ := he3 1 one_pos
  have : x = (x - e k) + e k := by ring
  rw [this]; exact (w.map_add _ _).trans (max_le (hk k le_rfl).le (hw _))

include hw in
theorem isLimitInMaxIdealPow_mul {N M : ℕ} {x y : Ω} (hx : IsLimitInMaxIdealPow w R N x) (hy : IsLimitInMaxIdealPow w R M y) :
    IsLimitInMaxIdealPow w R (N + M) (x * y) := by
  have hx1 := valuation_le_one_of_isLimitInMaxIdealPow w R hw hx
  obtain ⟨e, he1, he2, he3⟩ := hx
  obtain ⟨f, hf1, hf2, hf3⟩ := hy
  refine ⟨fun k => e k * f k, fun k => ?_, fun k => ?_, fun ε hε => ?_⟩
  · rw [pow_add]; exact Ideal.mul_mem_mul (he1 k) (hf1 k)
  · have : e (k + 1) * f (k + 1) - e k * f k = e (k + 1) * (f (k + 1) - f k) + (e (k + 1) - e k) * f k := by ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hf2 k)) (Ideal.mul_mem_right _ _ (he2 k))
  · obtain ⟨k1, h1⟩ := he3 ε hε
    obtain ⟨k2, h2⟩ := hf3 ε hε
    refine ⟨max k1 k2, fun k hk => ?_⟩
    have : x * y - ((e k * f k : R) : Ω) = x * (y - f k) + (x - e k) * f k := by push_cast; ring
    rw [this]
    refine w.map_add_lt ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left (by positivity) hx1).trans_lt (h2 k (le_of_max_le_right hk))
    · rw [map_mul]; exact (mul_le_of_le_one_right (by positivity) (hw _)).trans_lt (h1 k (le_of_max_le_left hk))

theorem isLimitInMaxIdealPow_of_mem_adicCompletion {x : Ω} (hx : x ∈ adicCompletion w R) : IsLimitInMaxIdealPow w R 0 x := by
  obtain ⟨r, hr1, hr2⟩ := hx
  exact ⟨r, fun k => by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, hr1, hr2⟩

theorem isLimitInMaxIdealPow_one_of_lt_one {x : Ω} (hx : x ∈ adicCompletion w R) (hx1 : w x < 1) : IsLimitInMaxIdealPow w R 1 x := by
  obtain ⟨r, hr1, hr2⟩ := hx
  obtain ⟨K, hK⟩ := hr2 (1 - w x) (tsub_pos_of_lt hx1)
  refine ⟨fun k => r (k + K), fun k => ?_, fun k => ?_, fun ε hε => ?_⟩
  · rw [pow_one]; refine Ideal.subset_span ?_
    show w ((r (k + K) : R) : Ω) < 1
    have h := hK (k + K) (by omega)
    have : ((r (k + K) : R) : Ω) = x - (x - r (k + K)) := by ring
    rw [this]
    refine (w.map_sub _ _).trans_lt (max_lt hx1 ?_)
    exact h.trans_le tsub_le_self
  · have := hr1 (k + K)
    rw [show k + K + 1 = k + 1 + K by ring] at this
    exact Ideal.pow_le_pow_right (by omega) this
  · obtain ⟨k0, hk0⟩ := hr2 ε hε
    exact ⟨k0, fun k hk => hk0 (k + K) (by omega)⟩

include hw in
theorem isLimitInMaxIdealPow_of_mem_ideal_pow (S : Subring Ω) (hS : (S : Set Ω) ⊆ adicCompletion w R) :
    ∀ N, ∀ x ∈ (Ideal.span {x : S | w (x : Ω) < 1}) ^ N, IsLimitInMaxIdealPow w R N (x : Ω) := by
  have hgen : ∀ b ∈ Ideal.span {x : S | w (x : Ω) < 1}, IsLimitInMaxIdealPow w R 1 (b : Ω) := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact isLimitInMaxIdealPow_one_of_lt_one w R (hS x.2) hx
    | zero => exact isLimitInMaxIdealPow_zero w R 1
    | add x y _ _ hx hy => exact isLimitInMaxIdealPow_add w R hx hy
    | smul t x _ hx =>
      have := isLimitInMaxIdealPow_mul w R hw (isLimitInMaxIdealPow_of_mem_adicCompletion w R (hS t.2)) hx
      rw [zero_add] at this
      exact this
  intro N
  induction N with
  | zero => intro x _; exact isLimitInMaxIdealPow_of_mem_adicCompletion w R (hS x.2)
  | succ N ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · exact isLimitInMaxIdealPow_mul w R hw (ih a ha) (hgen b hb)
    · have := isLimitInMaxIdealPow_add w R hx hy; simpa using this

open Finset in
include hw in
theorem adicCompletion_subset_of_subset {c : ℝ≥0} (hc1 : c < 1)
    (hcI : ∀ N, ∀ x ∈ (Ideal.span {x : R | w (x : Ω) < 1}) ^ N, w (x : Ω) ≤ c ^ N)
    (S : Subring Ω) (hS : (S : Set Ω) ⊆ adicCompletion w R) : adicCompletion w S ⊆ adicCompletion w R := by
  intro f hf
  obtain ⟨s, hs1, hs2⟩ := hf
  have hd : ∀ N, IsLimitInMaxIdealPow w R N ((s (N + 1) : Ω) - s N) := fun N => by
    have := isLimitInMaxIdealPow_of_mem_ideal_pow w R hw S hS N _ (hs1 N); simpa using this
  choose e he1 he2 he3 using hd
  obtain ⟨a, ha1, ha2⟩ := hS (s 0).2
  refine ⟨fun M => a M + ∑ N ∈ range M, e N M, fun M => ?_, fun ε hε => ?_⟩
  · have : a (M + 1) + ∑ N ∈ range (M + 1), e N (M + 1) - (a M + ∑ N ∈ range M, e N M) =
        (a (M + 1) - a M) + ∑ N ∈ range M, (e N (M + 1) - e N M) + e M (M + 1) := by
      rw [sum_range_succ, sum_sub_distrib]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.add_mem _ (ha1 M) (Ideal.sum_mem _ fun N _ => he2 N M)) (he1 M (M + 1))
  · obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hε hc1
    obtain ⟨Kf, hKf⟩ := hs2 ε hε
    obtain ⟨Ka, hKa⟩ := ha2 ε hε
    choose Ke hKe using fun N => he3 N ε hε
    refine ⟨max (max Kf Ka) ((range (max N1 Kf)).sup Ke), fun M hM => ?_⟩
    have hKf' : Kf ≤ M := by omega
    have hKa' : Ka ≤ M := by omega
    have hKe' : ∀ N < max N1 Kf, Ke N ≤ M := fun N hN =>
      le_trans (Finset.le_sup (f := Ke) (Finset.mem_range.2 hN)) (le_trans (le_max_right _ _) hM)
    have htel : (s M : Ω) = s 0 + ∑ N ∈ range M, ((s (N + 1) : Ω) - s N) := by
      have h0 := Finset.sum_range_sub (fun N => (s N : Ω)) M
      rw [h0]; ring
    have eq : f - ((a M + ∑ N ∈ range M, e N M : R) : Ω) = (f - s M) + ((s 0 : Ω) - a M) +
        ∑ N ∈ range M, (((s (N + 1) : Ω) - s N) - e N M) := by
      push_cast; rw [htel]; simp only [Finset.sum_sub_distrib]; ring
    rw [eq]
    refine w.map_add_lt (w.map_add_lt (hKf M hKf') (hKa M hKa')) (Valuation.map_sum_lt w hε.ne' fun N hN => ?_)
    by_cases hlt : N < max N1 Kf
    · exact hKe N M (hKe' N hlt)
    · have hIndexLt : N < M := Finset.mem_range.1 hN
      have hdN : w ((s (N + 1) : Ω) - s N) < ε := by
        have : (s (N + 1) : Ω) - s N = (f - s N) - (f - s (N + 1)) := by ring
        have hk : Kf ≤ N := le_trans (le_max_right _ _) (not_lt.1 hlt)
        rw [this]; exact (w.map_sub _ _).trans_lt (max_lt (hKf N hk) (hKf (N + 1) (by omega)))
      have heN : w ((e N M : R) : Ω) < ε :=
        ((hcI N _ (he1 N M)).trans (pow_le_pow_of_le_one (by positivity) hc1.le
          (le_trans (le_max_left _ _) (not_lt.1 hlt)))).trans_lt hN1
      exact (w.map_sub _ _).trans_lt (max_lt hdN heN)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace MaxIdealPowLimits

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuationHasSum_mul_left {b : ℕ → Ω} {s : Ω} (hs : ValuationHasSum w b s) (k : Ω) : ValuationHasSum w (fun i => k * b i) (k * s) := by
  intro ε hε
  by_cases hk : k = 0
  · exact ⟨0, fun M _ => by simp [hk]; exact hε⟩
  have hkpos : 0 < w k := (w.pos_iff).2 hk
  obtain ⟨N, hN⟩ := hs (ε / w k) (div_pos hε hkpos)
  refine ⟨N, fun M hM => ?_⟩
  have e : k * s - ∑ j ∈ Finset.range M, k * b j = k * (s - ∑ j ∈ Finset.range M, b j) := by
    rw [← Finset.mul_sum]; ring
  rw [e, map_mul]
  have := hN M hM
  calc w k * w (s - ∑ j ∈ Finset.range M, b j) < w k * (ε / w k) := by gcongr
    _ = ε := by field_simp

theorem valuationHasSum_of_valuationHasSum_succ {a : ℕ → Ω} {s : Ω} (hs : ValuationHasSum w (fun i => a (i + 1)) s) : ValuationHasSum w a (a 0 + s) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hs ε hε
  refine ⟨N + 1, fun M hM => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have e : a 0 + s - (∑ i ∈ Finset.range M, a (i + 1) + a 0) = s - ∑ i ∈ Finset.range M, a (i + 1) := by ring
  rw [e]; exact hN M (by omega)

theorem valuationHasSum_eq_add_of_two_le {a : ℕ → Ω} {s : Ω} (hs : ValuationHasSum w a s) (h : ∀ i, 2 ≤ i → a i = 0) : s = a 0 + a 1 := by
  have hM : ∀ M, ∑ i ∈ Finset.range (M + 2), a i = a 0 + a 1 := by
    intro M
    induction M with
    | zero => simp [Finset.sum_range_succ]
    | succ M ih => rw [show M + 1 + 2 = (M + 2) + 1 by ring, Finset.sum_range_succ, ih, h (M + 2) (by omega), add_zero]
  have h2 : ValuationHasSum w a (a 0 + a 1) := by
    intro ε hε
    refine ⟨2, fun M hM' => ?_⟩
    obtain ⟨K, rfl⟩ : ∃ K, M = K + 2 := ⟨M - 2, by omega⟩
    rw [hM, sub_self, map_zero]; exact hε
  exact ValuationSummation.valuationHasSum_unique w hs h2

end MaxIdealPowLimits

variable (p : ℕ) [Fact p.Prime]

def AdicCompletionIsComplete : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ),
      (∀ S : Subring Ω, (S : Set Ω) ⊆ adicCompletion w d.R.toSubring → adicCompletion w S ⊆ adicCompletion w d.R.toSubring) ∧
      ∀ (g : ℕ → Ω) (v : Ω), v ∈ adicCompletion w d.R.toSubring → (∀ i, g i ∈ adicCompletion w d.R.toSubring) →
        ∃ s ∈ adicCompletion w d.R.toSubring, ValuationHasSum w (fun i => g i * (d.boundaryProd * v) ^ i) s

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem powSubDivMemOfAdjoinExchange_of_adicCompletionIsComplete (hC : AdicCompletionIsComplete.{u} p) : PowSubDivMemOfAdjoinExchange.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σn σnn rc rcn h32 h3 hj ha κ N τ d βn βnn hM1n hM1nn hM3n hNextBetaMemMaximalIdealPower
    hNotPthPower hCP hβ hl hhl
  obtain ⟨hCa, hCb⟩ := hC Ω w hc κ N τ d
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hμR : d.boundaryProd ∈ d.R.toSubring := Subring.prod_mem _ fun i _ => (d.x i).2
  have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx0 i
  have hμ1 : w d.boundaryProd < 1 := regularLocalChartData_valuation_prod_lt_one d
  have hμ : d.boundaryProd ∈ adicCompletion w d.R.toSubring := mem_adicCompletion_of_mem w _ hμR
  have hR : ∀ x : rcn.Sp.ambientSubring, w (x : Ω) ≤ 1 := fun x => valuation_le_one_of_mem_ambientSubring w rcn.Sp x.2
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have L := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ha' : (rcn.a - rcn.c ^ p ^ rcn.j) / rcn.b ^ p ^ rcn.j ∈ rcn.Sp.ambientSubring := L.1
  have hh : rcn.h = rcn.DDw 1 ((rcn.a - rcn.c ^ p ^ rcn.j) / rcn.b ^ p ^ rcn.j) := L.2.1
  have hh0 : rcn.h ≠ 0 := L.2.2.1
  have hsig : ∀ g : rcn.Sp.ambientSubring, ValuationHasSum w (fun i => rcn.DDw i (g : Ω) * rcn.δ₀ ^ i) (rcn.sig g) := L.2.2.2.1
  have h5 : ValuationHasSum w (fun i => rcn.DDw i ((rcn.a - rcn.c ^ p ^ rcn.j) / rcn.b ^ p ^ rcn.j) * rcn.δ₀ ^ i)
      (((σn.U - rcn.c) / rcn.b) ^ p ^ rcn.j) := L.2.2.2.2.1
  have hδh : w rcn.δ₀ < w rcn.h := L.2.2.2.2.2.1
  have hU10 : rcn.wlog = false → σnn.U = rcn.wc - rcn.sig rcn.wc := L.2.2.2.2.2.2.2.2.2.1
  have hU11 : rcn.wlog = true → σnn.U = rcn.wc / rcn.sig rcn.wc - 1 := L.2.2.2.2.2.2.2.2.2.2.1
  have hb0 : rcn.b ≠ 0 := h3.2.2.2.2.2.2.2.2.2.1
  have hk : rcn.kind = 2 := h3.1
  have hSp : ((rcn.Sp.ambientSubring : Subring Ω) : Set Ω) ⊆ adicCompletion w d.R.toSubring := fun x hx => hM1nn.1 (h3.2.2.1 hx)
  have hhatSp : ∀ g : rcn.Sp.ambientSubring, ∀ i, rcn.DDw i g ∈ adicCompletion w rcn.Sp.ambientSubring := fun g i => H3 i _ (mem_adicCompletion_of_mem w _ g.2)
  have hDD : ∀ g : rcn.Sp.ambientSubring, ∀ i, rcn.DDw i g ∈ adicCompletion w d.R.toSubring := fun g i => hCa _ hSp (hhatSp g i)
  have hDle : ∀ g : rcn.Sp.ambientSubring, ∀ i, w (rcn.DDw i g) ≤ 1 := fun g i => valuation_le_one_of_mem_adicCompletion w _ hR (hhatSp g i)
  have hwh1 : w rcn.h ≤ 1 := by rw [hh]; exact hDle ⟨_, ha'⟩ 1
  have hδ1 : w rcn.δ₀ < 1 := hδh.trans_le hwh1
  have hpow : ∀ i, 1 ≤ i → w rcn.δ₀ ^ i ≤ w rcn.δ₀ := fun i hi => pow_le_of_le_one (by positivity) hδ1.le (by omega)
  have hsh : w (rcn.sig hl - hl) ≤ w rcn.δ₀ :=
    valuation_sub_head_le_of_valuationHasSum w (hsig hl) (by simp [H1 _ (mem_adicCompletion_of_mem w _ hl.2)]) fun i hi => by
      rw [map_mul, map_pow]; exact (mul_le_of_le_one_left (by positivity) (hDle hl i)).trans (hpow i hi)
  have hwsh : w (rcn.sig hl) = w rcn.h := by
    have hδhl : w rcn.δ₀ < w (hl : Ω) := by rw [hhl]; exact hδh
    have hlt : w (rcn.sig hl - hl) < w (hl : Ω) := hsh.trans_lt hδhl
    have e : rcn.sig hl = (hl : Ω) + (rcn.sig hl - hl) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w hlt, hhl]
  have hsh0 : rcn.sig hl ≠ 0 := fun h0 => hh0 ((w.zero_iff).1 (by rw [← hwsh, h0, map_zero]))
  have hβ0 : βnn ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hNextBetaMemMaximalIdealPower.1
  have hwβ : w βnn = w σnn.U := hNextBetaMemMaximalIdealPower.2.1
  have hUβ : σnn.U / βnn ∈ adicCompletion w d.R.toSubring := hNextBetaMemMaximalIdealPower.2.2
  have hβμ : βnn / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
    have hU1 : w βnn < 1 := by rw [hwβ]; exact σnn.hU
    have := (hβ (βnn, 1) rfl one_ne_zero).2 (by simpa using hU1)
    simpa using this
  have hUμ : σnn.U = d.boundaryProd * ((βnn / d.boundaryProd) * (σnn.U / βnn)) := by field_simp
  have hκ : ∃ k ∈ adicCompletion w d.R.toSubring, rcn.δ₀ = σnn.U * k ∧ w σnn.U = w rcn.δ₀ := by
    cases hlog : rcn.wlog
    · refine ⟨-1, neg_mem_adicCompletion w _ (mem_adicCompletion_of_mem w _ (Subring.one_mem _)), ?_⟩
      have e := valuationHasSum_eq_add_of_two_le w (hsig rcn.wc) fun i hi => by rw [H7 i hi, zero_mul]
      rw [H1 _ (mem_adicCompletion_of_mem w _ rcn.wc.2), H6, hlog] at e
      have eU : σnn.U = -rcn.δ₀ := by rw [hU10 hlog, e]; simp
      exact ⟨by rw [eU]; ring, by rw [eU, Valuation.map_neg]⟩
    · have e := valuationHasSum_eq_add_of_two_le w (hsig rcn.wc) fun i hi => by rw [H7 i hi, zero_mul]
      rw [H1 _ (mem_adicCompletion_of_mem w _ rcn.wc.2), H6, hlog] at e
      simp only [if_true, pow_zero, mul_one, pow_one] at e
      have hwc0 : (rcn.wc : Ω) ≠ 0 := by
        intro h0
        have := σnn.hU
        rw [hU11 hlog, e, h0, zero_mul, add_zero, div_zero, zero_sub, Valuation.map_neg, map_one] at this
        exact lt_irrefl _ this
      have h1δ : 1 + rcn.δ₀ ≠ 0 := by
        intro h0
        have : w (1 + rcn.δ₀) = 1 := by
          rw [add_comm]; rw [Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ1), map_one]
        rw [h0, map_zero] at this; exact zero_ne_one this
      have eU : σnn.U = -rcn.δ₀ / (1 + rcn.δ₀) := by
        rw [hU11 hlog, e]; field_simp; ring
      have hinv := inv_one_add_mul_mem_adicCompletion w _ hw (regularLocalChartData_inv_mem_of_valuation_eq_one d) (mul_mem_adicCompletion w _ hw hβμ hUβ) ⟨d.boundaryProd, hμR⟩ hμ1
      have e1 : (1 : Ω) + d.boundaryProd * ((βnn / d.boundaryProd) * (σnn.U / βnn)) = 1 + σnn.U := by rw [← hUμ]
      rw [e1] at hinv
      refine ⟨-(1 + σnn.U)⁻¹, neg_mem_adicCompletion w _ hinv.1, ?_⟩
      have e2 : 1 + σnn.U = (1 + rcn.δ₀)⁻¹ := by rw [eU]; field_simp; ring
      have h1w : w (1 + rcn.δ₀) = 1 := by
        rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ1), map_one]
      refine ⟨?_, ?_⟩
      · rw [e2, inv_inv, eU]; field_simp
      · rw [eU, map_div₀, h1w, div_one, Valuation.map_neg]
  obtain ⟨k, hkh, hδk, hwUδ⟩ := hκ
  set vv := (βnn / d.boundaryProd) * (σnn.U / βnn) * k with hvv
  have hvvh : vv ∈ adicCompletion w d.R.toSubring := mul_mem_adicCompletion w _ hw (mul_mem_adicCompletion w _ hw hβμ hUβ) hkh
  have hδμ : rcn.δ₀ = d.boundaryProd * vv := by rw [hδk, hUμ, hvv]; ring
  have hδβ : rcn.δ₀ / βnn ∈ adicCompletion w d.R.toSubring := by
    have : rcn.δ₀ / βnn = σnn.U / βnn * k := by rw [hδk]; field_simp
    rw [this]; exact mul_mem_adicCompletion w _ hw hUβ hkh
  have hβs : βnn / rcn.sig hl ∈ adicCompletion w d.R.toSubring := by
    have hmem : (βnn, rcn.sig hl) ∈ stepPairsFull p w σn rcn βn βnn 0 :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, Or.inr (Or.inl ⟨hl, hhl, rfl⟩)⟩)))))))
    refine (hNotPthPower _ hmem hsh0).1 ?_
    rw [hwβ, hwUδ, hwsh]; exact hδh.le
  obtain ⟨Y1, hY1, hsY1⟩ := hCb (fun i => rcn.DDw (i + 2) ((rcn.a - rcn.c ^ p ^ rcn.j) / rcn.b ^ p ^ rcn.j)) vv hvvh
    (fun i => hDD ⟨_, ha'⟩ (i + 2))
  obtain ⟨Y2, hY2, hsY2⟩ := hCb (fun i => rcn.DDw (i + 1) (hl : Ω)) vv hvvh (fun i => hDD hl (i + 1))
  rw [← hδμ] at hsY1 hsY2
  set a'v := (rcn.a - rcn.c ^ p ^ rcn.j) / rcn.b ^ p ^ rcn.j with ha'v
  have eT : ((σn.U - rcn.c) / rcn.b) ^ p ^ rcn.j = a'v + (rcn.h * rcn.δ₀ + rcn.δ₀ ^ 2 * Y1) := by
    have s2 : ValuationHasSum w (fun i => rcn.DDw (i + 1 + 1) a'v * rcn.δ₀ ^ (i + 1 + 1)) (rcn.δ₀ ^ 2 * Y1) := by
      have hf : (fun i => rcn.DDw (i + 1 + 1) a'v * rcn.δ₀ ^ (i + 1 + 1)) =
          fun i => rcn.δ₀ ^ 2 * (rcn.DDw (i + 2) a'v * rcn.δ₀ ^ i) := by
        funext i; rw [show i + 1 + 1 = i + 2 from rfl, pow_add]; ring
      rw [hf]; exact valuationHasSum_mul_left w hsY1 _
    have s0 := valuationHasSum_of_valuationHasSum_succ w (a := fun i => rcn.DDw i a'v * rcn.δ₀ ^ i) (valuationHasSum_of_valuationHasSum_succ w s2)
    have e := ValuationSummation.valuationHasSum_unique w h5 s0
    rw [e, pow_zero, mul_one, pow_one, H1 _ (mem_adicCompletion_of_mem w _ ha'), ← hh]
  have eS : rcn.sig hl = rcn.h + rcn.δ₀ * Y2 := by
    have s1 : ValuationHasSum w (fun i => rcn.DDw (i + 1) (hl : Ω) * rcn.δ₀ ^ (i + 1)) (rcn.δ₀ * Y2) := by
      have hf : (fun i => rcn.DDw (i + 1) (hl : Ω) * rcn.δ₀ ^ (i + 1)) =
          fun i => rcn.δ₀ * (rcn.DDw (i + 1) (hl : Ω) * rcn.δ₀ ^ i) := by
        funext i; rw [pow_succ]; ring
      rw [hf]; exact valuationHasSum_mul_left w hsY2 _
    have s0 := valuationHasSum_of_valuationHasSum_succ w (a := fun i => rcn.DDw i (hl : Ω) * rcn.δ₀ ^ i) s1
    have e := ValuationSummation.valuationHasSum_unique w (hsig hl) s0
    rw [e, pow_zero, mul_one, H1 _ (mem_adicCompletion_of_mem w _ hl.2), hhl]
  have hUU : σn.U = σ.U := h32.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq : (σn.U - rcn.c) ^ p ^ rcn.j = σn.U ^ p ^ rcn.j - rcn.c ^ p ^ rcn.j := sub_pow_char_pow _ _ _
  have hid : rcn.b ^ p ^ rcn.j * (((σn.U - rcn.c) / rcn.b) ^ p ^ rcn.j - a'v) = σ.U ^ p ^ rcn.j - rcn.a := by
    rw [div_pow, hq, hUU, ha'v]; field_simp; ring
  have hne : rcn.h + rcn.δ₀ * Y2 ≠ 0 := by rw [← eS]; exact hsh0
  have key : (σ.U ^ p ^ rc.j - rc.a) / (rcn.b ^ p ^ rc.j * rcn.sig hl * βnn) =
      rcn.δ₀ / βnn * (1 + rcn.δ₀ / βnn * (βnn / rcn.sig hl) * (Y1 - Y2)) := by
    rw [← hj, ← ha, ← hid, eT, eS]; field_simp; ring
  rw [key]
  exact mul_mem_adicCompletion w _ hw hδβ (add_mem_adicCompletion w _ (mem_adicCompletion_of_mem w _ (Subring.one_mem _))
    (mul_mem_adicCompletion w _ hw (mul_mem_adicCompletion w _ hw hδβ hβs) (by rw [sub_eq_add_neg]; exact add_mem_adicCompletion w _ hY1 (neg_mem_adicCompletion w _ hY2))))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def RamifiedBracketMemCompletion : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σn σnn : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ)
    (rcn : StepRecord p w σn.toUniformizationState), IsRamifiedStepFull p w σn σnn rcn →
      1 - (rcn.a - rcn.c ^ p ^ rcn.j) / (σn.U - rcn.c) ^ p ^ rcn.j ∈ adicCompletion w σnn.centerSubring

def MaximalIdealCompletionLeBoundaryProd : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ)
    (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (β : Ω),
      RefinesStateBoundary d σ.toUniformizationState → IsMonomialFactorOfU d σ.toUniformizationState β → QuotientsOfPairsIntegral d (chartPairs p w σ) → QuotientsOfPairsIntegral d {(β, (1 : Ω))} →
      ∀ g ∈ adicCompletion w σ.centerSubring, w g < 1 → g / d.boundaryProd ∈ adicCompletion w d.R.toSubring

theorem powSubDivMemOfAdjoinRamified_of_bracket_of_maximalIdeal (hBr : RamifiedBracketMemCompletion.{u} p) (hM4 : MaximalIdealCompletionLeBoundaryProd.{u} p) : PowSubDivMemOfAdjoinRamified.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σn σnn rc rcn h32 h3 hj ha κ N τ d βn βnn hM1n hM1nn hM3n hNextBetaMemMaximalIdealPower
    hNotPthPower hCP hβ
  have hbr := hBr Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σn σnn rcn h3
  have h5 : w (σn.U ^ p ^ rcn.j - rcn.a) < infDist w σn.U σn.l ^ p ^ rcn.j := h3.2.2.2.2.1
  have hdc : w (σn.U - rcn.c) = infDist w σn.U σn.l := h3.2.2.2.2.2.2.2.2.2.2.1
  have hne : ∀ g ∈ σn.l, w (σn.U - rcn.c) ≠ w g := h3.2.2.2.2.2.2.2.2.2.2.2.1
  have hU0 : σn.U - rcn.c ≠ 0 := by
    intro h0; exact hne 0 σn.l.zero_mem (by rw [h0])
  have hUU : σn.U = σ.U := h32.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq : (σn.U - rcn.c) ^ p ^ rcn.j = σn.U ^ p ^ rcn.j - rcn.c ^ p ^ rcn.j := sub_pow_char_pow _ _ _
  have hq0 : (σn.U - rcn.c) ^ p ^ rcn.j ≠ 0 := pow_ne_zero _ hU0
  have e1 : 1 - (rcn.a - rcn.c ^ p ^ rcn.j) / (σn.U - rcn.c) ^ p ^ rcn.j =
      (σn.U ^ p ^ rcn.j - rcn.a) / (σn.U - rcn.c) ^ p ^ rcn.j := by
    field_simp; rw [hq]; ring
  have hlt : w (1 - (rcn.a - rcn.c ^ p ^ rcn.j) / (σn.U - rcn.c) ^ p ^ rcn.j) < 1 := by
    rw [e1, map_div₀, map_pow, hdc]
    have hpos : 0 < infDist w σn.U σn.l ^ p ^ rcn.j := by
      rw [← hdc, ← map_pow]; exact (w.pos_iff).2 hq0
    exact (div_lt_one hpos).2 h5
  have hm := hM4 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σnn κ N τ d βnn hM1nn hNextBetaMemMaximalIdealPower hCP hβ _ hbr hlt
  have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => AdicCompletionMembership.regularLocalChartData_boundaryCoord_ne_zero d i
  have e2 : (σ.U ^ p ^ rc.j - rc.a) / ((σn.U - rcn.c) ^ p ^ rc.j * d.boundaryProd) =
      (1 - (rcn.a - rcn.c ^ p ^ rcn.j) / (σn.U - rcn.c) ^ p ^ rcn.j) / d.boundaryProd := by
    rw [e1, ← hj, ← ha, hUU]; field_simp
  rw [e2]; exact hm

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem adicCompletionIsComplete : AdicCompletionIsComplete.{u} p := by
  intro Ω _ _ _ w hc κ N τ d
  have hw := regularLocalChartData_valuation_le_one d
  haveI : IsNoetherianRing d.R.toSubring := by
    haveI := d.reg
    have h : IsNoetherianRing d.R := inferInstance
    exact h
  have hM : ∀ x ∈ Ideal.span {x : d.R.toSubring | w (x : Ω) < 1}, w (x : Ω) < 1 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => simp
    | add x y _ _ hx hy => push_cast; exact (w.map_add _ _).trans_lt (max_lt hx hy)
    | smul t x _ hx =>
      show w ((t : Ω) * x) < 1
      rw [map_mul]; exact (mul_le_of_le_one_left (by positivity) (hw t)).trans_lt hx
  obtain ⟨c, hc1, hMc⟩ := PMonomialExpansion.exists_lt_one_le_closedBallIdeal w d.R.toSubring hw _ hM
  have hcI : ∀ N, ∀ x ∈ (Ideal.span {x : d.R.toSubring | w (x : Ω) < 1}) ^ N, w (x : Ω) ≤ c ^ N :=
    fun N x hx => PMonomialExpansion.pow_le_closedBallIdeal_pow w _ hw hMc N hx
  have hμR : d.boundaryProd ∈ d.R.toSubring := Subring.prod_mem _ fun i _ => (d.x i).2
  exact ⟨fun S hS => adicCompletion_subset_of_subset w _ hw hc1 hcI S hS,
    fun g v hv hg => exists_valuationHasSum_mem_adicCompletion w _ hw hc ⟨d.boundaryProd, hμR⟩ (regularLocalChartData_valuation_prod_lt_one d) g v hv hg⟩

theorem powSubDivMemOfAdjoinExchange_unconditional : PowSubDivMemOfAdjoinExchange.{u} p := powSubDivMemOfAdjoinExchange_of_adicCompletionIsComplete p (adicCompletionIsComplete p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)

open Finset in
include hw in
theorem mem_adicCompletion_of_isLimitInMaxIdealPow {c : ℝ≥0} (hc1 : c < 1)
    (hcI : ∀ N, ∀ x ∈ (Ideal.span {x : R | w (x : Ω) < 1}) ^ N, w (x : Ω) ≤ c ^ N)
    {f : Ω} {s : ℕ → Ω} (hs0 : s 0 ∈ adicCompletion w R) (hd : ∀ N, IsLimitInMaxIdealPow w R N (s (N + 1) - s N))
    (hs2 : ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f - s N) < ε) : f ∈ adicCompletion w R := by
  choose e he1 he2 he3 using hd
  obtain ⟨a, ha1, ha2⟩ := hs0
  refine ⟨fun M => a M + ∑ N ∈ range M, e N M, fun M => ?_, fun ε hε => ?_⟩
  · have : a (M + 1) + ∑ N ∈ range (M + 1), e N (M + 1) - (a M + ∑ N ∈ range M, e N M) =
        (a (M + 1) - a M) + ∑ N ∈ range M, (e N (M + 1) - e N M) + e M (M + 1) := by
      rw [sum_range_succ, sum_sub_distrib]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.add_mem _ (ha1 M) (Ideal.sum_mem _ fun N _ => he2 N M)) (he1 M (M + 1))
  · obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hε hc1
    obtain ⟨Kf, hKf⟩ := hs2 ε hε
    obtain ⟨Ka, hKa⟩ := ha2 ε hε
    choose Ke hKe using fun N => he3 N ε hε
    refine ⟨max (max Kf Ka) ((range (max N1 Kf)).sup Ke), fun M hM => ?_⟩
    have hKf' : Kf ≤ M := by omega
    have hKa' : Ka ≤ M := by omega
    have hKe' : ∀ N < max N1 Kf, Ke N ≤ M := fun N hN =>
      le_trans (Finset.le_sup (f := Ke) (Finset.mem_range.2 hN)) (le_trans (le_max_right _ _) hM)
    have htel : s M = s 0 + ∑ N ∈ range M, (s (N + 1) - s N) := by
      have h0 := Finset.sum_range_sub s M
      rw [h0]; ring
    have eq : f - ((a M + ∑ N ∈ range M, e N M : R) : Ω) = (f - s M) + (s 0 - a M) +
        ∑ N ∈ range M, ((s (N + 1) - s N) - e N M) := by
      push_cast; rw [htel]; simp only [Finset.sum_sub_distrib]; ring
    rw [eq]
    refine w.map_add_lt (w.map_add_lt (hKf M hKf') (hKa M hKa')) (Valuation.map_sum_lt w hε.ne' fun N hN => ?_)
    by_cases hlt : N < max N1 Kf
    · exact hKe N M (hKe' N hlt)
    · have hIndexLt : N < M := Finset.mem_range.1 hN
      have hdN : w (s (N + 1) - s N) < ε := by
        have : s (N + 1) - s N = (f - s N) - (f - s (N + 1)) := by ring
        have hk : Kf ≤ N := le_trans (le_max_right _ _) (not_lt.1 hlt)
        rw [this]; exact (w.map_sub _ _).trans_lt (max_lt (hKf N hk) (hKf (N + 1) (by omega)))
      have heN : w ((e N M : R) : Ω) < ε :=
        ((hcI N _ (he1 N M)).trans (pow_le_pow_of_le_one (by positivity) hc1.le
          (le_trans (le_max_left _ _) (not_lt.1 hlt)))).trans_lt hN1
      exact (w.map_sub _ _).trans_lt (max_lt hdN heN)

include hw in
theorem div_mem_adicCompletion_of_lt_one {c : ℝ≥0} (hc1 : c < 1)
    (hcI : ∀ N, ∀ x ∈ (Ideal.span {x : R | w (x : Ω) < 1}) ^ N, w (x : Ω) ≤ c ^ N)
    (S : Subring Ω) (hS : (S : Set Ω) ⊆ adicCompletion w R) (μ : Ω) (hμ0 : μ ≠ 0)
    (hK1 : ∀ x ∈ S, w x < 1 → x / μ ∈ adicCompletion w R) :
    ∀ g ∈ adicCompletion w S, w g < 1 → g / μ ∈ adicCompletion w R := by
  have hspan : ∀ b ∈ Ideal.span {x : S | w (x : Ω) < 1}, (b : Ω) / μ ∈ adicCompletion w R := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact hK1 _ x.2 hx
    | zero => simpa using AdicCompletionMembership.mem_adicCompletion_of_mem w R R.zero_mem
    | add x y _ _ hx hy => push_cast; rw [add_div]; exact AdicCompletionMembership.add_mem_adicCompletion w R hx hy
    | smul t x _ hx =>
      show ((t : Ω) * x) / μ ∈ adicCompletion w R
      rw [mul_div_assoc]; exact AdicCompletionMembership.mul_mem_adicCompletion w R hw (hS t.2) hx
  have hK2 : ∀ N, ∀ x ∈ (Ideal.span {x : S | w (x : Ω) < 1}) ^ (N + 1), IsLimitInMaxIdealPow w R N ((x : Ω) / μ) := by
    intro N x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · have := isLimitInMaxIdealPow_mul w R hw (isLimitInMaxIdealPow_of_mem_ideal_pow w R hw S hS N a ha) (isLimitInMaxIdealPow_of_mem_adicCompletion w R (hspan b hb))
      rw [add_zero] at this
      push_cast; rw [mul_div_assoc]; exact this
    · have := isLimitInMaxIdealPow_add w R hx hy; push_cast; rw [add_div]; exact this
  intro g hg hg1
  have hgS : ∀ x : S, w (x : Ω) ≤ 1 := fun x => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w R hw (hS x.2)
  obtain ⟨e, he1, he2, he3⟩ := isLimitInMaxIdealPow_one_of_lt_one w S hg hg1
  have hμpos : 0 < w μ := (w.pos_iff).2 hμ0
  refine mem_adicCompletion_of_isLimitInMaxIdealPow w R hw hc1 hcI (s := fun N => (e (N + 1) : Ω) / μ) ?_ (fun N => ?_) (fun ε hε => ?_)
  · exact hspan _ (by simpa using he1 1)
  · have := hK2 N _ (he2 (N + 1))
    rw [← sub_div]; push_cast at this; exact this
  · obtain ⟨k0, hk0⟩ := he3 (ε * w μ) (mul_pos hε hμpos)
    refine ⟨k0, fun N hN => ?_⟩
    rw [← sub_div, map_div₀]
    exact (div_lt_iff₀ hμpos).2 (hk0 (N + 1) (by omega))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def MaximalIdealGeneratedByCoords : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ,
    (∀ i, w (σ.ch.boundary p w i) < 1) ∧ (∀ i, w ((σ.ch.y i : σ.ch.S) : Ω) < 1) ∧
    ∀ x ∈ σ.centerSubring, w x < 1 → ∃ (a : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → Ω) (b : Fin σ.ch.c → Ω) (u : Ω),
      (∀ i, a i ∈ σ.centerSubring) ∧ (∀ i, b i ∈ σ.centerSubring) ∧ u ∈ σ.centerSubring ∧
      x = ∑ i, a i * σ.ch.boundary p w i + ∑ i, b i * ((σ.ch.y i : σ.ch.S) : Ω) + u * σ.U

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem maximalIdealCompletionLeBoundaryProd_of_generatedByCoords (hG : MaximalIdealGeneratedByCoords.{u} p) : MaximalIdealCompletionLeBoundaryProd.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ κ N τ d β hM1 hM3 hCP hβ
  obtain ⟨hbd, hy, hgen⟩ := hG Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ
  have hw := regularLocalChartData_valuation_le_one d
  haveI : IsNoetherianRing d.R.toSubring := by
    haveI := d.reg
    have h : IsNoetherianRing d.R := inferInstance
    exact h
  have hM : ∀ x ∈ Ideal.span {x : d.R.toSubring | w (x : Ω) < 1}, w (x : Ω) < 1 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => simp
    | add x y _ _ hx hy => push_cast; exact (w.map_add _ _).trans_lt (max_lt hx hy)
    | smul t x _ hx =>
      show w ((t : Ω) * x) < 1
      rw [map_mul]; exact (mul_le_of_le_one_left (by positivity) (hw t)).trans_lt hx
  obtain ⟨c, hc1, hMc⟩ := PMonomialExpansion.exists_lt_one_le_closedBallIdeal w d.R.toSubring hw _ hM
  have hcI : ∀ N, ∀ x ∈ (Ideal.span {x : d.R.toSubring | w (x : Ω) < 1}) ^ N, w (x : Ω) ≤ c ^ N :=
    fun N x hx => PMonomialExpansion.pow_le_closedBallIdeal_pow w _ hw hMc N hx
  have hμ0 : d.boundaryProd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => regularLocalChartData_boundaryCoord_ne_zero d i
  have hS : ((σ.centerSubring : Subring Ω) : Set Ω) ⊆ adicCompletion w d.R.toSubring := fun x hx => hM1.1 (mem_adicCompletion_of_mem w _ hx)
  let hsub := completionSubring w d.R.toSubring hw
  have hbdμ : ∀ i, σ.ch.boundary p w i / d.boundaryProd ∈ adicCompletion w d.R.toSubring := fun i => by
    have := (hCP (σ.ch.boundary p w i, 1) (Or.inl ⟨i, rfl⟩) one_ne_zero).2 (by simpa using hbd i)
    simpa using this
  have hyμ : ∀ i, ((σ.ch.y i : σ.ch.S) : Ω) / d.boundaryProd ∈ adicCompletion w d.R.toSubring := fun i => by
    have := (hCP (((σ.ch.y i : σ.ch.S) : Ω), 1) (Or.inr ⟨i, rfl⟩) one_ne_zero).2 (by simpa using hy i)
    simpa using this
  have hβ0 : β ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ (regularLocalChartData_boundaryCoord_ne_zero d) hM3.1
  have hUμ : σ.U / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
    have hβμ : β / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
      have := (hβ (β, 1) rfl one_ne_zero).2 (by rw [hM3.2.1, map_one]; exact σ.hU)
      simpa using this
    have e : σ.U / d.boundaryProd = σ.U / β * (β / d.boundaryProd) := by field_simp
    rw [e]; exact mul_mem_adicCompletion w _ hw hM3.2.2 hβμ
  have hK1 : ∀ x ∈ σ.centerSubring, w x < 1 → x / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
    intro x hx hx1
    obtain ⟨a, b, u, ha, hb, hu, rfl⟩ := hgen x hx hx1
    have e : (∑ i, a i * σ.ch.boundary p w i + ∑ i, b i * ((σ.ch.y i : σ.ch.S) : Ω) + u * σ.U) / d.boundaryProd =
        ∑ i, a i * (σ.ch.boundary p w i / d.boundaryProd) + ∑ i, b i * (((σ.ch.y i : σ.ch.S) : Ω) / d.boundaryProd) + u * (σ.U / d.boundaryProd) := by
      simp only [add_div, Finset.sum_div, mul_div_assoc]
    rw [e]
    have h1 : ∑ i, a i * (σ.ch.boundary p w i / d.boundaryProd) ∈ hsub :=
      hsub.sum_mem fun i _ => hsub.mul_mem (show a i ∈ hsub from hS (ha i)) (show _ ∈ hsub from hbdμ i)
    have h2 : ∑ i, b i * (((σ.ch.y i : σ.ch.S) : Ω) / d.boundaryProd) ∈ hsub :=
      hsub.sum_mem fun i _ => hsub.mul_mem (show b i ∈ hsub from hS (hb i)) (show _ ∈ hsub from hyμ i)
    have h3 : u * (σ.U / d.boundaryProd) ∈ hsub := mul_mem_adicCompletion w _ hw (hS hu) hUμ
    exact hsub.add_mem (hsub.add_mem h1 h2) h3
  exact div_mem_adicCompletion_of_lt_one w _ hw hc1 hcI σ.centerSubring hS d.boundaryProd hμ0 hK1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω}

theorem exists_eq_add_mul_of_mem_adjoinSubalgebra (C : CoordinateChart p w κ l) (U : Ω) :
    ∀ g ∈ CenterLocalization.adjoinSubalgebra p w C U, ∃ s0 ∈ C.S.map l.val, ∃ g' ∈ CenterLocalization.adjoinSubalgebra p w C U, g = s0 + U * g' := by
  have hSA : C.S.map l.val ≤ CenterLocalization.adjoinSubalgebra p w C U := le_sup_left
  have hUA : U ∈ CenterLocalization.adjoinSubalgebra p w C U :=
    (le_sup_right : Algebra.adjoin κ {U} ≤ CenterLocalization.adjoinSubalgebra p w C U) (Algebra.subset_adjoin rfl)
  let T : Subalgebra κ Ω :=
    { carrier := {g | ∃ s0 ∈ C.S.map l.val, ∃ g' ∈ CenterLocalization.adjoinSubalgebra p w C U, g = s0 + U * g'}
      mul_mem' := by
        rintro _ _ ⟨s0, hs0, g', hg', rfl⟩ ⟨s1, hs1, g'', hg'', rfl⟩
        refine ⟨s0 * s1, mul_mem hs0 hs1, g' * s1 + s0 * g'' + U * g' * g'', ?_, by ring⟩
        exact add_mem (add_mem (mul_mem hg' (hSA hs1)) (mul_mem (hSA hs0) hg''))
          (mul_mem (mul_mem hUA hg') hg'')
      add_mem' := by
        rintro _ _ ⟨s0, hs0, g', hg', rfl⟩ ⟨s1, hs1, g'', hg'', rfl⟩
        exact ⟨s0 + s1, add_mem hs0 hs1, g' + g'', add_mem hg' hg'', by ring⟩
      algebraMap_mem' := fun c => ⟨algebraMap κ Ω c, Subalgebra.algebraMap_mem _ c, 0, zero_mem _, by ring⟩ }
  have hle : CenterLocalization.adjoinSubalgebra p w C U ≤ T := by
    refine sup_le (fun s hs => ⟨s, hs, 0, zero_mem _, by ring⟩) (Algebra.adjoin_le ?_)
    rintro _ rfl
    exact ⟨0, zero_mem _, 1, one_mem _, by ring⟩
  exact fun g hg => hle hg

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MaxIdealPowLimits in
theorem maximalIdealGeneratedByCoords : MaximalIdealGeneratedByCoords.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ
  obtain ⟨_, _, _, hle, hmax, hspan, _⟩ := σ.ch.regm
  have hxm : ∀ k, Fin.append σ.ch.x σ.ch.y k ∈ IsLocalRing.maximalIdeal σ.ch.S := fun k => by
    rw [← hspan]; exact Ideal.subset_span ⟨k, rfl⟩
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have := (hmax _).1 (hxm (Fin.castAdd _ i))
    simp only [Fin.append_left] at this; exact this
  · have := (hmax _).1 (hxm (Fin.natAdd _ i))
    simp only [Fin.append_right] at this; exact this
  · intro x hx hx1
    have hU1 : w σ.U ≤ 1 := σ.hU.le
    obtain ⟨g, hg, h, hh, hwh, rfl⟩ := (CenterLocalization.mem_centerLocalization_iff σ.ch hU1 x).1 hx
    have hh0 : h ≠ 0 := fun e => by rw [e, map_zero] at hwh; exact zero_ne_one hwh
    obtain ⟨s0, hs0, g', hg', rfl⟩ := exists_eq_add_mul_of_mem_adjoinSubalgebra σ.ch σ.U g hg
    obtain ⟨t, ht, rfl⟩ := Subalgebra.mem_map.1 hs0
    have hwg : w (σ.l.val t + σ.U * g') < 1 := by
      rw [map_div₀, hwh, div_one] at hx1; exact hx1
    have hUg : w (σ.U * g') < 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_right (by positivity) (CenterLocalization.valuation_le_one_of_mem_adjoinSubalgebra σ.ch hU1 g' hg')).trans_lt σ.hU
    have hwt : w (σ.l.val t) < 1 := by
      have e : σ.l.val t = (σ.l.val t + σ.U * g') - σ.U * g' := by ring
      rw [e]; exact (w.map_sub _ _).trans_lt (max_lt hwg hUg)
    have htm : (⟨t, ht⟩ : σ.ch.S) ∈ IsLocalRing.maximalIdeal σ.ch.S := (hmax _).2 hwt
    rw [← hspan, Ideal.mem_span_range_iff_exists_fun] at htm
    obtain ⟨c, hcs⟩ := htm
    have hRU : ∀ z ∈ CenterLocalization.adjoinSubalgebra p w σ.ch σ.U, z / h ∈ σ.centerSubring := fun z hz =>
      (CenterLocalization.mem_centerLocalization_iff σ.ch hU1 _).2 ⟨z, hz, h, hh, hwh, rfl⟩
    have hcA : ∀ k, (((c k : σ.ch.S) : σ.l) : Ω) ∈ CenterLocalization.adjoinSubalgebra p w σ.ch σ.U := fun k =>
      (le_sup_left : σ.ch.S.map σ.l.val ≤ _) (Subalgebra.mem_map.2 ⟨c k, (c k).2, rfl⟩)
    refine ⟨fun i => (((c (Fin.castAdd _ i) : σ.ch.S) : σ.l) : Ω) / h,
      fun j => (((c (Fin.natAdd _ j) : σ.ch.S) : σ.l) : Ω) / h, g' / h,
      fun i => hRU _ (hcA _), fun j => hRU _ (hcA _), hRU _ hg', ?_⟩
    have ht' : σ.l.val t = ∑ k, (((c k : σ.ch.S) : σ.l) : Ω) * (((Fin.append σ.ch.x σ.ch.y k : σ.ch.S) : σ.l) : Ω) := by
      have := congrArg (fun z : σ.ch.S => (((z : σ.ch.S) : σ.l) : Ω)) hcs
      push_cast at this
      exact this.symm
    rw [ht', Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    unfold CoordinateChart.boundary
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← add_div, ← add_div]
    congr 1; ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
