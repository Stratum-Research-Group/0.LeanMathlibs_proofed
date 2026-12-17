import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ArtinSchreierValuationSum
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.IntegralValuationBounds.ValuationLeOne
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierReduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem hasseDeriv_eval {K : Type*} [Field K] (N n : ℕ) (b : ℕ → K) (c c' : K) :
    (hasseDeriv n (∑ i ∈ Finset.range (N + 1), Polynomial.C (b i) * (X - Polynomial.C c) ^ i)).eval c' =
      ∑ i ∈ Finset.range (N + 1), b i * ((c' - c) ^ (i - n) * (i.choose n : K)) := by
  rw [← taylor_coeff, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylor_mul, taylor_C, taylor_pow, map_sub, taylor_X, taylor_C, coeff_C_mul]
  have hX : (X + Polynomial.C c' - Polynomial.C c : K[X]) = X + Polynomial.C (c' - c) := by
    rw [Polynomial.C_sub]; ring
  rw [hX, coeff_X_add_C_pow]

variable (w : Valuation Ω ℝ≥0)

theorem natCast_le (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem natCast_eq_one (p : ℕ) [CharP k p] [Fact p.Prime] (_hw : trivialValuation k Ω w) {n : ℕ} (hn : ¬ p ∣ n) :
    w (n : Ω) = 1 := by
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  exact Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.IntegerAdjoin.valuation_natCast_eq_one p n (fun h => hn ((CharP.cast_eq_zero_iff Ω p n).mp h))

theorem exists_artinSchreier_root_mem_henselization (p : ℕ) [Fact p.Prime] [CharP Ω p] (hHenselizationUniversalProperty : HenselizationUniversalProperty k Ω w) (hH : HenselLemma k Ω w)
    (F' : IntermediateField k Ω) {a : Ω} (ha : a ∈ henselization w F') (hwa : w a < 1) :
    ∃ e ∈ henselization w F', e ^ p - e = a := by
  obtain ⟨⟨E, hE⟩, hsub, -⟩ := hHenselizationUniversalProperty F'
  have hp := (Fact.out : p.Prime)
  have hp0 : p ≠ 0 := hp.ne_zero
  let P : Ω → Prop := fun x => x ∈ henselization w F' ∧ w x ≤ 1
  have hPsub : ∀ x y, P x → P y → P (x - y) := by
    intro x y hx hy
    refine ⟨?_, (w.map_sub x y).trans (max_le hx.2 hy.2)⟩
    have h1 : x ∈ (E : Set Ω) := hE ▸ hx.1
    have h2 : y ∈ (E : Set Ω) := hE ▸ hy.1
    rw [← hE]; exact E.sub_mem h1 h2
  have hP0 : P 0 := ⟨hsub F'.zero_mem, by simp⟩
  have hP1 : P 1 := ⟨hsub F'.one_mem, by simp⟩
  have hPa : P a := ⟨ha, hwa.le⟩
  have hite : ∀ (c : Prop) [Decidable c] x, P x → P (if c then x else 0) := by
    intro c _ x hx; split_ifs; exacts [hx, hP0]
  obtain ⟨θ, hθ, hθ0, -⟩ := hH.1 F' (X ^ p - X - Polynomial.C a) 0 (fun i => by
      simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_C]
      exact hPsub _ _ (hPsub _ _ (hite _ _ hP1) (hite _ _ hP1)) (hite _ _ hPa)) hP0.1 (by simp) (by
      simp [derivative_X_pow, zero_pow hp0, CharP.cast_eq_zero]
      exact hwa)
  refine ⟨θ, hθ, ?_⟩
  simp at hθ0
  exact sub_eq_zero.1 hθ0

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierReduction
