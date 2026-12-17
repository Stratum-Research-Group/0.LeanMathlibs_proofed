import Desingularization.SemistableReduction.SameTranscendenceDegree.ExchangedFieldState
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.LaurentMonomials
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def optionVariables {r : ℕ} (u : Ω) (x : Fin r → Ω) : Option (Fin r) → Ω := fun o => o.elim u x

def monomialExponent {r : ℕ} (p : (Fin r → ℤ) × ℤ) : Option (Fin r) → ℤ := fun o => o.elim p.2 p.1

theorem laurentMonomial_optionVariables {r : ℕ} (u : Ω) (x : Fin r → Ω) (v : Option (Fin r) → ℤ) :
    laurentMonomial (optionVariables u x) v = laurentMonomial x (fun i => v (some i)) * u ^ v none := by
  simp only [laurentMonomial, Fintype.prod_option, optionVariables, Option.elim]
  rw [mul_comm]

theorem laurentMonomial_optionVariables_monomialExponent {r : ℕ} (u : Ω) (x : Fin r → Ω) (p : (Fin r → ℤ) × ℤ) :
    laurentMonomial (optionVariables u x) (monomialExponent p) = laurentMonomial x p.1 * u ^ p.2 := by
  rw [laurentMonomial_optionVariables]; rfl

theorem valuation_laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : w (laurentMonomial u a) = ∏ i, w (u i) ^ a i := by
  simp [laurentMonomial, map_prod, map_zpow₀]

theorem eq_zero_of_valuation_laurentMonomial_eq_one {r : ℕ} {u : Ω} {x : Fin r → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) (v : Option (Fin r) → ℤ)
    (h1 : w (laurentMonomial (optionVariables u x) v) = 1) (h0 : v none = 0) : v = 0 := by
  rw [laurentMonomial_optionVariables, h0, zpow_zero, mul_one, valuation_laurentMonomial] at h1
  have := hx.2 _ h1
  funext o
  cases o with
  | none => exact h0
  | some i => exact congrFun this i

end Desingularization.SemistableReduction.GoodCharts.LaurentMonomials

namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.LaurentMonomials Desingularization.SemistableReduction.GoodCharts.RationalRankAndResidueDegree

theorem perronToricCoordinates_of_abhyankarInequality {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hP : Charts.PerronMultiplicative Ω w) (hA : LocalMonomialization.AbhyankarInequality k Ω w) : PerronToricCoordinates k Ω w := by
  classical
  intro l S u hl hu hSU Λ hΛ
  have hU : ∀ o, optionVariables u S.x o ≠ 0 := by
    intro o; cases o with
    | none => exact hu
    | some i => exact S.monomialCoordinates_ne_zero i
  obtain ⟨r', c', b, hrc, hind, hlt, hone, hpos, hker, hfac⟩ :=
    hP (Option (Fin S.r)) (optionVariables u S.x) hU (Λ.image monomialExponent) (by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      rw [laurentMonomial_optionVariables_monomialExponent]; exact hΛ p hp)
  rw [Fintype.card_option, Fintype.card_fin] at hrc
  have hmemF : ∀ v, laurentMonomial (optionVariables u S.x) v ∈ (l ⊔ k⟮u⟯ : IntermediateField k Ω) := by
    intro v
    refine prod_mem fun o _ => zpow_mem ?_ _
    cases o with
    | none => exact (le_sup_right : k⟮u⟯ ≤ l ⊔ k⟮u⟯) (mem_adjoin_simple_self k u)
    | some i => exact (le_sup_left : l ≤ l ⊔ k⟮u⟯) (S.mem_field_of_mem_localRing (S.x_mem i).1)
  have hr' : r' ≤ S.r := by
    have := le_rationalRank_of_multiplicativelyIndependentValues hw hA (PotentialDecrease.essFiniteType_sup_adjoin hl u) (fun j => hmemF _) hind
    rw [← hSU.1, ← S.r_eq] at this; exact this
  have hc' : c' ≤ 1 := by
    by_contra hc'
    have hc : 1 < c' := by omega
    set i0 : Fin c' := ⟨0, by omega⟩ with hi0
    set i1 : Fin c' := ⟨1, hc⟩ with hi1
    set κ0 := b (.inr i0) with hκ0
    set κ1 := b (.inr i1) with hκ1
    set v := κ1 none • κ0 - κ0 none • κ1 with hv
    have hvn : v none = 0 := by simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hvw : w (laurentMonomial (optionVariables u S.x) v) = 1 := by
      rw [hv, sub_eq_add_neg, laurentMonomial_add hU, ← neg_smul, laurentMonomial_zsmul, laurentMonomial_zsmul, map_mul, map_zpow₀,
        map_zpow₀, hone, hone]
      simp
    have hv0 := eq_zero_of_valuation_laurentMonomial_eq_one S.valIndep v hvw hvn
    have h01 : (Sum.inr i0 : Fin r' ⊕ Fin c') ≠ .inr i1 := by simp [hi0, hi1]
    have := congrArg (fun t => b.repr t (.inr i1)) hv0
    simp only [hv, hκ0, hκ1, map_sub, map_smul, Module.Basis.repr_self, Finsupp.coe_sub,
      Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, if_neg h01,
      if_true, mul_zero, mul_one, zero_sub, neg_eq_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    have hκ0n : κ0 none = 0 := this
    exact b.ne_zero _ (eq_zero_of_valuation_laurentMonomial_eq_one S.valIndep κ0 (hone i0) hκ0n)
  obtain rfl : c' = 1 := by omega
  obtain rfl : r' = S.r := by omega
  set κ := b (.inr 0) with hκ
  have hκw : w (laurentMonomial (optionVariables u S.x) κ) = 1 := hone 0
  have hκn : κ none ≠ 0 := fun h => b.ne_zero _ (eq_zero_of_valuation_laurentMonomial_eq_one S.valIndep κ hκw h)
  obtain ⟨σ, hσ, hσκ⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ 0 < σ * κ none := by
    rcases lt_or_gt_of_ne hκn with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have he : ((σ * κ none).toNat : ℤ) = σ * κ none := Int.toNat_of_nonneg hσκ.le
  have hζ : u ^ (σ * κ none).toNat / laurentMonomial S.x (fun i => -(σ * κ (some i))) = laurentMonomial (optionVariables u S.x) κ ^ σ := by
    rw [← laurentMonomial_zsmul, laurentMonomial_optionVariables, div_eq_mul_inv, ← laurentMonomial_neg, mul_comm, ← zpow_natCast, he]
    congr 1
    · congr 1; funext i; simp
  refine ⟨(σ * κ none).toNat, fun i => -(σ * κ (some i)), fun j => laurentMonomial (optionVariables u S.x) (b (.inl j)),
    u ^ (σ * κ none).toNat / laurentMonomial S.x (fun i => -(σ * κ (some i))), by omega, rfl, ?_, ?_, hind, ?_⟩
  · rw [hζ, map_zpow₀, hκw, one_zpow]
  · intro i
    exact ⟨hlt i, _, _, laurentMonomial_optionVariables _ _ _⟩
  · intro a n
    have hAeq : laurentMonomial S.x a * u ^ n = laurentMonomial (optionVariables u S.x) (monomialExponent (a, n)) := (laurentMonomial_optionVariables_monomialExponent u S.x (a, n)).symm
    refine ⟨fun j => b.repr (monomialExponent (a, n)) (.inl j), σ * b.repr (monomialExponent (a, n)) (.inr 0), ?_, ?_, ?_⟩
    · rw [hAeq, hfac (monomialExponent (a, n)), hζ, ← zpow_mul, ← mul_assoc, hσ, one_mul]
      simp only [laurentMonomial, Fintype.prod_sum_type, Fin.prod_univ_one]
      rfl
    · intro hmem j
      exact hpos _ (Finset.mem_image_of_mem _ hmem) j
    · intro h1
      rw [hAeq] at h1
      have h0 : ∀ j, b.repr (monomialExponent (a, n)) (.inl j) = 0 := hker _ h1
      refine ⟨funext h0, ?_⟩
      have hs := congrFun (b.sum_repr (monomialExponent (a, n))) none
      simp only [Finset.sum_apply, Fintype.sum_sum_type, h0, Fin.sum_univ_one, Pi.smul_apply,
        smul_eq_mul] at hs
      simp only [zero_mul, Finset.sum_const_zero, zero_add, ← hκ] at hs
      have hAn : monomialExponent (a, n) none = n := rfl
      rw [hAn] at hs
      rw [he]
      linear_combination (-1 : ℤ) * hs - (κ none * b.repr (monomialExponent (a, n)) (.inr 0)) * hσ

end Desingularization.SemistableReduction.GoodCharts
