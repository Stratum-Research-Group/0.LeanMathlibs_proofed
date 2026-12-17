import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValuationBasis
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

noncomputable def gaussValuation {R : ℕ} (x : Fin R → Ω) (γ : Fin R → ℤ) : ℝ≥0 := ∏ l, w (x l) ^ γ l

variable {w} {R : ℕ} {x : Fin R → Ω} (hx : ∀ i, x i ≠ 0)
include hx

theorem gaussValuation_add (γ δ : Fin R → ℤ) : gaussValuation w x (γ + δ) = gaussValuation w x γ * gaussValuation w x δ := by
  unfold gaussValuation
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Pi.add_apply, zpow_add₀ ((Valuation.ne_zero_iff w).2 (hx l))]

theorem gaussValuation_zero : gaussValuation w x 0 = 1 := by simp [gaussValuation]

theorem gaussValuation_zsmul (n : ℤ) (γ : Fin R → ℤ) : gaussValuation w x (n • γ) = gaussValuation w x γ ^ n := by
  unfold gaussValuation
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem gaussValuation_sum {ι : Type*} (s : Finset ι) (f : ι → Fin R → ℤ) :
    gaussValuation w x (∑ j ∈ s, f j) = ∏ j ∈ s, gaussValuation w x (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussValuation_zero hx]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, gaussValuation_add hx, ih]
end

theorem pow_zpow_comm (A : ℝ≥0) (α : ℤ) (N : ℕ) : (A ^ α) ^ N = (A ^ N) ^ α := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

def mvPolynomialExtension {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {R : ℕ} (x : Fin R → Ω)
    (hx : ∀ i, x i ≠ 0) (L : IntermediateField C Ω) (N : ℕ) : Submodule ℤ (Fin R → ℤ) where
  carrier := {γ | ∃ a ∈ L, a ≠ 0 ∧ ∃ c : C, c ≠ 0 ∧ w a ^ N = w (c : Ω) * gaussValuation w x γ}
  add_mem' := by
    rintro γ δ ⟨a, ha, ha0, c, hc0, hA⟩ ⟨b, hb, hb0, c', hc0', hB⟩
    refine ⟨a * b, mul_mem ha hb, mul_ne_zero ha0 hb0, c * c', mul_ne_zero hc0 hc0', ?_⟩
    rw [map_mul, mul_pow, hA, hB, gaussValuation_add hx, MulMemClass.coe_mul, map_mul]; ring
  zero_mem' := ⟨1, one_mem _, one_ne_zero, 1, one_ne_zero, by simp [gaussValuation_zero hx]⟩
  smul_mem' := by
    rintro n γ ⟨a, ha, ha0, c, hc0, hA⟩
    refine ⟨a ^ n, zpow_mem ha n, zpow_ne_zero n ha0, c ^ n, zpow_ne_zero n hc0, ?_⟩
    have hcz : ((c ^ n : C) : Ω) = (c : Ω) ^ n := map_zpow₀ C.subtype c n
    rw [map_zpow₀, pow_zpow_comm, hA, mul_zpow, gaussValuation_zsmul hx, hcz, map_zpow₀]

theorem exists_basis_isValueIndependent (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    valuationBasis p w C := by
  intro _ hS L R x D hxL hx htor
  classical
  haveI : IsAlgClosed C := hS.2.2.2.1
  set N := D.factorial
  have hN : N ≠ 0 := Nat.factorial_ne_zero D
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  set M := mvPolynomialExtension w C x hx.1 L N
  obtain ⟨r', b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin R)) M
  have hb : ∀ j, ∃ a ∈ L, a ≠ 0 ∧ ∃ c : C, c ≠ 0 ∧ w a ^ N = w (c : Ω) * gaussValuation w x (b j) :=
    fun j => (b j).2
  choose y0 hy0L hy00 c hc0 hy0v using hb
  have hd : ∀ j, ∃ d : C, d ^ N = c j := fun j => IsAlgClosed.exists_pow_nat_eq (c j) hNpos
  choose d hd using hd
  have hdne : ∀ j, (d j : Ω) ≠ 0 := fun j h =>
    hc0 j (by rw [← hd j, show d j = 0 from Subtype.ext h, zero_pow hN])
  let y : Fin r' → Ω := fun j => y0 j / d j
  have hyL : ∀ j, y j ∈ L := fun j => div_mem (hy0L j) (L.algebraMap_mem (d j))
  have hy0 : ∀ j, y j ≠ 0 := fun j => div_ne_zero (hy00 j) (hdne j)
  have hyv : ∀ j, w (y j) ^ N = gaussValuation w x (b j) := by
    intro j
    have hwd : w (d j : Ω) ^ N = w (c j : Ω) := by rw [← map_pow, ← hd j, SubmonoidClass.coe_pow]
    rw [map_div₀, div_pow, hy0v j, ← hwd,
      mul_div_cancel_left₀ _ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 (hdne j)))]
  have hprod : ∀ α : Fin r' → ℤ,
      (∏ j, w (y j) ^ α j) ^ N = gaussValuation w x (∑ j, α j • (b j : Fin R → ℤ)) := by
    intro α
    rw [gaussValuation_sum hx.1, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pow_zpow_comm, hyv j, gaussValuation_zsmul hx.1]
  have hge : R ≤ r' := by
    have hmem : ∀ l, ((N : ℤ) • Pi.single l 1 : Fin R → ℤ) ∈ M := by
      intro l
      refine ⟨x l, hxL l, hx.1 l, 1, one_ne_zero, ?_⟩
      rw [gaussValuation_zsmul hx.1, zpow_natCast]
      simp [gaussValuation, Pi.single_apply]
    let e : Fin R → M := fun l => ⟨_, hmem l⟩
    have hli : LinearIndependent ℤ e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc l
      have := congrArg (fun z : M => (z : Fin R → ℤ) l) hc
      simp [e, Pi.single_apply] at this
      rcases this with h | h
      · exact h
      · exact absurd h (by exact_mod_cast hN)
    haveI : Module.Finite ℤ M := Module.Finite.of_basis b
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_eq_card_basis b] at this
    simpa using this
  have hle : r' ≤ R := by
    haveI : Module.Finite ℤ M := Module.Finite.of_basis b
    have := Submodule.finrank_le M
    rw [Module.finrank_eq_card_basis b, Module.finrank_fin_fun] at this
    simpa using this
  obtain rfl : r' = R := le_antisymm hle hge
  refine ⟨y, hyL, ⟨hy0, fun α γ hγ hα => ?_⟩, fun a haL ha0 => ?_⟩
  · have h1 := hprod α
    rw [hα] at h1
    have h1' : gaussValuation w x (∑ j, α j • (b j : Fin r' → ℤ)) = w ((γ ^ N : C) : Ω) := by
      rw [← h1, SubmonoidClass.coe_pow, map_pow]
    have h2 := hx.2 _ (γ ^ N) (pow_ne_zero _ hγ) h1'
    have h3 : ∑ j, α j • b j = 0 := by
      apply Subtype.ext
      simpa using h2
    exact funext ((Fintype.linearIndependent_iff.1 b.linearIndependent) α h3)
  · obtain ⟨j, hj0, hjD, γ, γ', hγ0, hγ⟩ := htor a haL ha0
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hj0 hjD
    have h2 : w a ^ N = w ((γ ^ q : C) : Ω) * gaussValuation w x ((q : ℤ) • γ') := by
      rw [gaussValuation_zsmul hx.1, show N = j * q from hq, pow_mul, hγ, mul_pow, zpow_natCast,
        SubmonoidClass.coe_pow, map_pow]
      rfl
    have hmem : ((q : ℤ) • γ') ∈ M := ⟨a, haL, ha0, γ ^ q, pow_ne_zero _ hγ0, h2⟩
    set μ : M := ⟨_, hmem⟩
    have hμ : ((q : ℤ) • γ') = ∑ j, b.repr μ j • (b j : Fin r' → ℤ) := by
      have := congrArg (fun z : M => (z : Fin r' → ℤ)) (b.sum_repr μ)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have h1 := hprod (fun j => b.repr μ j)
    rw [← hμ] at h1
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ q) hNpos
    have hδ0 : δ ≠ 0 := by
      intro h0; rw [h0, zero_pow hN] at hδ; exact pow_ne_zero _ hγ0 hδ.symm
    refine ⟨δ, fun j => b.repr μ j, hδ0, ?_⟩
    refine (pow_left_inj₀ (by positivity) (by positivity) hN).1 ?_
    rw [h2, mul_pow, h1, ← hδ, SubmonoidClass.coe_pow, map_pow]

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
