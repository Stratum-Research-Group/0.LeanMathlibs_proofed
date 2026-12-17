import Desingularization.SemistableReduction.AbhyankarInequality.IndependenceBound
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

noncomputable def monomialValue {R : ℕ} (w : Valuation Ω ℝ≥0) (x : Fin R → Ω) (γ : Fin R → ℤ) : ℝ≥0 :=
  ∏ l, w (x l) ^ γ l

section
variable {R : ℕ} {x : Fin R → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x)
include hx

theorem monomialValue_add (γ δ : Fin R → ℤ) : monomialValue w x (γ + δ) = monomialValue w x γ * monomialValue w x δ := by
  unfold monomialValue
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Pi.add_apply, zpow_add₀ (by simpa using hx.1 l)]

theorem monomialValue_zero : monomialValue w x 0 = 1 := by simp [monomialValue]

theorem monomialValue_zsmul (n : ℤ) (γ : Fin R → ℤ) : monomialValue w x (n • γ) = monomialValue w x γ ^ n := by
  unfold monomialValue
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem monomialValue_sum {ι : Type*} (s : Finset ι) (f : ι → Fin R → ℤ) :
    monomialValue w x (∑ j ∈ s, f j) = ∏ j ∈ s, monomialValue w x (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomialValue_zero hx]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, monomialValue_add hx, ih]

theorem eq_zero_of_monomialValue_eq_one {γ : Fin R → ℤ} (h : monomialValue w x γ = 1) : γ = 0 := hx.2 γ h
end

theorem zpow_pow_eq_pow_zpow (A : ℝ≥0) (α : ℤ) (N : ℕ) : (A ^ α) ^ N = (A ^ N) ^ α := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

def powValueLattice {R : ℕ} (w : Valuation Ω ℝ≥0) (x : Fin R → Ω) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (K : IntermediateField k Ω) (N : ℕ) : Submodule ℤ (Fin R → ℤ) where
  carrier := {γ | ∃ a ∈ K, a ≠ 0 ∧ w a ^ N = monomialValue w x γ}
  add_mem' := by
    rintro γ δ ⟨a, ha, ha0, hA⟩ ⟨b, hb, hb0, hB⟩
    exact ⟨a * b, mul_mem ha hb, mul_ne_zero ha0 hb0, by rw [map_mul, mul_pow, hA, hB, monomialValue_add hx]⟩
  zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp [monomialValue_zero hx]⟩
  smul_mem' := by
    rintro n γ ⟨a, ha, ha0, hA⟩
    refine ⟨a ^ n, zpow_mem ha n, zpow_ne_zero n ha0, ?_⟩
    rw [map_zpow₀, zpow_pow_eq_pow_zpow, hA, monomialValue_zsmul hx]

theorem exists_multiplicativelyIndependentValues_basis {R : ℕ} {x : Fin R → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) {K : IntermediateField k Ω}
    (hxK : ∀ i, x i ∈ K) {D : ℕ}
    (htor : ∀ a ∈ K, a ≠ 0 → ∃ j, 0 < j ∧ j ≤ D ∧ ∃ γ : Fin R → ℤ, w a ^ j = monomialValue w x γ) :
    ∃ (r : ℕ) (y : Fin r → Ω), R ≤ r ∧ (∀ i, y i ∈ K) ∧ Desingularization.MultiplicativelyIndependentValues w y ∧
      ∀ a ∈ K, a ≠ 0 → ∃ α : Fin r → ℤ, w a = ∏ i, w (y i) ^ α i := by
  classical
  set N := D.factorial
  have hN : N ≠ 0 := Nat.factorial_ne_zero D
  set M := powValueLattice w x hx K N
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin R)) M
  have hb : ∀ j, ∃ a ∈ K, a ≠ 0 ∧ w a ^ N = monomialValue w x (b j) := fun j => (b j).2
  choose y hyK hy0 hyv using hb
  have hprod : ∀ α : Fin r → ℤ, (∏ j, w (y j) ^ α j) ^ N = monomialValue w x (∑ j, α j • (b j : Fin R → ℤ)) := by
    intro α
    rw [monomialValue_sum hx, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [zpow_pow_eq_pow_zpow, hyv j, monomialValue_zsmul hx]
  refine ⟨r, y, ?_, hyK, ⟨hy0, fun α hα => ?_⟩, fun a haK ha0 => ?_⟩
  · have hmem : ∀ l, ((N : ℤ) • Pi.single l 1 : Fin R → ℤ) ∈ M := by
      intro l
      refine ⟨x l, hxK l, hx.1 l, ?_⟩
      rw [monomialValue_zsmul hx, zpow_natCast]
      congr 1
      simp [monomialValue, Pi.single_apply]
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
  · have h1 := hprod α
    rw [hα, one_pow] at h1
    have h2 := eq_zero_of_monomialValue_eq_one hx h1.symm
    have h3 : ∑ j, α j • b j = 0 := by
      apply Subtype.ext
      simpa using h2
    exact funext ((Fintype.linearIndependent_iff.1 b.linearIndependent) α h3)
  · obtain ⟨j, hj0, hjD, γ, hγ⟩ := htor a haK ha0
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hj0 hjD
    have hmem : ((q : ℤ) • γ) ∈ M := by
      refine ⟨a, haK, ha0, ?_⟩
      rw [monomialValue_zsmul hx, ← hγ, show N = j * q from hq, pow_mul, zpow_natCast]
    set μ : M := ⟨_, hmem⟩
    refine ⟨fun j => b.repr μ j, ?_⟩
    have hμ : ((q : ℤ) • γ) = ∑ j, b.repr μ j • (b j : Fin R → ℤ) := by
      have := congrArg (fun z : M => (z : Fin R → ℤ)) (b.sum_repr μ)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have h1 := hprod (fun j => b.repr μ j)
    rw [← hμ] at h1
    have h2 : w a ^ N = monomialValue w x ((q : ℤ) • γ) := by
      rw [monomialValue_zsmul hx, ← hγ, show N = j * q from hq, pow_mul, zpow_natCast]
    rw [← h2] at h1
    exact (pow_left_inj₀ (by positivity) (by positivity) hN).1 h1.symm

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound
