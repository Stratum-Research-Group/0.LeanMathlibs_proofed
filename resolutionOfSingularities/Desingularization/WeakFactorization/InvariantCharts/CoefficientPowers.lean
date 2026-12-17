import Desingularization.WeakFactorization.InvariantCharts.SplittingEntrySums
import Desingularization.WeakFactorization.BirationalCobordism.ChartAlgebras
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.BirationalCobordism

universe u

section
def sigmaSigmaComm {α β : Type*} (γ : α → β → Type*) : (Σ i : α, Σ c : β, γ i c) ≃ Σ c : β, Σ i : α, γ i c where
  toFun x := ⟨x.2.1, x.1, x.2.2⟩
  invFun y := ⟨y.2.1, y.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exists_regrouping_equiv {m r N : ℕ} (a : Fin m → Fin N) (P : Fin r → (Fin N → ℕ))
    (hP : ∀ c, (Finset.univ.filter (fun l => a l = c)).card = ∑ i, P i c) :
    ∃ τ : (Σ i : Fin r, Σ c : Fin N, Fin (P i c)) ≃ Fin m, ∀ x, a (τ x) = x.2.1 := by
  have hcard : ∀ c, Fintype.card (Σ i : Fin r, Fin (P i c)) = Fintype.card {l // a l = c} := by
    intro c
    rw [Fintype.card_sigma, Fintype.card_subtype]
    simp only [Fintype.card_fin]
    exact (hP c).symm
  let eqv : ∀ c, (Σ i : Fin r, Fin (P i c)) ≃ {l // a l = c} := fun c => Fintype.equivOfCardEq (hcard c)
  refine ⟨(sigmaSigmaComm (fun i c => Fin (P i c))).trans
    ((Equiv.sigmaCongrRight eqv).trans (Equiv.sigmaFiberEquiv a)), fun x => ?_⟩
  show a ((eqv x.2.1) ⟨x.1, x.2.2⟩).1 = x.2.1
  exact ((eqv x.2.1) ⟨x.1, x.2.2⟩).2
end

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem prod_mem_coeffPower_of_mem {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ} {R : Subalgebra k K} (a : Fin d → ℕ) (ha : ∀ l, a l ≤ n)
    (hs : ∑ l, a l = e) (g : Fin d → K) (hg : ∀ l, g l ∈ E (a l) R) : ∏ l, g l ∈ coefficientPower E n d e R := by
  exact Submodule.subset_span ⟨a, ha, hs, g, hg, rfl⟩

def lineWeights (a : ℚ) (N : ℕ) : Fin N → ℤ := fun c => (a.den : ℤ) * (c : ℕ) - a.num

theorem mem_spanIn_products_of_coeffPower (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (a : ℚ) : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d e : ℕ, d₀ ∣ d →
    (e : ℚ) = a * d → ∀ (r : ℕ) (R : Subalgebra k K) (x : K), x ∈ coefficientPower E n (r * d) (r * e) R →
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ coefficientPower E n d e R) ∧ f = ∏ i, y i} := by
  obtain ⟨d₀, hd₀, hsplit⟩ := exists_split_of_dvd (lineWeights a (n + 1))
  refine ⟨d₀, hd₀, ?_⟩
  intro d e hd he r R x hx
  have hden : (e : ℤ) * a.den = a.num * d := by
    have h1 : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
    have h2 : ((e : ℤ) * a.den : ℚ) = (a.num * d : ℚ) := by
      push_cast
      rw [he, h1]
      ring
    exact_mod_cast h2
  unfold coefficientPower at hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  rw [SetLike.mem_coe] at hx ⊢
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨α, hα, hαs, g, hg, rfl⟩
  apply Submodule.subset_span
  let a' : Fin (r * d) → Fin (n + 1) := fun l => ⟨α l, Nat.lt_succ_of_le (hα l)⟩
  let m : Fin (n + 1) → ℕ := fun c => (Finset.univ.filter (fun l => a' l = c)).card
  have hm_sum : entrySum m = r * d := by
    have h := Finset.sum_fiberwise Finset.univ a' (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hm_ker : m ∈ weightKernel (lineWeights a (n + 1)) := by
    rw [mem_weightKernel_iff]
    have h2 : ∀ c : Fin (n + 1), lineWeights a (n + 1) c * ((m c : ℕ) : ℤ) =
        ∑ l ∈ Finset.univ.filter (fun l => a' l = c), ((a.den : ℤ) * ((α l : ℕ) : ℤ) - a.num) := by
      intro c
      rw [Finset.sum_congr rfl (g := fun _ => lineWeights a (n + 1) c) ?_]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      · intro l hl
        rw [Finset.mem_filter] at hl
        have hlc : α l = (c : ℕ) := congrArg Fin.val hl.2
        simp only [lineWeights, hlc]
    rw [Finset.sum_congr rfl (fun c _ => h2 c),
      Finset.sum_fiberwise Finset.univ a' (fun l => (a.den : ℤ) * ((α l : ℕ) : ℤ) - a.num),
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hαZ : ∑ l, ((α l : ℕ) : ℤ) = (r : ℤ) * e := by exact_mod_cast hαs
    rw [hαZ, nsmul_eq_mul]
    push_cast
    linear_combination (r : ℤ) * hden
  obtain ⟨P, hP, hPsum⟩ := hsplit d hd r m hm_ker hm_sum
  obtain ⟨τ, hτ⟩ := exists_regrouping_equiv a' P (fun c => by rw [← Finset.sum_apply, hPsum])
  have hcardi : ∀ i, Fintype.card (Σ c : Fin (n + 1), Fin (P i c)) = d := by
    intro i
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (hP i).2
  let σ : ∀ i, Fin d ≃ (Σ c : Fin (n + 1), Fin (P i c)) := fun i => (Fintype.equivFinOfCardEq (hcardi i)).symm
  refine ⟨fun i => ∏ l : Fin d, g (τ ⟨i, σ i l⟩), fun i => ?_, ?_⟩
  · refine prod_mem_coeffPower_of_mem (fun l => α (τ ⟨i, σ i l⟩)) (fun l => hα _) ?_ _ (fun l => hg _)
    have hv : ∀ s : Σ c : Fin (n + 1), Fin (P i c), α (τ ⟨i, s⟩) = (s.1 : ℕ) :=
      fun s => congrArg Fin.val (hτ ⟨i, s⟩)
    simp only [hv]
    rw [Equiv.sum_comp (σ i) (fun s => (s.1 : ℕ)), Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hk := mem_weightKernel_iff.mp (hP i).1
    have hs := (hP i).2
    simp only [lineWeights] at hk
    simp only [entrySum] at hs
    have e1 : ∑ c : Fin (n + 1), ((a.den : ℤ) * ((c : ℕ) : ℤ) - a.num) * ((P i c : ℕ) : ℤ) =
        (a.den : ℤ) * ∑ c : Fin (n + 1), ((P i c : ℕ) : ℤ) * ((c : ℕ) : ℤ) -
          a.num * ∑ c : Fin (n + 1), ((P i c : ℕ) : ℤ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hsZ : ∑ c : Fin (n + 1), ((P i c : ℕ) : ℤ) = d := by exact_mod_cast hs
    rw [hsZ] at e1
    have key : (a.den : ℤ) * ∑ c : Fin (n + 1), ((P i c : ℕ) : ℤ) * ((c : ℕ) : ℤ) = (a.den : ℤ) * e := by
      linear_combination hk - e1 - hden
    have hden0 : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_nz
    have key' := mul_left_cancel₀ hden0 key
    exact_mod_cast key'
  · rw [← Equiv.prod_comp τ g, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ => (Equiv.prod_comp (σ i) (fun s => g (τ ⟨i, s⟩))).symm

theorem mul_mem_coeffPower {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d₁ e₁ d₂ e₂ : ℕ} {R : Subalgebra k K} {x y : K}
    (hx : x ∈ coefficientPower E n d₁ e₁ R) (hy : y ∈ coefficientPower E n d₂ e₂ R) : x * y ∈ coefficientPower E n (d₁ + d₂) (e₁ + e₂) R := by
  have hx' : x ∈ Submodule.span R {f | ∃ a : Fin d₁ → ℕ, (∀ l, a l ≤ n) ∧ ∑ l, a l = e₁ ∧
      ∃ g : Fin d₁ → K, (∀ l, g l ∈ E (a l) R) ∧ f = ∏ l, g l} := hx
  have hy' : y ∈ Submodule.span R {f | ∃ a : Fin d₂ → ℕ, (∀ l, a l ≤ n) ∧ ∑ l, a l = e₂ ∧
      ∃ g : Fin d₂ → K, (∀ l, g l ∈ E (a l) R) ∧ f = ∏ l, g l} := hy
  have hxy := Submodule.mul_mem_mul hx' hy'
  rw [Submodule.span_mul_span] at hxy
  refine Submodule.span_mono ?_ hxy
  rintro _ ⟨u, ⟨a₁, ha₁, hs₁, g₁, hg₁, rfl⟩, v, ⟨a₂, ha₂, hs₂, g₂, hg₂, rfl⟩, rfl⟩
  refine ⟨Fin.append a₁ a₂, ?_, ?_, Fin.append g₁ g₂, ?_, ?_⟩
  · intro l
    cases l using Fin.addCases <;> simp [ha₁, ha₂]
  · rw [Fin.sum_univ_add]
    simp [hs₁, hs₂]
  · intro l
    cases l using Fin.addCases <;> simp [hg₁, hg₂]
  · rw [Fin.prod_univ_add]
    simp

theorem one_mem_coeffPower {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n : ℕ} {R : Subalgebra k K} : (1 : K) ∈ coefficientPower E n 0 0 R := by
  exact Submodule.subset_span ⟨Fin.elim0, fun l => l.elim0, by simp, Fin.elim0, fun l => l.elim0, by simp⟩

theorem prod_mem_coeffPower {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d : ℕ} {R : Subalgebra k K} : ∀ (r : ℕ) (es : Fin r → ℕ) (ys : Fin r → K),
    (∀ i, ys i ∈ coefficientPower E n d (es i) R) → ∏ i, ys i ∈ coefficientPower E n (r * d) (∑ i, es i) R := by
  intro r
  induction r with
  | zero =>
    intro es ys _
    rw [Fin.prod_univ_zero, Fin.sum_univ_zero, Nat.zero_mul]
    exact one_mem_coeffPower
  | succ r ih =>
    intro es ys hys
    have h := mul_mem_coeffPower (ih (fun i => es i.castSucc) (fun i => ys i.castSucc) (fun i => hys _))
      (hys (Fin.last r))
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Nat.succ_mul]
    exact h

end Desingularization.WeakFactorization.InvariantCharts
