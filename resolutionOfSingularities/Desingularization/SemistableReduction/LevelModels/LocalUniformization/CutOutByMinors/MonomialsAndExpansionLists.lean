import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ValuationSubalgebraDenominators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StandardEtaleSetup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    d = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  constructor
  · rintro rfl
    constructor <;> ext <;> simp
  · rintro ⟨h1, h2⟩
    ext (i | i)
    · simpa using DFunLike.congr_fun h1 i
    · simpa using DFunLike.congr_fun h2 i

theorem expansionOfList_eq_C_of_forall (l : List (LocalPresentation vk K)) (f : K) (h : ∀ p ∈ l, p.τ f = C f) : (expansionOfList l).τ f = C f := by
  classical
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hl : (expansionOfList l).τ f = C f := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp : p.τ f = C f := h p List.mem_cons_self
    show composeExpansions p.τ (expansionOfList l).τ f = C f
    ext d
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 ((expansionOfList l).τ f))) = _
    rw [hl, coeff_C, coeff_C]
    by_cases hd2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
    · rw [if_pos hd2, hp, coeff_C]
      by_cases hd1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
      · rw [if_pos hd1, if_pos ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).2 ⟨hd1, hd2⟩)]
      · rw [if_neg hd1, if_neg fun e => hd1 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 e).1]
    · rw [if_neg hd2, map_zero, map_zero, if_neg fun e => hd2 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 e).2]

theorem exists_pos_forall_le_forall_mem_list {α : Type*} (L : List α) (Z : α → ℝ → Prop)
    (h : ∀ p ∈ L, ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ → Z p m') :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ → ∀ p ∈ L, Z p m' := by
  induction L with
  | nil => exact ⟨1, one_pos, fun _ _ _ p hp => absurd hp List.not_mem_nil⟩
  | cons a L ih =>
    obtain ⟨m1, hm1, h1⟩ := h a List.mem_cons_self
    obtain ⟨m2, hm2, h2⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    refine ⟨min m1 m2, lt_min hm1 hm2, fun m' hm' hle p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h1 m' hm' (hle.trans (min_le_left _ _))
    · exact h2 m' hm' (hle.trans (min_le_right _ _)) p hp

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isMonomial_mul {η : SeminormPoint vk K} (C : FramedSemistableRing η) {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨γ, a, a', hγ, hu⟩ := hf
  obtain ⟨δ, b, b', hδ, hv⟩ := hg
  have hx : ∀ i, C.x i ≠ 0 := C.x_ne
  have hx' : ∀ j, C.x' j ≠ 0 := fun j => (C.x'unit j).2.1
  have he : f * g / (algebraMap k K (γ * δ) * (∏ i, C.x i ^ (a + b) i) * ∏ j, C.x' j ^ (a' + b') j) =
      (f / (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ a' j)) *
      (g / (algebraMap k K δ * (∏ i, C.x i ^ b i) * ∏ j, C.x' j ^ b' j)) := by
    have h1 : (∏ i, C.x i ^ (a + b) i) = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _
    have h2 : (∏ j, C.x' j ^ (a' + b') j) = (∏ j, C.x' j ^ a' j) * ∏ j, C.x' j ^ b' j := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => zpow_add₀ (hx' j) _ _
    rw [h1, h2, map_mul, div_mul_div_comm]
    congr 1; ring
  refine ⟨γ * δ, a + b, a' + b', mul_ne_zero hγ hδ, ?_⟩
  rw [he]
  exact isUnitIn_mul hu hv

theorem isMonomial_one {η : SeminormPoint vk K} (C : FramedSemistableRing η) : C.IsMonomial 1 :=
  ⟨1, 0, 0, one_ne_zero, by
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, map_one, mul_one, div_one]
    exact ⟨C.R.one_mem, one_ne_zero, by rw [inv_one]; exact C.R.one_mem⟩⟩

theorem isMonomial_pow {η : SeminormPoint vk K} (C : FramedSemistableRing η) {f : K} (hf : C.IsMonomial f) (n : ℕ) : C.IsMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomial_one C
  | succ n ih => rw [pow_succ]; exact isMonomial_mul C ih hf

theorem ne_zero_of_isMonomial {η : SeminormPoint vk K} (C : FramedSemistableRing η) {f : K} (hf : C.IsMonomial f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨γ, a, b, hγ, ha⟩ := hf
  exact ha.2.1 (by rw [zero_div])

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StandardEtaleSetup
