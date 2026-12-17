import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ToricRefinementOfChain
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeStepMonomials
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace FiniteSetOfPairs

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure in
theorem one_add_U_mem_adicCompletion_and_inv_mem (s : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω}
    (d : RegularLocalChartData p w κ τ) (h1 : RefinesStateBoundary d s) :
    1 + s.U ∈ adicCompletion w d.R.toSubring ∧ (1 + s.U)⁻¹ ∈ adicCompletion w d.R.toSubring ∧ 1 + s.U ≠ 0 := by
  have hA : 1 + s.U ∈ (s.ch.S.map s.l.val ⊔ Algebra.adjoin s.κ {s.U}) :=
    Subalgebra.add_mem _ (Subalgebra.one_mem _)
      ((le_sup_right : Algebra.adjoin s.κ {s.U} ≤ _) (Algebra.subset_adjoin rfl))
  have hw1 : w (1 + s.U) = 1 := Valuation.map_one_add_of_lt w s.hU
  refine ⟨h1.1 (mem_adicCompletion_of_mem w _ (Subring.add_mem _ (Subring.one_mem _) (U_mem_centerRing s))),
    h1.1 (mem_adicCompletion_of_mem w _ (Subring.subset_closure ⟨1, Subalgebra.one_mem _, 1 + s.U, hA, hw1, (one_div _).symm⟩)),
    fun h0 => by rw [h0, map_zero] at hw1; exact zero_ne_one hw1⟩

end FiniteSetOfPairs

variable (p : ℕ) [Fact p.Prime]

namespace FiniteSetOfPairs

theorem finite_setOf_exists_eq_apply {ι α : Type*} [Finite ι] (f : ι → α) : {pr : α | ∃ i, pr = f i}.Finite :=
  (Set.finite_range f).subset (fun _ ⟨i, h⟩ => ⟨i, h.symm⟩)

theorem finite_setOf_and_of_finite {α : Type*} (P : Prop) {Q : α → Prop} (h : {a | Q a}.Finite) : {a | P ∧ Q a}.Finite :=
  h.subset fun _ h => h.2

theorem finite_setOf_or {α : Type*} {P Q : α → Prop} (h1 : {a | P a}.Finite) (h2 : {a | Q a}.Finite) :
    {a | P a ∨ Q a}.Finite := by
  rw [Set.ofPred_or]; exact h1.union h2

theorem finite_setOf_eq {α : Type*} (b : α) : {a | a = b}.Finite := Set.finite_singleton b

theorem finite_setOf_exists_and_eq_of_finite {β α : Type*} (P : β → Prop) (hP : {b | P b}.Finite) (F : β → α) :
    {x | ∃ b, P b ∧ x = F b}.Finite :=
  (hP.image F).subset (by rintro x ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩)

theorem finite_setOf_exists_eq_some_and {β α : Type*} (o : Option β) (Q : β → α → Prop) (h : ∀ b, {x | Q b x}.Finite) :
    {x | ∃ b, o = some b ∧ Q b x}.Finite := by
  cases o with
  | none => exact Set.finite_empty.subset (by rintro x ⟨b, hb, -⟩; cases hb)
  | some b0 => exact (h b0).subset (by rintro x ⟨b, hb, hx⟩; cases hb; exact hx)

theorem finite_setOf_subtype_of_forall_mem {Ω : Type*} {S : Set Ω} (s : Set Ω) (hs : s.Finite) (P : S → Prop)
    (hP : ∀ g, P g → (g : Ω) ∈ s) : {g : S | P g}.Finite :=
  (hs.preimage Subtype.val_injective.injOn).subset fun g hg => hP g hg

theorem finite_setOf_hasseDeriv_eval_pairs {Ω : Type*} [CommRing Ω] (f : Polynomial Ω) (c : Ω) (G : ℕ → Ω) (s : Ω) :
    {pr : Ω × Ω | ∃ j, 2 ≤ j ∧ pr = (G j * (hasseDeriv j f).eval c, s)}.Finite := by
  refine (((Finset.range (f.natDegree + 1)).finite_toSet.image
    (fun j => (G j * (hasseDeriv j f).eval c, s))).union (Set.finite_singleton ((0 : Ω), s))).subset ?_
  rintro pr ⟨j, -, rfl⟩
  by_cases hj : j ≤ f.natDegree
  · left; exact ⟨j, by simp; omega, rfl⟩
  · right; simp [hasseDeriv_eq_zero_of_lt_natDegree f j (by omega)]

end FiniteSetOfPairs

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FiniteSetOfPairs

theorem stepPairsFinite : StepPairsFinite.{u} p := by
  intro Ω _ _ w κ₀ K₀ n₀ r₀ d₀ ψ σ rc β β' βb
  classical
  refine finite_setOf_or (finite_setOf_exists_eq_apply _) (finite_setOf_or (finite_setOf_exists_eq_apply _) (finite_setOf_or (finite_setOf_exists_eq_apply _) (finite_setOf_or (finite_setOf_exists_eq_apply _) (finite_setOf_or (finite_setOf_eq _)
    (finite_setOf_or (finite_setOf_eq _) (finite_setOf_or (finite_setOf_and_of_finite _ (finite_setOf_or (finite_setOf_eq _) (finite_setOf_hasseDeriv_eval_pairs _ _ _ _))) (finite_setOf_or ?_ ?_)))))))
  · refine finite_setOf_and_of_finite _ (finite_setOf_or (finite_setOf_eq _) ?_)
    refine finite_setOf_exists_eq_some_and _ (fun (S1 : CoordinateChart p w rc.κ1 rc.l1) (pr : Ω × Ω) => (∃ i, pr = (S1.boundary p w i, 1)) ∨ (∃ i, pr = (((S1.y i : S1.S) : Ω), 1)) ∨
        (rc.fold = true ∧ (pr = (β', rc.sig1 rc.h1) ∨
          ∃ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p ∧
            ((∃ i, pr = (rc.sig1 (S1p.boundary p w i), 1)) ∨ ∃ i, pr = (rc.sig1 ((S1p.y i : S1p.S) : Ω), 1))))) ?_
    intro S1
    exact finite_setOf_or (finite_setOf_exists_eq_apply _) (finite_setOf_or (finite_setOf_exists_eq_apply _) (finite_setOf_and_of_finite _ (finite_setOf_or (finite_setOf_eq _)
      (finite_setOf_exists_eq_some_and _ (fun (S1p : CoordinateChart p w rc.κ1 rc.l1) (pr : Ω × Ω) =>
        (∃ i, pr = (rc.sig1 (S1p.boundary p w i), 1)) ∨ ∃ i, pr = (rc.sig1 ((S1p.y i : S1p.S) : Ω), 1))
        (fun _ => finite_setOf_or (finite_setOf_exists_eq_apply _) (finite_setOf_exists_eq_apply _))))))
  · refine finite_setOf_and_of_finite _ (finite_setOf_or (finite_setOf_eq _) (finite_setOf_or ?_ ?_))
    · exact finite_setOf_exists_and_eq_of_finite _ (finite_setOf_subtype_of_forall_mem {rc.h} (Set.finite_singleton _) _ (fun g hg => hg)) (fun hl => (β', rc.sig hl))
    · exact finite_setOf_exists_and_eq_of_finite _ (finite_setOf_subtype_of_forall_mem (Set.range (rc.Sp.boundary p w) ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω)))
        ((Set.finite_range _).union (Set.finite_range _)) _
        (by rintro g (⟨i, hi⟩ | ⟨i, hi⟩); exacts [Or.inl ⟨i, hi.symm⟩, Or.inr ⟨i, hi.symm⟩])) (fun g => (rc.sig g, 1))

theorem adjoinRootRecordPairsFinite : AdjoinRootRecordPairsFinite.{u} p := by
  intro Ω _ _ w κ₀ K₀ n₀ r₀ d₀ ψ σn rcn βnn f a q
  classical
  have hH : {hl : rcn.Sp.ambientSubring | (hl : Ω) = rcn.h}.Finite :=
    finite_setOf_subtype_of_forall_mem {rcn.h} (Set.finite_singleton _) _ (fun g hg => hg)
  have hR := (Finset.range (f.natDegree + 1)).finite_toSet
  refine (((hR.image (fun j => ((σn.U - rcn.c) ^ (q * (j - 1)) * (hasseDeriv j f).eval a, (derivative f).eval a))).union
    (hR.image2 (fun j (hl : rcn.Sp.ambientSubring) => ((rcn.b ^ q * rcn.sig hl * βnn) ^ (j - 1) * (hasseDeriv j f).eval a,
      (derivative f).eval a)) hH)).union (Set.finite_singleton ((0 : Ω), (derivative f).eval a))).subset ?_
  rintro pr ⟨j, -, (⟨-, rfl⟩ | ⟨-, hl, hhl, rfl⟩)⟩
  · by_cases hj : j ≤ f.natDegree
    · exact Or.inl (Or.inl ⟨j, by simp; omega, rfl⟩)
    · right; simp [hasseDeriv_eq_zero_of_lt_natDegree f j (by omega)]
  · by_cases hj : j ≤ f.natDegree
    · exact Or.inl (Or.inr ⟨j, by simp; omega, hl, hhl, rfl⟩)
    · right; simp [hasseDeriv_eq_zero_of_lt_natDegree f j (by omega)]

def CenteredElementIsMonomial : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsRamifiedStepFull p w σ σ' rc → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ),
      RefinesStateBoundary d σ.toUniformizationState → RefinesStateBoundary d σ'.toUniformizationState →
      σ.U - rc.c = 0 ∨ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (σ.U - rc.c)

def RamifiedBoundaryIsMonomialOfFold : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsRamifiedStepFull p w σ σ' rc → rc.fold = true → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ),
      RefinesStateBoundary d σ.toUniformizationState → RefinesStateBoundary d σ'.toUniformizationState →
      ∀ k, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.xn k)

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure in
theorem centeredElementIsMonomial_of_ramifiedBoundaryIsMonomialOfFold (hX : RamifiedBoundaryIsMonomialOfFold.{u} p) : CenteredElementIsMonomial.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σ' rc hIsRamifiedCase κ N τ d h1 h1'
  classical
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hX' := hX Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σ' rc hIsRamifiedCase
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hζ1, -, -, -, -, -, ⟨A, B, -, hU0⟩, -, -, -, -, -, -, -, -, -, -,
    S1, -, -, hrange, -, hf0, hf1⟩ := hIsRamifiedCase
  have hζA : rc.ζ ∈ (σ'.ch.S.map σ'.l.val ⊔ Algebra.adjoin σ'.κ {σ'.U}) := by
    cases hfold : rc.fold
    · obtain ⟨-, hc2, -, -, -, -, -, -, -, -, hU'⟩ := hf0 hfold
      have : rc.ζ = σ'.U + rc.c2 := by rw [hU']; ring
      rw [this]
      exact Subalgebra.add_mem _ ((le_sup_right : Algebra.adjoin σ'.κ {σ'.U} ≤ _) (Algebra.subset_adjoin rfl))
        ((le_sup_left : σ'.ch.S.map σ'.l.val ≤ _) hc2)
    · obtain ⟨S1p, hS1p⟩ := hf1 hfold
      have hζR : rc.ζ ∈ σ'.ch.ambientSubring := hS1p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact (le_sup_left : σ'.ch.S.map σ'.l.val ≤ _) hζR
  have hζ0 : rc.ζ ≠ 0 := fun h => by rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
  have hζR : rc.ζ ∈ σ'.centerSubring := Subring.subset_closure ⟨rc.ζ, hζA, 1, Subalgebra.one_mem _, map_one w, (div_one _).symm⟩
  have hζiR : rc.ζ⁻¹ ∈ σ'.centerSubring :=
    Subring.subset_closure ⟨1, Subalgebra.one_mem _, rc.ζ, hζA, hζ1, (one_div _).symm⟩
  have hζM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) rc.ζ := by
    have := isMonomialInCompletion_unit_mul w d.R.toSubring hw (fun i => ((d.x i : d.R) : Ω)) (isMonomialInCompletion_one w d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) (h1'.1 (mem_adicCompletion_of_mem w _ hζR)) hζ0
      (h1'.1 (mem_adicCompletion_of_mem w _ hζiR))
    rwa [mul_one] at this
  have hxn : ∀ k, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.xn k) := by
    cases hfold : rc.fold
    · intro k
      obtain ⟨-, -, -, -, -, -, -, hbdM, -⟩ := hf0 hfold
      obtain ⟨i, hi⟩ : rc.xn k ∈ Set.range (S1.boundary p w) := by rw [hrange.1]; exact ⟨k, rfl⟩
      rw [← hi]
      exact isMonomialInCompletion_of_isMonomialInChart σ'.ch d.R.toSubring hw _ hx0 (fun f hf => h1'.1 (mem_adicCompletion_of_mem w _ (mem_of_mem_chart_ambientSubring hf))) h1'.2
        (hbdM i)
    · exact hX' hfold κ N τ d h1 h1'
  right
  rw [hU0]
  exact isMonomialInCompletion_mul w _ hw _ hx0 (isMonomialInCompletion_prod_pow w _ hw _ hx0 _ hxn A) (isMonomialInCompletion_zpow w _ hw _ hx0 hζM B)

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FiniteSetOfPairs in
theorem ramifiedBoundaryIsMonomialOfFold : RamifiedBoundaryIsMonomialOfFold.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σ' rc hIsRamifiedCase hfold κ N τ d h1 h1' k
  classical
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    S1, -, -, hrange, -, -, hf1⟩ := hIsRamifiedCase
  obtain ⟨S1p, -, hRef, -, -, -, -, -, -, -, hH, -, -, -, hsigS, -, -, -, -, -, hSub, -, -, -, hU2, -, -, -, hsbd, -, -⟩ :=
    hf1 hfold
  have hbdp : ∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (S1p.boundary p w i) := by
    intro i
    have hsM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.sig1 (S1p.boundary p w i)) :=
      isMonomialInCompletion_of_isMonomialInChart σ'.ch d.R.toSubring hw _ hx0 (fun f hf => h1'.1 (mem_adicCompletion_of_mem w _ (mem_of_mem_chart_ambientSubring hf))) h1'.2 (hsbd i)
    by_cases ht : S1p.boundary p w i = rc.w1
    · have hwl : rc.w1log = true := by
        rcases hH.2.2.2.1 with ⟨h, _⟩ | ⟨_, ⟨j, hj⟩ | ⟨j, hj⟩⟩
        · exact h
        · exact absurd (ht.trans hj) (boundary_ne_param S1p i j)
        · exact absurd (ht.trans hj) (boundary_ne_residueCoord S1p i j)
      have hs0 : rc.sig1 (S1p.boundary p w i) ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hsM
      obtain ⟨hu, hui, hu0⟩ := one_add_U_mem_adicCompletion_and_inv_mem σ'.toUniformizationState d h1'
      have heq : S1p.boundary p w i = (1 + σ'.U) * rc.sig1 (S1p.boundary p w i) := by
        have hU := hU2 hwl
        rw [← ht] at hU
        rw [show (σ'.U : Ω) = σ'.toUniformizationState.U from rfl, hU,
          show (1 : Ω) + (S1p.boundary p w i / rc.sig1 (S1p.boundary p w i) - 1) = S1p.boundary p w i / rc.sig1 (S1p.boundary p w i) by ring,
          div_mul_cancel₀ _ hs0]
      rw [heq]
      exact isMonomialInCompletion_unit_mul w _ hw _ hsM hu hu0 hui
    · have hmem := boundary_mem_ambientSubring S1p i
      have hsig : rc.sig1 (S1p.boundary p w i) = S1p.boundary p w i := by
        refine valuationHasSum_unique w (hsigS _ hmem) (valuationHasSum_of_eventually_eq w 1 fun M hM => ?_)
        induction M, hM using Nat.le_induction with
        | base => simp [hH.1 _ (mem_adicCompletion_of_mem w _ hmem)]
        | succ M hM ih =>
          rw [Finset.sum_range_succ, ih, hH.2.2.2.2.1 M hM _ ht (Or.inl ⟨i, rfl⟩), zero_mul, add_zero]
      rw [← hsig]; exact hsM
  obtain ⟨i, hi⟩ : rc.xn k ∈ Set.range (S1.boundary p w) := by rw [hrange.1]; exact ⟨k, rfl⟩
  rw [← hi]
  exact isMonomialInCompletion_of_isMonomialInChart S1p d.R.toSubring hw _ hx0 (fun f hf => h1'.1 (hSub hf)) hbdp
    ⟨((S1.x i : S1.S) : rc.l1), rfl, hRef.1.2.2 i⟩

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FiniteSetOfPairs in
theorem isMonomialInCompletion_of_isExchangeStepFull {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState)
    (h34 : IsExchangeStepFull p w σ σ' rc) {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ)
    (h1' : RefinesStateBoundary d σ'.toUniformizationState) (g : Ω) (hg : IsMonomialInChart p w rc.Sp g) :
    IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g := by
  classical
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  obtain ⟨-, -, hSpR, -, -, -, -, -, -, -, -, -, -, -, hH, hlet⟩ := h34
  obtain ⟨-, -, -, hsigS, -, -, -, -, -, -, hU2, -, -, -, hsbd, -⟩ := hlet
  have hSpD : ∀ f ∈ rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => h1'.1 (hSpR hf)
  refine isMonomialInCompletion_of_isMonomialInChart rc.Sp d.R.toSubring hw _ hx0 hSpD (fun i => ?_) hg
  let gi : rc.Sp.ambientSubring := ⟨rc.Sp.boundary p w i, boundary_mem_ambientSubring rc.Sp i⟩
  have hsM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (rc.sig gi) :=
    isMonomialInCompletion_of_isMonomialInChart σ'.ch d.R.toSubring hw _ hx0 (fun f hf => h1'.1 (mem_adicCompletion_of_mem w _ (mem_of_mem_chart_ambientSubring hf))) h1'.2
      (hsbd gi (Or.inl ⟨i, rfl⟩))
  by_cases ht : rc.Sp.boundary p w i = (rc.wc : Ω)
  · have hwl : rc.wlog = true := by
      rcases hH.2.2.2.1 with ⟨h, _⟩ | ⟨_, ⟨j, hj⟩ | ⟨j, hj⟩⟩
      · exact h
      · exact absurd (ht.trans hj) (boundary_ne_param rc.Sp i j)
      · exact absurd (ht.trans hj) (boundary_ne_residueCoord rc.Sp i j)
    have hgw : gi = rc.wc := Subtype.ext ht
    have hs0 : rc.sig gi ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hsM
    obtain ⟨hu, hui, hu0⟩ := one_add_U_mem_adicCompletion_and_inv_mem σ'.toUniformizationState d h1'
    have heq : rc.Sp.boundary p w i = (1 + σ'.U) * rc.sig gi := by
      have hU := hU2 hwl
      rw [← hgw] at hU
      change σ'.U = rc.Sp.boundary p w i / rc.sig gi - 1 at hU
      rw [show (σ'.U : Ω) = σ'.toUniformizationState.U from rfl, hU,
        show (1 : Ω) + (rc.Sp.boundary p w i / rc.sig gi - 1) = rc.Sp.boundary p w i / rc.sig gi by ring,
        div_mul_cancel₀ _ hs0]
    rw [heq]
    exact isMonomialInCompletion_unit_mul w _ hw _ hsM hu hu0 hui
  · have hsig : rc.sig gi = rc.Sp.boundary p w i := by
      refine valuationHasSum_unique w (hsigS gi) (valuationHasSum_of_eventually_eq w 1 fun M hM => ?_)
      induction M, hM using Nat.le_induction with
      | base => simp [hH.1 _ (mem_adicCompletion_of_mem w _ (boundary_mem_ambientSubring rc.Sp i)), gi]
      | succ M hM ih =>
        rw [Finset.sum_range_succ, ih, hH.2.2.2.2.1 M hM _ ht (Or.inl ⟨i, rfl⟩), zero_mul, add_zero]
    rw [← hsig]; exact hsM

theorem centeredElementIsMonomial : CenteredElementIsMonomial.{u} p := centeredElementIsMonomial_of_ramifiedBoundaryIsMonomialOfFold p (ramifiedBoundaryIsMonomialOfFold p)

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure in
theorem adjoinRootRecordPairsMonomial : AdjoinRootRecordPairsMonomial.{u} p := by
  have hU0 := centeredElementIsMonomial p
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σn σnn rc rcn h32 h34 hj ha κ N τ d βnn h1n h1nn hβ pr hpr
  classical
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have monoSt : ∀ (s : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ), RefinesStateBoundary d s.toUniformizationState → ∀ g, IsMonomialInChart p w s.ch g →
      IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g := fun s hs g hg =>
    isMonomialInCompletion_of_isMonomialInChart s.ch d.R.toSubring hw _ hx0 (fun f hf => hs.1 (mem_adicCompletion_of_mem w _ (mem_of_mem_chart_ambientSubring hf))) hs.2 hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hHD, hFD⟩ := h32
  obtain ⟨j, hj2, hcase⟩ := hpr
  have hD : (hasseDeriv j rc.f).eval rc.a = 0 ∨
      IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ((hasseDeriv j rc.f).eval rc.a) := by
    by_cases h0 : (hasseDeriv j rc.f).eval rc.a = 0
    · exact Or.inl h0
    · exact Or.inr (monoSt σn h1n _ (hHD j hj2 h0))
  have hF' : (derivative rc.f).eval rc.a = 0 ∨
      IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ((derivative rc.f).eval rc.a) :=
    Or.inr (monoSt σn h1n _ hFD)
  rcases hcase with ⟨hk, rfl⟩ | ⟨hk, hl, hhl, rfl⟩
  · refine ⟨?_, hF'⟩
    have hIsRamifiedCase : IsRamifiedStepFull p w σn σnn rcn := by
      rcases h34 with h | h
      · exact h
      · exact absurd (hk.symm.trans h.1) (by decide)
    have hpos : 0 < p ^ rc.j * (j - 1) :=
      Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)
    rcases hU0 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σn σnn rcn hIsRamifiedCase κ N τ d h1n h1nn with h0 | hm
    · left; show _ * _ = 0; rw [h0, zero_pow hpos.ne', zero_mul]
    · rcases hD with h0 | hDm
      · left; show _ * _ = 0; rw [h0, mul_zero]
      · exact Or.inr (isMonomialInCompletion_mul w _ hw _ hx0 (isMonomialInCompletion_pow w _ hw _ hx0 hm _) hDm)
  · refine ⟨?_, hF'⟩
    have h34' : IsExchangeStepFull p w σn σnn rcn := by
      rcases h34 with h | h
      · exact absurd (hk.symm.trans h.1) (by decide)
      · exact h
    have h34'' := h34'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hbS, -⟩, -, hlet⟩ := h34'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hl', hhl', hsig⟩⟩ := hlet
    have : hl' = hl := Subtype.ext (hhl'.trans hhl.symm)
    subst this
    rcases hD with h0 | hDm
    · left; show _ * _ = 0; rw [h0, mul_zero]
    · exact Or.inr (isMonomialInCompletion_mul w _ hw _ hx0 (isMonomialInCompletion_pow w _ hw _ hx0 (isMonomialInCompletion_mul w _ hw _ hx0
        (isMonomialInCompletion_mul w _ hw _ hx0 (isMonomialInCompletion_pow w _ hw _ hx0 (isMonomialInCompletion_of_isExchangeStepFull p σn σnn rcn h34'' d h1nn _ hbS) _) (monoSt σnn h1nn _ hsig)) hβ) _) hDm)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
