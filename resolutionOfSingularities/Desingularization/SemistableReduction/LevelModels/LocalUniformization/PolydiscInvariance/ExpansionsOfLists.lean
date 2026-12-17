import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def invariantSet (P : List (LocalPresentation vk K)) : Set K := {f | ∀ p ∈ P, p.τ f = C f}

def coeffVectors {ι : Type*} (W : Set (List (LocalPresentation vk K))) (x : ι → K) : Set (ι → K) :=
  {g | ∃ l ∈ W, ∃ d : (expansionOfList l).σ →₀ ℕ, g = fun i => coeff d ((expansionOfList l).τ (x i))}

theorem expansionOfList_cons_expansion (p : LocalPresentation vk K) (l : List (LocalPresentation vk K)) :
    (expansionOfList (p :: l)).τ = composeExpansions p.τ (expansionOfList l).τ := rfl

theorem coeff_expansion_coeff_eq_coeff_cons (p : LocalPresentation vk K) (l : List (LocalPresentation vk K)) (f : K) (e : Fin p.N →₀ ℕ)
    (d : (expansionOfList l).σ →₀ ℕ) :
    coeff e (p.τ (coeff d ((expansionOfList l).τ f))) =
      coeff ((Finsupp.sumFinsuppEquivProdFinsupp).symm (e, d)) ((expansionOfList (p :: l)).τ f) := by
  rw [expansionOfList_cons_expansion, coeff_apply (composeExpansions p.τ (expansionOfList l).τ f)]
  simp only [composeExpansions, Equiv.apply_symm_apply]

theorem sumFinsuppEquivProdFinsupp_zero {α β : Type} :
    Finsupp.sumFinsuppEquivProdFinsupp (0 : (α ⊕ β) →₀ ℕ) = (0, 0) := by
  ext a <;> simp

theorem constantCoeff_expansionOfList (l : List (LocalPresentation vk K)) (f : K) : constantCoeff ((expansionOfList l).τ f) = f := by
  induction l generalizing f with
  | nil => show constantCoeff (C f : MvPowerSeries Empty K) = f; simp
  | cons p l ih =>
    show constantCoeff (composeExpansions p.τ (expansionOfList l).τ f) = f
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_apply]
    simp only [composeExpansions, sumFinsuppEquivProdFinsupp_zero]
    rw [coeff_zero_eq_constantCoeff_apply, p.id0, coeff_zero_eq_constantCoeff_apply, ih]

theorem expansionOfList_apply_of_mem_invariantSet (P : List (LocalPresentation vk K)) (l : List (LocalPresentation vk K)) (hl : ∀ p ∈ l, p ∈ P) (f : K)
    (hf : f ∈ invariantSet P) : (expansionOfList l).τ f = C f := by
  classical
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h1 : p.τ f = C f := hf p (hl p (by simp))
    have h2 : (expansionOfList l).τ f = C f := ih (fun q hq => hl q (by simp [hq]))
    show composeExpansions p.τ (expansionOfList l).τ f = C f
    ext D
    have key : D = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp D).1 = 0 ∧
        (Finsupp.sumFinsuppEquivProdFinsupp D).2 = 0 := by
      constructor
      · rintro rfl; rw [sumFinsuppEquivProdFinsupp_zero]; exact ⟨rfl, rfl⟩
      · rintro ⟨ha, hb⟩
        apply Finsupp.sumFinsuppEquivProdFinsupp.injective
        rw [sumFinsuppEquivProdFinsupp_zero]; exact Prod.ext ha hb
    rw [coeff_C]
    show coeff _ (p.τ (coeff _ ((expansionOfList l).τ f))) = _
    rw [h2, coeff_C]
    by_cases hb : (Finsupp.sumFinsuppEquivProdFinsupp D).2 = 0
    · rw [if_pos hb, h1, coeff_C]
      by_cases ha : (Finsupp.sumFinsuppEquivProdFinsupp D).1 = 0
      · rw [if_pos ha, if_pos (key.2 ⟨ha, hb⟩)]
      · rw [if_neg ha, if_neg (fun h => ha (key.1 h).1)]
    · rw [if_neg hb, map_zero, map_zero, if_neg (fun h => hb (key.1 h).2)]

theorem single_one_mem_span_union {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Set (ι → K)) (S : ι → Prop)
    (hmin : ∀ c : ι → K, (∀ i, ¬ S i → c i = 0) → (∀ g ∈ G, ∑ i, c i * g i = 0) → c = 0) (j : ι) :
    Pi.single j 1 ∈ Submodule.span K (G ∪ {u | ∃ i, ¬ S i ∧ u = Pi.single i 1}) := by
  by_contra hj
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have hval : ∀ u : ι → K, f u = ∑ i, u i * f (Pi.single i 1) := by
    intro u
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum]; congr 1; ext i
    rw [show Pi.single i (u i) = u i • (Pi.single i 1 : ι → K) by ext j; simp [Pi.single_apply]]
    rw [map_smul, smul_eq_mul]
  have hz : ∀ u ∈ Submodule.span K (G ∪ {u | ∃ i, ¬ S i ∧ u = Pi.single i 1}), f u = 0 := by
    intro u hu
    have : f u ∈ (Submodule.span K (G ∪ {u | ∃ i, ¬ S i ∧ u = Pi.single i 1})).map f :=
      Submodule.mem_map_of_mem hu
    rw [hf'] at this; simpa using this
  have := hmin (fun i => f (Pi.single i 1))
    (fun i hi => hz _ (Submodule.subset_span (Or.inr ⟨i, hi, rfl⟩)))
    (fun g hg => by
      rw [show (∑ i, f (Pi.single i 1) * g i) = f g by
        rw [hval g]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
      exact hz _ (Submodule.subset_span (Or.inl hg)))
  exact hf (by simpa using congrFun this j)

theorem eq_zero_of_sum_mul_coeffVectors_eq_zero {ι : Type*} [Fintype ι] (P : List (LocalPresentation vk K)) (W : Set (List (LocalPresentation vk K)))
    (hW : ∀ p ∈ P, ∀ l ∈ W, p :: l ∈ W) {l₁ : List (LocalPresentation vk K)} (hl₁ : l₁ ∈ W) (x : ι → K)
    (hind : ∀ c : ι → K, (∀ i, c i ∈ invariantSet P) → ∑ i, c i * x i = 0 → c = 0) :
    ∀ c : ι → K, (∀ g ∈ coeffVectors W x, ∑ i, c i * g i = 0) → c = 0 := by
  classical
  intro c hc
  by_contra hc0
  let Vp : (ι → K) → Prop := fun c => (∀ g ∈ coeffVectors W x, ∑ i, c i * g i = 0) ∧ c ≠ 0
  have hex : ∃ n, ∃ c, Vp c ∧ (Finset.univ.filter fun i => c i ≠ 0).card = n :=
    ⟨_, c, ⟨hc, hc0⟩, rfl⟩
  obtain ⟨c1, ⟨hc1, hc10⟩, hn⟩ := Nat.find_spec hex
  have hmin' : ∀ c', Vp c' → Nat.find hex ≤ (Finset.univ.filter fun i => c' i ≠ 0).card :=
    fun c' h => Nat.find_min' hex ⟨c', h, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, c1 i0 ≠ 0 := by
    by_contra h; push Not at h; exact hc10 (funext h)
  set c2 : ι → K := fun i => (c1 i0)⁻¹ * c1 i with hc2def
  have hc2i0 : c2 i0 = 1 := by simp [c2, hi0]
  have hc2z : ∀ i, c2 i = 0 ↔ c1 i = 0 := fun i => by simp [c2, hi0]
  have hc2 : ∀ g ∈ coeffVectors W x, ∑ i, c2 i * g i = 0 := by
    intro g hg
    simp only [c2, mul_assoc, ← Finset.mul_sum, hc1 g hg, mul_zero]
  let S : ι → Prop := fun i => c2 i ≠ 0 ∧ i ≠ i0
  have hmin : ∀ c' : ι → K, (∀ i, ¬ S i → c' i = 0) → (∀ g ∈ coeffVectors W x, ∑ i, c' i * g i = 0) →
      c' = 0 := by
    intro c' hS hg
    by_contra h
    have h1 := hmin' c' ⟨hg, h⟩
    rw [← hn] at h1
    have hsub : (Finset.univ.filter fun i => c' i ≠ 0) ⊂ (Finset.univ.filter fun i => c1 i ≠ 0) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i0, by simp [hi0], ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        exact hS i0 (fun h => h.2 rfl)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra h1i
        exact hi (hS i (fun h => h.1 ((hc2z i).2 h1i)))
    exact absurd (Finset.card_lt_card hsub) (not_lt.2 h1)
  have hfix : ∀ j, c2 j ∈ invariantSet P := by
    intro j p hp
    let T : Submodule K (ι → K) :=
      { carrier := {u | ∑ i, (p.τ (c2 i) - C (c2 i)) * p.τ (u i) = 0}
        add_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at *
          rw [ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := by
          intro a b hb
          simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul] at *
          simp only [mul_left_comm _ (p.τ a), ← Finset.mul_sum, hb, mul_zero] }
    have hT : ∀ u ∈ T, ∀ j, u = Pi.single j 1 → p.τ (c2 j) - C (c2 j) = 0 := by
      intro u hu j hj
      have hu' : ∑ i, (p.τ (c2 i) - C (c2 i)) * p.τ (u i) = 0 := hu
      rw [hj, Finset.sum_eq_single j] at hu'
      · simpa using hu'
      · intro i _ hij; simp [hij]
      · simp
    have hle : Submodule.span K (coeffVectors W x ∪ {u | ∃ i, ¬ S i ∧ u = Pi.single i 1}) ≤ T := by
      rw [Submodule.span_le]
      rintro u (hu | ⟨i, hi, rfl⟩)
      · obtain ⟨l, hl, d, rfl⟩ := hu
        show ∑ i, (p.τ (c2 i) - C (c2 i)) * p.τ (coeff d ((expansionOfList l).τ (x i))) = 0
        simp only [sub_mul, Finset.sum_sub_distrib]
        have e1 : ∑ i, p.τ (c2 i) * p.τ (coeff d ((expansionOfList l).τ (x i))) = 0 := by
          simp only [← map_mul, ← map_sum]
          rw [hc2 _ ⟨l, hl, d, rfl⟩, map_zero]
        have e2 : ∑ i, C (c2 i) * p.τ (coeff d ((expansionOfList l).τ (x i))) = 0 := by
          ext e
          simp only [map_sum, coeff_C_mul, coeff_expansion_coeff_eq_coeff_cons, map_zero]
          exact hc2 _ ⟨p :: l, hW p hp l hl, _, rfl⟩
        rw [e1, e2, sub_zero]
      · show ∑ j, (p.τ (c2 j) - C (c2 j)) * p.τ ((Pi.single i 1 : ι → K) j) = 0
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, map_one, mul_one]
          by_cases h0 : c2 i = 0
          · rw [h0, map_zero, map_zero, sub_zero]
          · have : i = i0 := by by_contra h'; exact hi ⟨h0, h'⟩
            subst this; rw [hc2i0, map_one, map_one, sub_self]
        · intro b _ hb; simp [Pi.single_apply, hb]
        · simp
    exact sub_eq_zero.1 (hT _ (hle (single_one_mem_span_union _ S hmin j)) j rfl)
  have hx : ∑ i, c2 i * x i = 0 := by
    have := hc2 _ ⟨l₁, hl₁, 0, rfl⟩
    simpa [coeff_zero_eq_constantCoeff_apply, constantCoeff_expansionOfList] using this
  have := congrFun (hind c2 hfix hx) i0
  rw [hc2i0] at this; exact one_ne_zero this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis
