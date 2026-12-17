import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrders
import Desingularization.SemistableReduction.LogChartAlgebra.RelabelIndex
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def orderLattice (π : Desingularization.LogRegularModels.IdealSheaf k K) (S : Set (Subalgebra k K)) (M : Set K) : AddSubgroup (S → ℤ) :=
  AddSubgroup.closure ((fun m (ξ : S) => ord π ξ.1 m) '' M)

theorem monomialLattice_eq_orderLattice (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : monomialLattice V π R = orderLattice π (components V π R) (Desingularization.LogRegularModels.monomials π R) := rfl

theorem orderLattice_index_dvd_of_ord_eq (π : Desingularization.LogRegularModels.IdealSheaf k K) : ∀ (S S' : Set (Subalgebra k K)) (_ : S = S') (M M' : Set K),
    (∀ m ∈ M', ∃ m₀ ∈ M, ∀ ξ ∈ S, ord π ξ m = ord π ξ m₀) → (orderLattice π S M).index ∣ (orderLattice π S' M').index := by
  intro S S' h M M' hM
  subst h
  apply AddSubgroup.index_dvd_of_le
  rw [orderLattice, AddSubgroup.closure_le]
  rintro x ⟨m, hm, rfl⟩
  obtain ⟨m₀, hm₀, he⟩ := hM m hm
  apply AddSubgroup.subset_closure
  exact ⟨m₀, hm₀, funext fun ξ => (he ξ.1 ξ.2).symm⟩

theorem orderLattice_index_congr (π : Desingularization.LogRegularModels.IdealSheaf k K) : ∀ (S S' : Set (Subalgebra k K)) (_ : S = S') (M : Set K),
    (orderLattice π S M).index = (orderLattice π S' M).index ∧ ((orderLattice π S M).FiniteIndex ↔ (orderLattice π S' M).FiniteIndex) := by
  intro S S' h M
  subst h
  exact ⟨rfl, Iff.rfl⟩

noncomputable def extendWeightsByZero {V W : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η R : Subalgebra k K} (w : components V π η → ℚ)
    (j : components W π R) : ℚ := by
  classical
  exact if h : j.1 ∈ components V π η then w ⟨j.1, h⟩ else 0

theorem weightedOrderSum_eq_sum_extendWeightsByZero {V W : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} {η R : Subalgebra k K} (hsub : components V π η ⊆ components W π R)
    [Fintype (components W π R)] (w : components V π η → ℚ) (m : K) :
    weightedOrderSum V π η w m = ∑ j : components W π R, extendWeightsByZero w j * (ord π j.1 m : ℚ) := by
  classical
  let F : Subalgebra k K → ℚ := fun ξ => (if h : ξ ∈ components V π η then w ⟨ξ, h⟩ else 0) * (ord π ξ m : ℚ)
  have e1 : weightedOrderSum V π η w m = ∑ᶠ ξ : components V π η, F ξ := by
    unfold weightedOrderSum
    apply finsum_congr
    intro ξ
    simp [F, ξ.2]
  rw [e1, finsum_set_coe_eq_finsum_mem]
  rw [finsum_mem_inter_support_eq' F (components V π η) (components W π R) ?_]
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro j _
    simp [F, extendWeightsByZero]
  · intro x hx
    constructor
    · intro h
      exact hsub h
    · intro _
      by_contra hn
      exact hx (by simp [F, hn])

section
variable {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}

theorem exists_stratum_le_components_eq_index_dvd (hL : LocalToricStructure k) (hI : CoherentIdealProperties k) {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V) {R : Subalgebra k K}
    (hR : R ∈ V) : ∃ η ∈ strata V (Desingularization.LogRegularModels.pullback X π₀), R ≤ η ∧ components V (Desingularization.LogRegularModels.pullback X π₀) η = components V (Desingularization.LogRegularModels.pullback X π₀) R ∧
      (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R).index ∣ (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) η).index := by
  obtain ⟨η, hη, hRη, hst, -, hc⟩ := hL.face K X π₀ V hG R hR 1 (one_mem_mono hI hG hR)
  have hcomps : components V (Desingularization.LogRegularModels.pullback X π₀) η = components V (Desingularization.LogRegularModels.pullback X π₀) R := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, hRη.trans h2, h3⟩
    · intro hξ
      refine ⟨hξ.1, ?_, hξ.2.2⟩
      exact (hc ξ hξ).2 (ord_one hL (isPoint_of_mem hG.2.2.1 hξ.1) hξ.2.2 (one_mem_mono hI hG hξ.1))
  refine ⟨η, ⟨hη, hst⟩, hRη, hcomps, ?_⟩
  rw [monomialLattice_eq_orderLattice, monomialLattice_eq_orderLattice]
  refine orderLattice_index_dvd_of_ord_eq _ _ _ hcomps.symm _ _ ?_
  intro m hm
  obtain ⟨m₀, hm₀, hu⟩ := (hL.gen K X π₀ V hG R hR η hη hRη).2 m hm
  refine ⟨m₀, hm₀, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) η := hcomps ▸ hξ
  exact ord_eq_of_isUnit_div hL (isPoint_of_mem hG.2.2.1 hξ'.1) hξ'.2.2 hm₀.2.1 (isUnitIn_of_le hξ'.2.1 hu)

theorem strata_finite (hL : LocalToricStructure k) {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V) : (strata V (Desingularization.LogRegularModels.pullback X π₀)).Finite :=
  hL.strata K X π₀ V hG

theorem index_monomialLattice_le_maxMultiplicity (hL : LocalToricStructure k) {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V) {R : Subalgebra k K}
    (hR : R ∈ strata V (Desingularization.LogRegularModels.pullback X π₀)) : (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R).index ≤ maxMultiplicity V (Desingularization.LogRegularModels.pullback X π₀) :=
  le_csSup ((strata_finite hL hG).image _).bddAbove ⟨R, hR, rfl⟩

theorem exists_stratum_index_eq_maxMultiplicity (hL : LocalToricStructure k) {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V) (hne : (strata V (Desingularization.LogRegularModels.pullback X π₀)).Nonempty) :
    ∃ R ∈ strata V (Desingularization.LogRegularModels.pullback X π₀), (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R).index = maxMultiplicity V (Desingularization.LogRegularModels.pullback X π₀) := by
  have h := Nat.sSup_mem (hne.image (fun R => (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R).index)) ((strata_finite hL hG).image _).bddAbove
  obtain ⟨R, hR, he⟩ := h
  exact ⟨R, hR, he⟩
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices
