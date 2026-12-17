import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.MonomialsOfPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.SncAtPoints
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.isSncMonomial_of_isUnit {R : Type u} [CommRing R] [IsRegularLocalRing R] (t : R) (ht : IsUnit t) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.IsSncMonomial R t := by
  classical
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal R))
  have hr : Set.range (Fin.elim0 : Fin 0 → R) ∪ Set.range (fun i : Fin s.card => (s.equivFin.symm i : R)) =
      (s : Set R) := by
    ext x
    simp only [Set.mem_union, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro (⟨i, _⟩ | ⟨i, rfl⟩)
      · exact i.elim0
      · exact (s.equivFin.symm i).2
    · intro hx
      exact Or.inr ⟨s.equivFin ⟨x, hx⟩, by simp⟩
  refine ⟨inferInstance, 0, s.card, Fin.elim0, fun i => (s.equivFin.symm i : R), Fin.elim0, ht.unit,
    ?_, ?_, fun i => i.elim0, ?_⟩
  · rw [hr]; exact hspan.symm
  · rw [zero_add, hcard]; exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.isSncMonomial_of_regularSystemOfParameters {R : Type u} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hspan : maximalIdeal R = Ideal.span (Set.range z)) (hdim : ringKrullDim R = (m : WithBot ℕ∞))
    (S : Finset (Fin m)) (hz : ∀ i ∈ S, Prime (z i)) (t : R)
    (hrad : ∀ P : Ideal R, P.IsPrime → t ∈ P → ∃ i ∈ S, z i ∈ P) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.IsSncMonomial R t := by
  classical
  haveI : IsDomain R := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain R
  obtain ⟨a, v, ht, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.exists_monomial_of_radical_primes z S hz t hrad
  let eA := Fintype.equivFin {i : Fin m // 1 ≤ a i}
  let eB := Fintype.equivFin {i : Fin m // ¬ 1 ≤ a i}
  refine ⟨inferInstance, Fintype.card {i : Fin m // 1 ≤ a i}, Fintype.card {i : Fin m // ¬ 1 ≤ a i},
    fun k => z (eA.symm k), fun k => z (eB.symm k), fun k => a (eA.symm k), v, ?_, ?_,
    fun k => (eA.symm k).2, ?_⟩
  · rw [hspan]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : 1 ≤ a i
      · exact Or.inl ⟨eA ⟨i, h⟩, by simp⟩
      · exact Or.inr ⟨eB ⟨i, h⟩, by simp⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  · have hc : Fintype.card {i : Fin m // 1 ≤ a i} + Fintype.card {i : Fin m // ¬ 1 ≤ a i} = m := by
      rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _), Fintype.card_fin]
    rw [hdim, hc]
  · rw [ht]
    congr 1
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => 1 ≤ a i) (fun i => z i ^ a i)]
    have h1 : ∏ i : {i : Fin m // ¬ 1 ≤ a i}, z i ^ a i = 1 := by
      refine Finset.prod_eq_one (fun i _ => ?_)
      have : a i = 0 := by have := i.2; omega
      rw [this, pow_zero]
    rw [h1, mul_one]
    exact (Fintype.prod_equiv eA.symm (fun k => z (eA.symm k) ^ a (eA.symm k))
      (fun i => z i ^ a i) (fun k => rfl)).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.chartSncAtPoints_of_chartNormalCrossingsAtPoints {p : ℕ} [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartNormalCrossingsAtPoints.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.ChartSncAtPoints.{u} p := by
  intro hR Tr κ δ E X hX z
  have hX' := hX
  obtain ⟨hRules, -, ⟨hD, -⟩, -⟩ := hX'
  obtain ⟨-, hκ, hr0, hExpo, hUp, -, -, -, -, -, -, -, -⟩ := hD
  haveI := (hR Tr hRules κ X.D.Er X.D.U hκ hr0 hExpo hUp).2.1 z
  rcases hG hR Tr κ δ E X hX z with hu | ⟨m, x, S, hspan, hdim, hpr, hrad⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.isSncMonomial_of_isUnit _ hu
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.isSncMonomial_of_regularSystemOfParameters x hspan hdim S hpr _ hrad

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.SncAtPoints
