import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonSimplicialStratumRemoval
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarSubdivisionMultiplicity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogResolutionOfToricResolution
import Desingularization.CommutativeAlgebra.NonzeroBoxPoint
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncMonomialPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricResolutionPrincipalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)
universe u

namespace SimplicialStrata
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {mt : ℕ} {τ : Fin mt → k}

section
variable {π : IdealSheaf k K} {ξ : Subalgebra k K}

theorem ord_isUnitIn_mul (hL : LocalToricStructure k τ) (hp : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {u : K} (hu : IsUnitIn ξ u) (x : K) :
    ord π ξ (u * x) = ord π ξ x := (hL.ordF K π ξ hp hc).2 u hu x

theorem ord_div (hL : LocalToricStructure k τ) (hp : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ∈ boundaryMonoid π ξ)
    (hm' : m' ∈ boundaryMonoid π ξ) : ord π ξ (m / m') = ord π ξ m - ord π ξ m' :=
  ((hL.ordF K π ξ hp hc).1 m hm m' hm').2.1

theorem ord_nonneg (hL : LocalToricStructure k τ) (hp : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ) :
    0 ≤ ord π ξ m := ((hL.ordF K π ξ hp hc).1 m hm m hm).2.2.1

theorem ord_eq_zero_iff_isUnitIn (hL : LocalToricStructure k τ) (hp : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m : K} (hm : m ∈ boundaryMonoid π ξ) :
    ord π ξ m = 0 ↔ IsUnitIn ξ m := ((hL.ordF K π ξ hp hc).1 m hm m hm).2.2.2

theorem ord_eq_of_isUnitIn_div (hL : LocalToricStructure k τ) (hp : IsChartPoint ξ) (hc : IsBoundaryComponent π ξ) {m m' : K} (hm : m ≠ 0)
    (hu : IsUnitIn ξ (m' / m)) : ord π ξ m' = ord π ξ m := by
  have : m' = m' / m * m := by field_simp
  rw [this, ord_isUnitIn_mul hL hp hc hu]
end

theorem two_le_ncard_components_of_not_isSimplicial (hL : LocalToricStructure k τ) {X V : PointSpace k K} {π₀ : IdealSheaf k K} (hG : IsGoodLogSetting X π₀ V)
    (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {η : Subalgebra k K}
    (hηV : η ∈ V) (hns : ¬ IsSimplicial V (pullback X π₀) η) : 2 ≤ (components V (pullback X π₀) η).ncard := by
  by_contra h
  have hfin := hL.fin K X π₀ V hG hτ η hηV
  have : Finite (components V (pullback X π₀) η) := hfin.to_subtype
  have hs : (components V (pullback X π₀) η).Subsingleton := (Set.ncard_le_one_iff_subsingleton).1 (by omega)
  have : Subsingleton (components V (pullback X π₀) η) := hs.coe_sort
  exact hns (finiteIndex_of_subsingleton _ (fun ξ => hL.prim K X π₀ V hG hτ η hηV ξ))

theorem exists_int_eq_weightedOrderSum (hL : LocalToricStructure k τ) {X V : PointSpace k K} {π₀ : IdealSheaf k K} (hG : IsGoodLogSetting X π₀ V)
    (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {η : Subalgebra k K}
    (hηV : η ∈ V) (m : K) : ∃ z : ℤ, weightedOrderSum V (pullback X π₀) η (fun _ => 1) m = z := by
  have hfin := hL.fin K X π₀ V hG hτ η hηV
  letI := hfin.fintype
  refine ⟨∑ ξ : components V (pullback X π₀) η, ord (pullback X π₀) ξ.1 m, ?_⟩
  rw [weightedOrderSum, finsum_eq_sum_of_fintype]; push_cast; simp

end SimplicialStrata

namespace MonomialLatticeIndex
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {mt : ℕ} {τ : Fin mt → k}

section
variable (hL : LocalToricStructure k τ) {π : IdealSheaf k K} {ξ : Subalgebra k K} (hP : IsChartPoint ξ) (hC : IsBoundaryComponent π ξ)
include hL hP hC

theorem ord_isUnitIn_mul {u : K} (hu : IsUnitIn ξ u) (x : K) : ord π ξ (u * x) = ord π ξ x :=
  (hL.ordF K π ξ hP hC).2 u hu x

theorem ord_div {m m' : K} (hm : m ∈ boundaryMonoid π ξ) (hm' : m' ∈ boundaryMonoid π ξ) :
    ord π ξ (m / m') = ord π ξ m - ord π ξ m' :=
  ((hL.ordF K π ξ hP hC).1 m hm m' hm').2.1

theorem ord_mul {m m' : K} (hm : m ∈ boundaryMonoid π ξ) (hm' : m' ∈ boundaryMonoid π ξ) :
    ord π ξ (m * m') = ord π ξ m + ord π ξ m' :=
  ((hL.ordF K π ξ hP hC).1 m hm m' hm').1

theorem ord_one (h1 : (1 : K) ∈ boundaryMonoid π ξ) : ord π ξ 1 = 0 :=
  ((hL.ordF K π ξ hP hC).1 1 h1 1 h1).2.2.2.2 ⟨ξ.one_mem, one_ne_zero, by simpa using ξ.one_mem⟩

theorem ord_nonneg {m : K} (hm : m ∈ boundaryMonoid π ξ) : 0 ≤ ord π ξ m :=
  ((hL.ordF K π ξ hP hC).1 m hm m hm).2.2.1

theorem ord_eq_zero_iff_isUnitIn {m : K} (hm : m ∈ boundaryMonoid π ξ) : ord π ξ m = 0 ↔ IsUnitIn ξ m :=
  ((hL.ordF K π ξ hP hC).1 m hm m hm).2.2.2

theorem ord_eq_of_isUnitIn_div {a b : K} (hb : b ≠ 0) (h : IsUnitIn ξ (a / b)) : ord π ξ a = ord π ξ b := by
  have := ord_isUnitIn_mul hL hP hC h b
  rwa [div_mul_cancel₀ a hb] at this
end

section
variable {X : PointSpace k K} {π₀ : IdealSheaf k K}

theorem exists_mem_strata_le_components_eq_index_dvd (hL : LocalToricStructure k τ) (hI : IdealSheafProperties k) {V : PointSpace k K} (hG : IsGoodLogSetting X π₀ V)
    (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {R : Subalgebra k K}
    (hR : R ∈ V) : ∃ η ∈ strata V (pullback X π₀), R ≤ η ∧ components V (pullback X π₀) η = components V (pullback X π₀) R ∧
      (monomialLattice V (pullback X π₀) R).index ∣ (monomialLattice V (pullback X π₀) η).index := by
  obtain ⟨η, hη, hRη, hst, -, hc⟩ := hL.face K X π₀ V hG hτ R hR 1 (one_mem_boundaryMonoid hI hG hR)
  have hcomps : components V (pullback X π₀) η = components V (pullback X π₀) R := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, hRη.trans h2, h3⟩
    · intro hξ
      refine ⟨hξ.1, ?_, hξ.2.2⟩
      exact (hc ξ hξ).2 (ord_one hL (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice.isChartPoint_of_mem hG.2.2.1 hξ.1) hξ.2.2 (one_mem_boundaryMonoid hI hG hξ.1))
  refine ⟨η, ⟨hη, hst⟩, hRη, hcomps, ?_⟩
  rw [monomialLattice_eq_orderLattice, monomialLattice_eq_orderLattice]
  refine index_orderLattice_dvd _ _ _ hcomps.symm _ _ ?_
  intro m hm
  obtain ⟨m₀, hm₀, hu⟩ := (hL.gen K X π₀ V hG hτ R hR η hη hRη).2 m hm
  refine ⟨m₀, hm₀, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ components V (pullback X π₀) η := hcomps ▸ hξ
  exact ord_eq_of_isUnitIn_div hL (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice.isChartPoint_of_mem hG.2.2.1 hξ'.1) hξ'.2.2 hm₀.2.1 (isUnitIn_mono hξ'.2.1 hu)

theorem strata_finite (hL : LocalToricStructure k τ) {V : PointSpace k K} (hG : IsGoodLogSetting X π₀ V)
    (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) : (strata V (pullback X π₀)).Finite :=
  hL.strata K X π₀ V hG hτ

theorem index_monomialLattice_le_maxMultiplicity (hL : LocalToricStructure k τ) {V : PointSpace k K} (hG : IsGoodLogSetting X π₀ V)
    (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {R : Subalgebra k K}
    (hR : R ∈ strata V (pullback X π₀)) : (monomialLattice V (pullback X π₀) R).index ≤ maxMultiplicity V (pullback X π₀) :=
  le_csSup ((strata_finite hL hG hτ).image _).bddAbove ⟨R, hR, rfl⟩

theorem exists_mem_strata_index_eq_maxMultiplicity (hL : LocalToricStructure k τ) {V : PointSpace k K} (hG : IsGoodLogSetting X π₀ V)
    (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) (hne : (strata V (pullback X π₀)).Nonempty) :
    ∃ R ∈ strata V (pullback X π₀), (monomialLattice V (pullback X π₀) R).index = maxMultiplicity V (pullback X π₀) := by
  have := Nat.sSup_mem (hne.image (fun R => (monomialLattice V (pullback X π₀) R).index)) ((strata_finite hL hG hτ).image _).bddAbove
  obtain ⟨R, hR, he⟩ := this
  exact ⟨R, hR, he⟩
end

end MonomialLatticeIndex

namespace ToricResolutionByLogBlowups
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {mt : ℕ} {τ : Fin mt → k}

theorem ord_one (hL : LocalToricStructure k τ) {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀)
    {ξ : Subalgebra k K} (hξ : IsChartPoint ξ) (hc : IsBoundaryComponent (pullback X π₀) ξ) : ord (pullback X π₀) ξ 1 = 0 := by
  have h1 := one_mem_boundaryMonoid_pullback hX hπ ξ
  exact (((hL.ordF K (pullback X π₀) ξ hξ hc).1 1 h1 1 h1).2.2.2).mpr
    ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩

theorem isSimplicial_of_forall_strata_isSimplicial (hL : LocalToricStructure k τ) {X : PointSpace k K} {π₀ : IdealSheaf k K} {V : PointSpace k K} (hG : IsGoodLogSetting X π₀ V)
    (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R)
    (hs : ∀ η ∈ strata V (pullback X π₀), IsSimplicial V (pullback X π₀) η) {R : Subalgebra k K} (hR : R ∈ V) :
    IsSimplicial V (pullback X π₀) R := by
  have hX : IsNormalVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalVariety V := hG.2.2.1
  obtain ⟨η, hηV, hRη, hηs, -, hcomp⟩ := hL.face K X π₀ V hG hτ R hR 1 (one_mem_boundaryMonoid_pullback hX hπ R)
  have hc : components V (pullback X π₀) η = components V (pullback X π₀) R := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, le_trans hRη h2, h3⟩
    · intro hξ
      exact ⟨hξ.1, (hcomp ξ hξ).mpr (ord_one hL hX hπ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.isChartPoint_of_mem hV hξ.1) hξ.2.2), hξ.2.2⟩
  have hS : IsSimplicial V (pullback X π₀) η := hs η ⟨hηV, hηs⟩
  unfold IsSimplicial at hS ⊢
  rw [monomialLattice_eq_orderLatticeOfComponents] at hS ⊢
  rw [hc] at hS
  have := hS
  refine AddSubgroup.finiteIndex_of_le (H := orderLatticeOfComponents (pullback X π₀) (components V (pullback X π₀) R) (boundaryMonoid (pullback X π₀) η)) (orderLatticeOfComponents_le_of_ord_eq ?_)
  intro m' hm'
  obtain ⟨m, hm, hu⟩ := (hL.gen K X π₀ V hG hτ R hR η hηV hRη).2 m' hm'
  refine ⟨m, hm, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ components V (pullback X π₀) η := by rw [hc]; exact hξ
  have hη : η ≤ ξ := hξ'.2.1
  have hu' : IsUnitIn ξ (m' / m) := ⟨hη hu.1, hu.2.1, hη hu.2.2⟩
  have hm0 : m ≠ 0 := hm.2.1
  have := (hL.ordF K (pullback X π₀) ξ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.isChartPoint_of_mem hV hξ.1) hξ.2.2).2 (m' / m) hu' m
  rwa [div_mul_cancel₀ m' hm0] at this

theorem exists_isLogBlowup_minNonSimplicialStrata_eq_empty (hL : LocalToricStructure k τ) (hP1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ExistsBlowupShrinkingNonSimplicialStrata k τ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodLogSetting k τ) (hN : NormalizedBlowupProperties k)
    (hB : ChartAxioms k) {X : PointSpace k K} {π₀ : IdealSheaf k K} (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) :
    ∀ n : ℕ, ∀ V : PointSpace k K, (minNonSimplicialStrata V (pullback X π₀)).ncard = n → IsGoodLogSetting X π₀ V →
      ∃ V₁, IsLogBlowup (pullback X π₀) V V₁ ∧ IsGoodLogSetting X π₀ V₁ ∧ minNonSimplicialStrata V₁ (pullback X π₀) = ∅ ∧
        ∀ R ∈ V, IsSncAt (pullback X π₀) R → R ∈ V₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hn hG
  have hX : IsNormalVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalVariety V := hG.2.2.1
  by_cases h0 : (minNonSimplicialStrata V (pullback X π₀)).Nonempty
  · obtain ⟨J, hJ, hJm, hG', hlt, hsnc⟩ := hP1 K X π₀ V hG hτ h0
    have hfin : (minNonSimplicialStrata V (pullback X π₀)).Finite := (hL.strata K X π₀ V hG hτ).subset (fun η h => h.1)
    have hlt' : (minNonSimplicialStrata (normalizedBlowup V J) (pullback X π₀)).ncard < n := hn ▸ Set.ncard_lt_ncard hlt hfin
    obtain ⟨V₁, hb, hG₁, he, hs⟩ := ih _ hlt' (normalizedBlowup V J) rfl hG'
    refine ⟨V₁, hC K X π₀ V (normalizedBlowup V J) V₁ hG hτ ⟨J, hJ, hJm, rfl⟩ hb, hG₁, he, fun R hR hsR => hs R ?_ hsR⟩
    exact mem_normalizedBlowup_of_one_mem hN hV hJ hR (hsnc R hR hsR)
  · exact ⟨V, isLogBlowup_refl hN hB hX hπ hV, hG, Set.not_nonempty_iff_eq_empty.mp h0, fun R hR _ => hR⟩

theorem exists_isLogBlowup_isSncAt_of_isSimplicial (hP2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ExistsBlowupDecreasingMultiplicityMeasure k τ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodLogSetting k τ) (hN : NormalizedBlowupProperties k) (hB : ChartAxioms k)
    {X : PointSpace k K} {π₀ : IdealSheaf k K} (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) :
    ∀ a : ℕ ×ₗ ℕ, ∀ V : PointSpace k K, multiplicityMeasure V (pullback X π₀) = a → IsGoodLogSetting X π₀ V →
      (∀ R ∈ V, IsSimplicial V (pullback X π₀) R) →
      ∃ V', IsLogBlowup (pullback X π₀) V V' ∧ (∀ R ∈ V', IsSncAt (pullback X π₀) R) ∧
        ∀ R ∈ V, IsSncAt (pullback X π₀) R → R ∈ V' := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  intro V ha hG hS
  have hX : IsNormalVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalVariety V := hG.2.2.1
  by_cases h : ∃ R ∈ V, ¬ IsSncAt (pullback X π₀) R
  · obtain ⟨J, hJ, hJm, hG', hS', hlt, hsnc⟩ := hP2 K X π₀ V hG hτ hS h
    have hlt' : multiplicityMeasure (normalizedBlowup V J) (pullback X π₀) < a := by rw [← ha]; exact hlt
    obtain ⟨V', hb, hs', hp⟩ := ih _ hlt' (normalizedBlowup V J) rfl hG' hS'
    exact ⟨V', hC K X π₀ V (normalizedBlowup V J) V' hG hτ ⟨J, hJ, hJm, rfl⟩ hb, hs',
      fun R hR hsR => hp R (mem_normalizedBlowup_of_one_mem hN hV hJ hR (hsnc R hR hsR)) hsR⟩
  · push Not at h
    exact ⟨V, isLogBlowup_refl hN hB hX hπ hV, h, fun R hR _ => hR⟩

theorem toricResolutionOfGoodLogSetting_of_exists_blowup (hL : LocalToricStructure k τ) (hP1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ExistsBlowupShrinkingNonSimplicialStrata k τ) (hP2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ExistsBlowupDecreasingMultiplicityMeasure k τ)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodLogSetting k τ) (hN : NormalizedBlowupProperties k) (hB : ChartAxioms k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfGoodLogSetting k τ := by
  intro K _ _ _ X π₀ V hG hτ
  obtain ⟨V₁, hb₁, hG₁, he, hs₁⟩ := exists_isLogBlowup_minNonSimplicialStrata_eq_empty hL hP1 hC hN hB hτ _ V rfl hG
  have hst := isSimplicial_of_minNonSimplicialStrata_eq_empty (hL.strata K X π₀ V₁ hG₁ hτ) he
  obtain ⟨V', hb, hs, hp⟩ := exists_isLogBlowup_isSncAt_of_isSimplicial hP2 hC hN hB hτ _ V₁ rfl hG₁ (fun R hR => isSimplicial_of_forall_strata_isSimplicial hL hG₁ hτ hst hR)
  exact ⟨V', hC K X π₀ V V₁ V' hG hτ hb₁ hb, hs, fun R hR hsR => hp R (hs₁ R hR hsR) hsR⟩

theorem toricResolutionPrincipalization_of_toricResolution (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfGoodLogSetting k τ) (hPS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfSncGoodLogSetting k τ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodLogSetting k τ)
    (hN : NormalizedBlowupProperties k) (hB : ChartAxioms k) (hI : IdealSheafProperties k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricResolutionPrincipalization k τ := by
  intro K _ _ _ X π₀ V Js hG hτ hJs
  have hX : IsNormalVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalVariety V := hG.2.2.1
  have hVX : LiesOver V X := hG.2.2.2.1
  obtain ⟨V₁, ⟨m, hm, hmm, rfl⟩, hs₁, hp₁⟩ := hT K X π₀ V hG hτ
  have hV₁ : IsNormalVariety (normalizedBlowup V m) := (hN.var hV hm).1
  have hO : LiesOver (normalizedBlowup V m) V := fun R' h => exists_dominates_of_mem_normalizedBlowup h
  have hG₁ : IsGoodLogSetting X π₀ (normalizedBlowup V m) := by
    refine ⟨hX, hπ, hV₁, liesOver_trans hO hVX, fun R hR => ?_, hG.2.2.2.2.2.1, fun R hR => Or.inr (hs₁ R hR)⟩
    obtain ⟨C, -⟩ := hs₁ R hR
    exact Nonempty.intro C
  have hJs₁ : ∀ J ∈ Js.map (pullback V), IsCoherentIdeal (normalizedBlowup V m) J ∧ ∀ R ∈ normalizedBlowup V m, IsMonomialIdealAt (pullback X π₀) J R := by
    intro J hJ
    obtain ⟨J₀, hJ₀, rfl⟩ := List.mem_map.1 hJ
    refine ⟨(hI.pull_idl hV (StarShape.isOpenSubspace_self hV₁) hO (hJs J₀ hJ₀).1).1, fun R hR => ?_⟩
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_mem_normalizedBlowup hR
    exact isMonomialIdealAt_pullback_of_dominates hI hX hV hVX (hJs J₀ hJ₀).2 hR₀ (isLocalSubalgebra_of_mem_normalizedBlowup hB hR) hd
  obtain ⟨V', ⟨m', hm', hmm', rfl⟩, hs', hp'⟩ := hPS K X π₀ (normalizedBlowup V m) (Js.map (pullback V)) hG₁ hτ hs₁ hJs₁
  refine ⟨normalizedBlowup (normalizedBlowup V m) m', hC K X π₀ V _ _ hG hτ ⟨m, hm, hmm, rfl⟩ ⟨m', hm', hmm', rfl⟩,
    fun R' hR' => ⟨(hs' R' hR').1, fun J hJ => ?_⟩, fun R hR hsR hpR => hp' R (hp₁ R hR hsR) ?_⟩
  · have h := (hs' R' hR').2 (pullback V J) (List.mem_map.2 ⟨J, hJ, rfl⟩)
    obtain ⟨R₁, hR₁, hd⟩ := exists_dominates_of_mem_normalizedBlowup hR'
    unfold IsPrincipalAt at h ⊢
    rwa [hI.pull_pull hV hV₁ hO (isLocalSubalgebra_of_mem_normalizedBlowup hB hR') ⟨R₁, hR₁, hd⟩] at h
  · intro J hJ
    obtain ⟨J₀, hJ₀, rfl⟩ := List.mem_map.1 hJ
    obtain ⟨a, ha⟩ := hpR J₀ hJ₀
    have hloc : IsLocalSubalgebra R := (hB.pt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.isChartPoint_of_mem hV hR)).1
    exact ⟨a, by rw [hI.pull_at hV hR hloc (VarietyProperties.dominates_refl R), ha, spanIn_spanIn_of_le le_rfl]⟩

end ToricResolutionByLogBlowups

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization
