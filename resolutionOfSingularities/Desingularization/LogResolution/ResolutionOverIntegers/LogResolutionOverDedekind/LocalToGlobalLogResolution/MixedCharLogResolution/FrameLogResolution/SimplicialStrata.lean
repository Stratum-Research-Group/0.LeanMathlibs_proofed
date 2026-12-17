import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SimplicialReduction
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricResolutionSimplicial

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem boundaryIdealWithDivisors_subset (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K))
    (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ R := by
  apply spanIn_subset_of_subset
  rintro f ⟨a, ha, b, hb, rfl⟩
  exact R.mul_mem (pullback_apply_subset F.var F.idl R ha) hb.1

theorem one_mem_boundaryMonoid (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K))
    (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : (1 : K) ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
  refine ⟨R.one_mem, one_ne_zero, fun f hf => ⟨boundaryIdealWithDivisors_subset F D R hf, 1, ?_⟩⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn_one, pow_one]
  exact boundaryIdealWithDivisors_subset F D R hf

theorem isMonomialAt_unitIdeal (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K))
    (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback F.X F.π) D unitIdeal R := by
  apply Set.Subset.antisymm
  · intro x hx
    have h1 : (1:K) ∈ spanIn R ((unitIdeal : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) R ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) :=
      Submodule.subset_span (show (1:K) ∈ (unitIdeal : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) R ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R from
        ⟨R.one_mem, one_mem_boundaryMonoid F D R⟩)
    exact mem_spanIn_of_one_mem h1 hx
  · exact spanIn_subset_of_subset (fun x hx => hx.1)

theorem isCosupportedIn_unitIdeal (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) :
    IsCosupportedIn V (unitIdeal : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (pullback F.X F.π) := by
  intro R _ f hf
  refine ⟨pullback_apply_subset F.var F.idl R hf, 1, ?_⟩
  rw [pow_one]
  exact Submodule.subset_span (pullback_apply_subset F.var F.idl R hf)

theorem isLogBlowup_refl (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hV : IsNormalVariety V) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D V V :=
  ⟨unitIdeal, isCoherentIdeal_unitIdeal V, fun R _ => isMonomialAt_unitIdeal F D R, isCosupportedIn_unitIdeal F V,
    (normalizedBlowup_unitIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) hV).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricResolutionSimplicial

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricResolutionSimplicial

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem ord_one (hL : ChartToricBoundaryLocalProperties.{u} p) (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) {ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hξ : IsChartPoint ξ)
    (hc : IsBoundaryComponent (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ) : ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ 1 = 0 := by
  have h1 := one_mem_boundaryMonoid F D ξ
  exact (((hL.ordF K (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ hξ hc).1 1 h1 1 h1).2.2.2).mpr
    ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩

theorem isSimplicial_of_isSimplicial_strata (hL : ChartToricBoundaryLocalProperties.{u} p) (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V)
    (hs : ∀ η ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D), IsSimplicial V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η)
    {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) : IsSimplicial V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
  have hV : IsNormalVariety V := hG.2.2.1
  obtain ⟨η, hηV, hRη, hηs, -, hcomp⟩ := hL.face K F D V hG R hR 1 (one_mem_boundaryMonoid F D R)
  have hc : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η = components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, le_trans hRη h2, h3⟩
    · intro hξ
      exact ⟨hξ.1, (hcomp ξ hξ).mpr (ord_one hL F D (isChartPoint_of_mem hV hξ.1) hξ.2.2), hξ.2.2⟩
  have hS : IsSimplicial V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η := hs η ⟨hηV, hηs⟩
  unfold IsSimplicial at hS ⊢
  rw [monomialLattice_eq_orderLatticeOfComponents] at hS ⊢
  rw [hc] at hS
  refine AddSubgroup.finiteIndex_of_le (H := orderLatticeOfComponents (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) (components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R)
    (boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η)) (orderLatticeOfComponents_le_of_ord_eq ?_)
  intro m' hm'
  obtain ⟨m, hm, hu⟩ := (hL.gen K F D V hG R hR η hηV hRη).2 m' hm'
  refine ⟨m, hm, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η := by rw [hc]; exact hξ
  have hη : η ≤ ξ := hξ'.2.1
  have hu' : IsUnitIn ξ (m' / m) := ⟨hη hu.1, hu.2.1, hη hu.2.2⟩
  have hm0 : m ≠ 0 := hm.2.1
  have := (hL.ordF K (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ (isChartPoint_of_mem hV hξ.1) hξ.2.2).2 (m' / m) hu' m
  rwa [div_mul_cancel₀ m' hm0] at this

theorem exists_logBlowup_minNonSimplicialStrata_eq_empty (hL : ChartToricBoundaryLocalProperties.{u} p) (hP1 : StarSubdivisionRemovesNonSimplicial.{u} p) (hC : LogBlowupTrans.{u} p)
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) :
    ∀ n : ℕ, ∀ V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, (minNonSimplicialStrata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)).ncard = n → IsGoodChartSpace p F D V →
      ∃ V₁, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D V V₁ ∧ IsGoodChartSpace p F D V₁ ∧ minNonSimplicialStrata V₁ (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) = ∅ ∧
        ∀ R ∈ V, IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R → R ∈ V₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hn hG
  have hV : IsNormalVariety V := hG.2.2.1
  by_cases h0 : (minNonSimplicialStrata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)).Nonempty
  · obtain ⟨J, hJ, hJm, hcos, hG', hlt, hsnc⟩ := hP1 K F D V hG h0
    have hfin : (minNonSimplicialStrata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)).Finite := (hL.strata K F D V hG).subset (fun η h => h.1)
    have hlt' : (minNonSimplicialStrata (normalizedBlowup V J) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)).ncard < n := hn ▸ Set.ncard_lt_ncard hlt hfin
    obtain ⟨V₁, hb, hG₁, he, hs⟩ := ih _ hlt' (normalizedBlowup V J) rfl hG'
    refine ⟨V₁, hC K F D V (normalizedBlowup V J) V₁ hG ⟨J, hJ, hJm, hcos, rfl⟩ hb, hG₁, he, fun R hR hsR => hs R ?_ hsR⟩
    exact mem_normalizedBlowup_of_one_mem (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p) hV hJ hR (hsnc R hR hsR)
  · exact ⟨V, isLogBlowup_refl F D hV, hG, Set.not_nonempty_iff_eq_empty.mp h0, fun R hR _ => hR⟩

theorem exists_logBlowup_isSncAt_of_isSimplicial (hP2 : StarSubdivisionLowersMeasure.{u} p) (hC : LogBlowupTrans.{u} p)
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ} (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) :
    ∀ a : ℕ ×ₗ ℕ, ∀ V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, multiplicityMeasure V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) = a → IsGoodChartSpace p F D V →
      (∀ R ∈ V, IsSimplicial V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) →
      ∃ V', Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D V V' ∧ (∀ R ∈ V', IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) ∧
        ∀ R ∈ V, IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R → R ∈ V' := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  intro V ha hG hS
  have hV : IsNormalVariety V := hG.2.2.1
  by_cases h : ∃ R ∈ V, ¬ IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R
  · obtain ⟨J, hJ, hJm, hcos, hG', hS', hlt, hsnc⟩ := hP2 K F D V hG hS h
    have hlt' : multiplicityMeasure (normalizedBlowup V J) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) < a := by rw [← ha]; exact hlt
    obtain ⟨V', hb, hs', hp⟩ := ih _ hlt' (normalizedBlowup V J) rfl hG' hS'
    exact ⟨V', hC K F D V (normalizedBlowup V J) V' hG ⟨J, hJ, hJm, hcos, rfl⟩ hb, hs',
      fun R hR hsR => hp R (mem_normalizedBlowup_of_one_mem (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p) hV hJ hR (hsnc R hR hsR)) hsR⟩
  · push Not at h
    exact ⟨V, isLogBlowup_refl F D hV, h, fun R hR _ => hR⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricResolutionSimplicial
