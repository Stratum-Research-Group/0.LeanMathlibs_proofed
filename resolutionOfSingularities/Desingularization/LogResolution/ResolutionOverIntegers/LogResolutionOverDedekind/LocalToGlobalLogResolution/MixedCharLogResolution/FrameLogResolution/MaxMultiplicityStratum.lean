import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryMonoidPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.CommutativeAlgebraAndCones.RationalCones (ExistsNonzeroBoxPoint StarSubdivisionIndexLt)
universe u

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}

theorem exists_stratum_index_eq_maxMultiplicity_of_not_isSncAt (hL : ChartToricBoundaryLocalProperties.{u} p) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V)
    (hSimp : ∀ R ∈ V, IsSimplicial V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) (hns : ∃ R ∈ V, ¬ IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) :
    ∃ R₀ ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D), (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀).index = maxMultiplicity V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ∧
      monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀ ≠ ⊤ := by
  obtain ⟨R, hR, hns⟩ := hns
  obtain ⟨ηR, hηR, -, -, hdvd⟩ := exists_mem_strata_le_components_eq_index_dvd hL hG hR
  obtain ⟨R₀, hR₀, he⟩ := exists_mem_strata_index_eq_maxMultiplicity hL hG ⟨ηR, hηR⟩
  refine ⟨R₀, hR₀, he, fun htop => hns ?_⟩
  rw [← AddSubgroup.index_eq_one] at htop
  have h1 : (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ηR).index ≤ 1 := by rw [← htop, he]; exact index_monomialLattice_le_maxMultiplicity hL hG hηR
  have h0 : (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ηR).index ≠ 0 := AddSubgroup.finiteIndex_iff.1 (hSimp ηR hηR.1)
  have h2 : (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ηR).index = 1 := by omega
  rw [h2, Nat.dvd_one, AddSubgroup.index_eq_one] at hdvd
  exact (hL.snc K F D V hG R hR).2 hdvd

theorem exists_ord_sub_eq_of_mem_monomialLattice (hL : ChartToricBoundaryLocalProperties.{u} p) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) :
    ∀ l ∈ monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∃ m₁ ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∃ m₂ ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R,
      ∀ ξ : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, l ξ = ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 m₁ - ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 m₂ := by
  have h1 := one_mem_boundaryMonoid hG hR
  have hord1 : ∀ ξ : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 1 = 0 := fun ξ =>
    ord_one hL (isChartPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 (mem_boundaryMonoid_of_le hG hR ξ.2.1 ξ.2.2.1 h1)
  have hmul : ∀ a ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∀ b ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∀ ξ : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R,
      ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 (a * b) = ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 a + ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 b := fun a ha b hb ξ =>
    ord_mul hL (isChartPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 (mem_boundaryMonoid_of_le hG hR ξ.2.1 ξ.2.2.1 ha)
      (mem_boundaryMonoid_of_le hG hR ξ.2.1 ξ.2.2.1 hb)
  intro l hl
  induction hl using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact ⟨m, hm, 1, h1, fun ξ => by simp [tropicalization, hord1 ξ]⟩
  | zero => exact ⟨1, h1, 1, h1, fun ξ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a₁, ha₁, a₂, ha₂, ea⟩ := hx
    obtain ⟨b₁, hb₁, b₂, hb₂, eb⟩ := hy
    refine ⟨a₁ * b₁, OrderLattice.mul_mem_boundaryMonoid ha₁ hb₁, a₂ * b₂, OrderLattice.mul_mem_boundaryMonoid ha₂ hb₂, fun ξ => ?_⟩
    rw [Pi.add_apply, ea ξ, eb ξ, hmul _ ha₁ _ hb₁, hmul _ ha₂ _ hb₂]; ring
  | neg x _ hx =>
    obtain ⟨a₁, ha₁, a₂, ha₂, ea⟩ := hx
    exact ⟨a₂, ha₂, a₁, ha₁, fun ξ => by rw [Pi.neg_apply, ea ξ]; ring⟩

theorem exists_le_isStratum_with_integral_weightedOrderSum (hL : ChartToricBoundaryLocalProperties.{u} p) (hE : Desingularization.CommutativeAlgebraAndCones.RationalCones.ExistsNonzeroBoxPoint) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V)
    {R₀ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR₀ : R₀ ∈ V) (hS₀ : IsSimplicial V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀) (hne : monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀ ≠ ⊤) :
    ∃ η ∈ V, R₀ ≤ η ∧ IsStratum (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η ∧ ∃ w : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η → ℚ, (∀ ξ, 0 < w ξ) ∧
      (∀ ξ, w ξ < 1) ∧ (∀ m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η, ∃ z : ℤ, ToricResolution.weightedOrderSum V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w m = z) ∧
      2 ≤ (components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η).ncard := by
  classical
  letI : Fintype (components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀) := (hL.fin K F D V hG R₀ hR₀).fintype
  obtain ⟨w, hwd, hw0, hwb⟩ := exists_nonzero_weight_of_finiteIndex_ne_top hE (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀) hS₀ hne
  obtain ⟨l, hl, hl0, hlT⟩ := exists_nonneg_mem_zero_set_eq (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀) hS₀ {j | w j ≠ 0}
  obtain ⟨m₁, h₁, m₂, h₂, hl12⟩ := exists_ord_sub_eq_of_mem_monomialLattice hL hG hR₀ l hl
  have hdiv : m₁ / m₂ ∈ R₀ := by
    rw [hL.div K F D V hG R₀ hR₀ m₂ h₂ m₁ h₁]
    intro ξ hξ
    have := hl0 ⟨ξ, hξ⟩; rw [hl12] at this; simp only at this; omega
  have hm := OrderLattice.div_mem_boundaryMonoid h₁ h₂ hdiv
  have hordm : ∀ ξ : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀, ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 (m₁ / m₂) = l ξ := fun ξ => by
    rw [hl12, ord_div hL (isChartPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 (mem_boundaryMonoid_of_le hG hR₀ ξ.2.1 ξ.2.2.1 h₁)
      (mem_boundaryMonoid_of_le hG hR₀ ξ.2.1 ξ.2.2.1 h₂)]
  obtain ⟨η, hη, hR₀η, hst, -, hc⟩ := hL.face K F D V hG R₀ hR₀ _ hm
  have hsub : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η ⊆ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀ := fun ξ h => ⟨h.1, hR₀η.trans h.2.1, h.2.2⟩
  have hmemη : ∀ j : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R₀, j.1 ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η ↔ w j ≠ 0 := by
    intro j
    constructor
    · intro h
      have := (hc j.1 j.2).1 h.2.1
      rw [hordm j] at this
      exact (hlT j).1 this
    · intro h
      refine ⟨j.2.1, (hc j.1 j.2).2 ?_, j.2.2.2⟩
      rw [hordm j]; exact (hlT j).2 h
  let w' : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η → ℚ := fun ξ => w ⟨ξ.1, hsub ξ.2⟩
  have hext : ∀ j, extendWeightByZero (W := V) (R := R₀) w' j = w j := by
    intro j
    unfold extendWeightByZero
    split_ifs with h
    · rfl
    · by_contra hne'; exact h ((hmemη j).2 (Ne.symm hne'))
  refine ⟨η, hη, hR₀η, hst, w', fun ξ => ?_, fun ξ => (hwb _).2, ?_, ?_⟩
  · have h1 := (hwb ⟨ξ.1, hsub ξ.2⟩).1
    have h2 : w ⟨ξ.1, hsub ξ.2⟩ ≠ 0 := (hmemη ⟨ξ.1, hsub ξ.2⟩).1 ξ.2
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  · intro m' hm'
    obtain ⟨m₀, hm₀, hu⟩ := (hL.gen K F D V hG R₀ hR₀ η hη hR₀η).2 m' hm'
    have e1 : ToricResolution.weightedOrderSum V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w' m' = ToricResolution.weightedOrderSum V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w' m₀ := by
      unfold ToricResolution.weightedOrderSum
      apply finsum_congr; intro ξ
      rw [ord_eq_of_isUnitIn_div hL (isChartPoint_of_mem hG.2.2.1 ξ.2.1) ξ.2.2.2 hm₀.2.1 (isUnitIn_mono ξ.2.2.1 hu)]
    rw [e1, weightedOrderSum_eq_sum_extendWeightByZero (W := V) (R := R₀) hsub]
    obtain ⟨z, hz⟩ := hwd _ (AddSubgroup.subset_closure ⟨m₀, hm₀, rfl⟩)
    refine ⟨z, ?_⟩
    rw [← hz]
    apply Finset.sum_congr rfl; intro j _; rw [hext j]; rfl
  · have hfin : (components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η).Finite := hL.fin K F D V hG η hη
    rw [Nat.succ_le_iff, Set.one_lt_ncard_iff hfin]
    obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    by_cases hall : ∀ j, w j ≠ 0 → j = j₀
    · exfalso
      obtain ⟨l', hl', hl'1⟩ := hL.prim K F D V hG R₀ hR₀ j₀
      obtain ⟨z, hz⟩ := hwd l' hl'
      rw [Finset.sum_eq_single j₀ (fun j _ hj => by
        have : w j = 0 := by by_contra h; exact hj (hall j h)
        rw [this, zero_mul]) (by simp), hl'1] at hz
      simp only [Int.cast_one, mul_one] at hz
      have a1 : (0 : ℚ) < z := hz ▸ lt_of_le_of_ne (hwb j₀).1 (Ne.symm hj₀)
      have a2 : (z : ℚ) < 1 := hz ▸ (hwb j₀).2
      have b1 : 0 < z := by exact_mod_cast a1
      have b2 : z < 1 := by exact_mod_cast a2
      omega
    · push Not at hall
      obtain ⟨j₁, hj₁, hne₁⟩ := hall
      exact ⟨j₀.1, j₁.1, (hmemη j₀).2 hj₀, (hmemη j₁).2 hj₁, fun h => hne₁ (Subtype.ext h.symm)⟩

set_option maxHeartbeats 800000 in
theorem finiteIndex_and_index_lt_of_dominates (hL : ChartToricBoundaryLocalProperties.{u} p) (hS : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionIndexLt) {V W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hG : IsGoodChartSpace p F D V) (hGW : IsGoodChartSpace p F D W) {η : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (w : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η → ℚ)
    (hw0 : ∀ ξ, 0 < w ξ) (hw1 : ∀ ξ, w ξ < 1) {R R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) (hRη : R ≤ η)
    (hSR : IsSimplicial V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) (hR' : R' ∈ W) (hd : Dominates R' R)
    (hmd : boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R ⊆ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R')
    (hmono : ∀ m' ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R', ∃ m₁ ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∃ m₂ ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R,
      IsUnitIn R' (m' * m₂ / m₁))
    {ρ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRρ : R ≤ ρ) (hnot : ¬ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η ⊆ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ρ)
    {ξ' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {c : ℕ} (hc : 0 < c) (hcomps : components W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R' = insert ξ' (components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ρ))
    (hord : ∀ m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, (c : ℚ) * (ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ' m : ℚ) = ToricResolution.weightedOrderSum V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w m) :
    (monomialLattice W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').FiniteIndex ∧ (monomialLattice W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').index < (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R).index := by
  classical
  letI : Fintype (components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) := (hL.fin K F D V hG R hR).fintype
  letI : Fintype (components W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R') := (hL.fin K F D W hGW R' hR').fintype
  have hsubη : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η ⊆ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
  obtain ⟨i0, hi0, hi0ρ⟩ := Set.not_subset.1 hnot
  let iC : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := ⟨i0, hsubη hi0⟩
  let v : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R → ℚ := fun j => extendWeightByZero w j / c
  let o : components W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R' := ⟨ξ', by rw [hcomps]; exact Set.mem_insert _ _⟩
  have hρmem : ∀ ξ : components W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R', ξ ≠ o → ξ.1 ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ρ := by
    intro ξ hξ
    have h : ξ.1 ∈ insert ξ' (components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ρ) := by rw [← hcomps]; exact ξ.2
    rcases h with h | h
    · exact absurd (Subtype.ext h) hξ
    · exact h
  have hmemR : ∀ ξ : components W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R', ξ ≠ o → ξ.1 ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
    intro ξ hξ
    have h := hρmem ξ hξ
    exact ⟨h.1, hRρ.trans h.2.1, h.2.2⟩
  let g : components W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R' → components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := fun ξ => if h : ξ.1 ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R then ⟨ξ.1, h⟩ else iC
  have hgval : ∀ ξ, ξ ≠ o → (g ξ).1 = ξ.1 := by
    intro ξ hξ; simp [g, hmemR ξ hξ]
  let Φ : components W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R' → components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R → ℚ := fun ξ => if ξ = o then v else Pi.single (g ξ) 1
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hphi : ∀ m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∀ ξ, (ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 m : ℚ) = ∑ j, Φ ξ j * (ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) j.1 m : ℚ) := by
    intro m hm ξ
    by_cases hξ : ξ = o
    · subst hξ
      simp only [Φ, if_true, v]
      have h1 := hord m hm
      rw [weightedOrderSum_eq_sum_extendWeightByZero (W := V) (R := R) hsubη] at h1
      have e : ∑ x : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, extendWeightByZero w x / (c : ℚ) * (ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) x.1 m : ℚ) =
          (∑ x : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, extendWeightByZero w x * (ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) x.1 m : ℚ)) / c := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; ring
      rw [e, ← h1, mul_div_cancel_left₀ _ hcq]
    · simp only [Φ, hξ, if_false, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      rw [hgval ξ hξ]
  have hdecomp : ∀ m' ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R', ∃ m₁ ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∃ m₂ ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R,
      ∀ ξ : components W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R', ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 m' = ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 m₁ - ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 m₂ := by
    intro m' hm'
    obtain ⟨m₁, h₁, m₂, h₂, hu⟩ := hmono m' hm'
    refine ⟨m₁, h₁, m₂, h₂, fun ξ => ?_⟩
    have hP := isChartPoint_of_mem hGW.2.2.1 ξ.2.1
    have hC := ξ.2.2.2
    have h₁' := mem_boundaryMonoid_of_le hGW hR' ξ.2.1 ξ.2.2.1 (hmd h₁)
    have h₂' := mem_boundaryMonoid_of_le hGW hR' ξ.2.1 ξ.2.2.1 (hmd h₂)
    have e : m' * m₂ / m₁ * (m₁ / m₂) = m' := by
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h₁.2.1 h₂.2.1)]; ring
    have e2 : ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 m' = ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ.1 (m' * m₂ / m₁ * (m₁ / m₂)) := by rw [e]
    rw [e2, ord_isUnitIn_mul hL hP hC (isUnitIn_mono ξ.2.2.1 hu), ord_div hL hP hC h₁' h₂']
  have hback : ∀ l ∈ monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R, ∃ μ' ∈ monomialLattice W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R',
      ∀ ξ, (μ' ξ : ℚ) = ∑ j, Φ ξ j * (l j : ℚ) := by
    intro l hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨tropicalization W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R' m, AddSubgroup.subset_closure ⟨m, hmd hm, rfl⟩,
        fun ξ => hphi m hm ξ⟩
    | zero => exact ⟨0, zero_mem _, fun ξ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨l₁, hl₁, e₁⟩ := hx
      obtain ⟨l₂, hl₂, e₂⟩ := hy
      exact ⟨l₁ + l₂, add_mem hl₁ hl₂, fun ξ => by rw [sum_mul_intCast_add, ← e₁ ξ, ← e₂ ξ]; simp⟩
    | neg x _ hx =>
      obtain ⟨l, hl, e⟩ := hx
      exact ⟨-l, neg_mem hl, fun ξ => by rw [sum_mul_intCast_neg, ← e ξ]; simp⟩
  have key := finiteIndex_and_index_lt_of_starSubdivision hS (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) (monomialLattice W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R') Φ o g v iC hSR ?_ (by simp [Φ]) ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · exact key
  · intro μ
    constructor
    · intro hμ
      induction hμ using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨m', hm', rfl⟩ := hx
        obtain ⟨m₁, h₁, m₂, h₂, he⟩ := hdecomp m' hm'
        refine ⟨tropicalization V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R m₁ - tropicalization V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R m₂,
          AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨m₁, h₁, rfl⟩) (AddSubgroup.subset_closure ⟨m₂, h₂, rfl⟩),
          fun ξ => ?_⟩
        rw [sum_mul_intCast_sub]
        have a1 := hphi m₁ h₁ ξ
        have a2 := hphi m₂ h₂ ξ
        simp only [tropicalization] at a1 a2 ⊢
        rw [← a1, ← a2, he ξ]; push_cast; ring
      | zero => exact ⟨0, zero_mem _, fun ξ => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨l₁, hl₁, e₁⟩ := hx
        obtain ⟨l₂, hl₂, e₂⟩ := hy
        exact ⟨l₁ + l₂, add_mem hl₁ hl₂, fun ξ => by rw [sum_mul_intCast_add, ← e₁ ξ, ← e₂ ξ]; simp⟩
      | neg x _ hx =>
        obtain ⟨l, hl, e⟩ := hx
        exact ⟨-l, neg_mem hl, fun ξ => by rw [sum_mul_intCast_neg, ← e ξ]; simp⟩
    · rintro ⟨l, hl, hμ⟩
      obtain ⟨μ', hμ', e⟩ := hback l hl
      have : μ = μ' := funext fun ξ => by
        have := (hμ ξ).trans (e ξ).symm
        exact_mod_cast this
      rw [this]; exact hμ'
  · intro ξ hξ; simp [Φ, hξ]
  · intro ξ ξ₂ hξ hξ₂ he
    apply Subtype.ext
    rw [← hgval ξ hξ, ← hgval ξ₂ hξ₂, he]
  · intro j
    apply div_nonneg _ (Nat.cast_nonneg c)
    unfold extendWeightByZero; split_ifs
    · exact (hw0 _).le
    · exact le_rfl
  · refine exists_int_weightedSum_eq_of_mem_closure v _ (fun s hs => ?_)
    obtain ⟨m, hm, rfl⟩ := hs
    refine ⟨ord (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ' m, ?_⟩
    have := hphi m hm o
    simp only [Φ, if_true] at this
    exact this.symm
  · intro j
    have h0 : 0 ≤ extendWeightByZero w j := by
      unfold extendWeightByZero; split_ifs
      · exact (hw0 _).le
      · exact le_rfl
    have h1 : extendWeightByZero w j < 1 := by
      unfold extendWeightByZero; split_ifs
      · exact hw1 _
      · exact one_pos
    exact lt_of_le_of_lt (div_le_self h0 (Nat.one_le_cast.2 hc)) h1
  · have : extendWeightByZero w iC = w ⟨i0, hi0⟩ := by simp [extendWeightByZero, iC, hi0]
    show 0 < extendWeightByZero w iC / c
    rw [this]; exact div_pos (hw0 _) (by exact_mod_cast hc)
  · intro ξ hξ h
    apply hi0ρ
    have := congrArg Subtype.val h
    rw [hgval ξ hξ] at this
    rw [← show ξ.1 = i0 from this]; exact hρmem ξ hξ

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex
