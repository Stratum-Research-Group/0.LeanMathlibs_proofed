import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ReducedDivisorIdealFiniteGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarSubdivisionMultiplicity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentOrder
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
universe u

def BoundaryMonoidPersistsOnBlowup (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
  IsGoodChartSpace p F D V → IsGoodChartSpace p F D (normalizedBlowup V J) → IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) →
  ∀ R ∈ V, ∀ R' ∈ normalizedBlowup V J, Dominates R' R →
    boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R ⊆ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R'

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}

theorem isCoherentIdeal_allDivisorsIdeal {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (h : IsGoodChartSpace p F D V) : IsCoherentIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D) := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hV := h.2.2.1
  have hDD := h.2.1
  apply hI.loc
  intro R hR
  obtain ⟨A, hA, hRA, -⟩ := hVr.pt hV hR
  obtain ⟨T, -, hTA, hT⟩ := CenteredAwayChart.reducedDivisorIdealFinitelyGenerated (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K D A hA (fun i => (hDD.1 i).1)
    (fun i O hO => ((hDD.1 i).2 O hO).2.1)
  refine ⟨A, T, hA, hRA, ⟨hTA, hT⟩, ?_⟩
  by_contra hne
  push Not at hne
  have htop : (⊤ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) ∈ spec A := hVr.top (hVr.spec_var hA)
  have h1 : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D ⊤ := by
    refine ⟨Algebra.mem_top, fun O hO hle => ?_⟩
    exfalso
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hO
    obtain ⟨x, hx⟩ := ((hDD.1 i).2 O hi).2.1.2.2
    exact hx (hle Algebra.mem_top)
  rw [hT _ htop] at h1
  have hbot : Submodule.span (⊤ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) T = ⊥ := by
    rw [Submodule.span_eq_bot]; exact hne
  have h2 : (1 : K) ∈ (Submodule.span (⊤ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) T : Set K) := h1
  rw [hbot] at h2
  exact one_ne_zero h2

theorem isCoherentIdeal_pullback_boundaryIdeal {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (h : IsGoodChartSpace p F D V) : IsCoherentIdeal V (pullback F.X F.π) :=
  ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p).pull_idl F.var (ModelProperties.isOpenSubspace_self h.2.2.1) h.2.2.2.1 F.idl).1

theorem isCoherentIdeal_boundaryIdealWithDivisors {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (h : IsGoodChartSpace p F D V) : IsCoherentIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) :=
  ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p).ops (isCoherentIdeal_pullback_boundaryIdeal h) (isCoherentIdeal_allDivisorsIdeal h)).1

theorem one_mem_boundaryMonoid {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D W) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ W) :
    (1 : K) ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
  have hsub : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ R := ModelProperties.ideal_subset (ModelProperties.isOpenSubspace_self hG.2.2.1) (isCoherentIdeal_boundaryIdealWithDivisors hG) hR
  exact ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hsub hf, 1, mem_spanIn_singleton.2 ⟨⟨f, hsub hf⟩, by simp⟩⟩⟩

theorem mem_boundaryMonoid_of_le {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D W) {R ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ W)
    (hξ : ξ ∈ W) (h : R ≤ ξ) {m : K} (hm : m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) :
    m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ := by
  refine ⟨h hm.1, hm.2.1, ?_⟩
  rw [(Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p).gen hG.2.2.1 (isCoherentIdeal_boundaryIdealWithDivisors hG) hR hξ h]
  exact spanIn_subset_radicalIn (h hm.1) (fun f hf => radicalIn_mono_subalgebra h (hm.2.2 hf))

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (hL : ChartToricBoundaryLocalProperties.{u} p) {π : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hP : IsChartPoint ξ) (hC : IsBoundaryComponent π ξ)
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
  ((hL.ordF K π ξ hP hC).1 1 h1 1 h1).2.2.2.2 ⟨ξ.one_mem, one_ne_zero, by simp⟩

theorem ord_eq_of_isUnitIn_div {a b : K} (hb : b ≠ 0) (h : IsUnitIn ξ (a / b)) : ord π ξ a = ord π ξ b := by
  have := ord_isUnitIn_mul hL hP hC h b
  rwa [div_mul_cancel₀ a hb] at this
end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}

theorem exists_mem_strata_le_components_eq_index_dvd (hL : ChartToricBoundaryLocalProperties.{u} p) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hR : R ∈ V) : ∃ η ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D), R ≤ η ∧ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η = components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R ∧
      (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R).index ∣ (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η).index := by
  obtain ⟨η, hη, hRη, hst, -, hc⟩ := hL.face K F D V hG R hR 1 (one_mem_boundaryMonoid hG hR)
  have hcomps : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η = components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
    ext ξ
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, hRη.trans h2, h3⟩
    · intro hξ
      refine ⟨hξ.1, ?_, hξ.2.2⟩
      exact (hc ξ hξ).2 (ord_one hL (isChartPoint_of_mem hG.2.2.1 hξ.1) hξ.2.2 (one_mem_boundaryMonoid hG hξ.1))
  refine ⟨η, ⟨hη, hst⟩, hRη, hcomps, ?_⟩
  rw [monomialLattice_eq_orderLattice, monomialLattice_eq_orderLattice]
  refine index_orderLattice_dvd _ _ _ hcomps.symm _ _ ?_
  intro m hm
  obtain ⟨m₀, hm₀, hu⟩ := (hL.gen K F D V hG R hR η hη hRη).2 m hm
  refine ⟨m₀, hm₀, fun ξ hξ => ?_⟩
  have hξ' : ξ ∈ components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η := hcomps ▸ hξ
  exact ord_eq_of_isUnitIn_div hL (isChartPoint_of_mem hG.2.2.1 hξ'.1) hξ'.2.2 hm₀.2.1 (isUnitIn_mono hξ'.2.1 hu)

theorem strata_finite (hL : ChartToricBoundaryLocalProperties.{u} p) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V) : (strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)).Finite :=
  hL.strata K F D V hG

theorem index_monomialLattice_le_maxMultiplicity (hL : ChartToricBoundaryLocalProperties.{u} p) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hR : R ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)) : (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R).index ≤ maxMultiplicity V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) :=
  le_csSup ((strata_finite hL hG).image _).bddAbove ⟨R, hR, rfl⟩

theorem exists_mem_strata_index_eq_maxMultiplicity (hL : ChartToricBoundaryLocalProperties.{u} p) {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V) (hne : (strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)).Nonempty) :
    ∃ R ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D), (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R).index = maxMultiplicity V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) := by
  have := Nat.sSup_mem (hne.image (fun R => (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R).index)) ((strata_finite hL hG).image _).bddAbove
  obtain ⟨R, hR, he⟩ := this
  exact ⟨R, hR, he⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex
