import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.OrdAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogRegularBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonSncLocus
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SimplicialCriterion

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def BoundaryMonoidSubsetOfDominates : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    IsGoodChartSpace p F D V → IsGoodChartSpace p F D (normalizedBlowup V J) → IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) →
    ∀ R ∈ V, ∀ R' ∈ normalizedBlowup V J, Dominates R' R →
      boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R ⊆ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R'

theorem starSubdivisionRemovesNonSimplicial_of_monoidSubsetOfDominates (hL : ChartToricBoundaryLocalProperties.{u} p) (hS : StarSubdivisionDictionaryOverZ.{u} p) (hNS : NonSncLiesOverZ.{u} p)
    (hMD : BoundaryMonoidSubsetOfDominates.{u} p) : StarSubdivisionRemovesNonSimplicial.{u} p := by
  intro K _ _ _ F nD D V hG ⟨η, hη⟩
  classical
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hηmem := hη
  obtain ⟨⟨hηV, hηst⟩, hηns, hηmin⟩ := hη
  have hV : IsNormalVariety V := hG.2.2.1
  have hπV : IsCoherentIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) := BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors hG
  have hηZ : (1 : K) ∉ pullback F.X F.π η := hNS K F D V hG η hηV (fun hs => hηns (by
      have htop := (hL.snc K F D V hG η hηV).1 hs
      unfold IsSimplicial; rw [htop]; exact ⟨by simp⟩))
  obtain ⟨N₀, hN₀, hDN⟩ := hS K F D V hG η hηV hηZ hηst (fun _ => 1) (fun _ => zero_lt_one)
    (fun m _ => Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SimplicialCriterion.exists_weightedOrderSum_eq_intCast (hL.fin K F D V hG η hηV) m)
    (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SimplicialCriterion.two_le_ncard_components_of_not_isSimplicial (hL.fin K F D V hG η hηV) (hL.prim K F D V hG η hηV) hηns)
  obtain ⟨hJ, hJm, hJc, hDt⟩ := hDN N₀ hN₀ (dvd_refl _)
  have hsncJ : ∀ R ∈ V, IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R →
      (1 : K) ∈ starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀ R := by
    intro R hRV hsnc
    by_cases hRη : R ≤ η
    · exfalso
      have htop := (hL.snc K F D V hG R hRV).1 hsnc
      exact hηns (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SimplicialCriterion.isSimplicial_of_monomialLattice_eq_top hRη (boundaryMonoid_subset_of_le hI hV hπV hRV hηV hRη) htop)
    · exact one_mem_starIdeal_of_not_le hRη (apply_subset_of_isCoherentIdeal hI hV hπV hRV)
  have hGW : IsGoodChartSpace p F D (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀)) :=
    hL.goodSet_normalizedBlowup K F D V _ hG hJc hJ hJm
  have hW : IsNormalVariety (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀)) := hGW.2.2.1
  have hπW : IsCoherentIdeal (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀))
      (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) :=
    BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors hGW
  have hoff : ∀ R ∈ V, ¬ R ≤ η →
      R ∈ normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀) := fun R hR hRη =>
    (hN.of_princ hV hJ hR).2 ⟨1, starIdeal_eq_spanIn_one_of_not_le hRη (apply_subset_of_isCoherentIdeal hI hV hπV hR)⟩
  have hnoold : ∀ R ∈ V,
      R ∈ normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀) → ¬ R ≤ η := by
    intro R hRV hRW hle
    obtain ⟨-, -, ρ, -, -, -, -, -, -, ζ, c, -, hζ, hcomps, -⟩ := hDt R hRV hle R hRW (VarietyProperties.dominates_refl R)
    have hm : ζ ∈ components (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀))
        (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
      rw [hcomps]; exact Set.mem_insert _ _
    exact hζ (mem_of_le_of_mem_inter hVr hV hW hRV hRW hm.1 hm.2.1)
  have hover : LiesOver (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀)) V :=
    (hN.var hV hJ).2.1.1
  have hsub : minNonSimplicialStrata (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀))
      (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ⊆
      minNonSimplicialStrata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) := by
    rintro R' ⟨⟨hR'W, hR'st⟩, hR'ns, hR'min⟩
    by_cases hR'V : R' ∈ V
    · have hR'η := hnoold R' hR'V hR'W
      have heq := components_eq_of_not_le (π := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) hVr hV hW hoff hR'V hR'W hR'η
      refine ⟨⟨hR'V, hR'st⟩, fun h => hR'ns ((isSimplicial_congr heq).2 h), fun ρ hρ hle hne => ?_⟩
      obtain ⟨hρV, hρst⟩ := hρ
      have hρη : ¬ ρ ≤ η := fun h => hR'η (hle.trans h)
      have hρW := hoff ρ hρV hρη
      exact (isSimplicial_congr (components_eq_of_not_le hVr hV hW hoff hρV hρW hρη)).1 (hR'min ρ ⟨hρW, hρst⟩ hle hne)
    · exfalso
      obtain ⟨R, hRV, hd⟩ := hover R' hR'W
      have hRη : R ≤ η := by
        by_contra hRη
        have hRW := hoff R hRV hRη
        have := hVr.dom_eq hW hRW hR'W (VarietyProperties.isLocalSubalgebra_of_mem hB hW hR'W) hd (VarietyProperties.dominates_refl R')
        exact hR'V (this ▸ hRV)
      obtain ⟨-, hmono, ρ, hρV, hRρ, hR'ρ, hρη, hρst, hηρ, ζ, c, hc, hζ, hcomps, hord⟩ :=
        hDt R hRV hRη R' hR'W hd
      have hρW := hoff ρ hρV hρη
      have hne : ρ ≠ R' := fun h => hR'V (h ▸ hρV)
      have hsimp := hR'min ρ ⟨hρW, hρst⟩ hR'ρ hne
      exact hR'ns (isSimplicial_of_components_eq_insert hVr Desingularization.CommutativeAlgebraAndCones.RationalCones.starSubdivisionFiniteIndexIff hV hW (fun R hR => apply_subset_of_isCoherentIdeal hI hV hπV hR)
        (fun R hR R' hR' h => boundaryMonoid_subset_of_le hI hV hπV hR hR' h) (fun R hR R' hR' h => boundaryMonoid_subset_of_le hI hW hπW hR hR' h)
        (fun ξ hp hc => hL.ordF K (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ξ hp hc) hoff hRV hR'W
        (hL.fin K F D V hG R hRV) (hL.fin K F D _ hGW R' hR'W)
        (hMD K F D V _ hG hGW hJ hJc R hRV R' hR'W hd) (hL.gen K F D V hG R hRV ρ hρV hRρ)
        hρV hRρ hρη hηρ hRη hc hζ hcomps hord hmono hsimp)
  refine ⟨_, hJ, hJm, hJc, hGW, Set.ssubset_iff_subset_ne.2 ⟨hsub, fun h => ?_⟩, hsncJ⟩
  have : η ∈ minNonSimplicialStrata (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η (fun _ => 1) N₀))
      (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) :=
    h ▸ hηmem
  exact hnoold η hηV this.1.1 le_rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
