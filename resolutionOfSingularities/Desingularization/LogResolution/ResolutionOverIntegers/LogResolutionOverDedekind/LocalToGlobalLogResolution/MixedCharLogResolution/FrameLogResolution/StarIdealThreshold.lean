import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupChartIsToricLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarSubdivisionCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartToric
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (πb) η → ℚ}

theorem exists_threshold_on_toricLogChart (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : StarSubdivisionChart.OrdIsMonoidValuation k) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T)
    (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k) (hCC : LogChartComponentsAreFacets k T) (hCF : LogChartFaceIsUnitFace k T) (hN : NormalizedBlowupProperties k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGS : StarSubdivisionChart.StarSubdivisionSetting T πb V η) (hBC : BlowupChartIsToricLogChart T πb V η) (hηV : η ∈ V) (hηS : IsStratum (πb) η)
    (hw : ∀ ξ, 0 < w ξ) (hint : ∀ m ∈ boundaryMonoid (πb) η, ∃ z : ℤ, weightedOrderSum V (πb) η w m = z)
    (hcard : 2 ≤ (components V (πb) η).ncard) {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hch : IsToricLogChart T (πb) A e Q y W a₀) (hAV : spec A ⊆ V) {R₀ : Subalgebra k K} (hR₀A : R₀ ∈ spec A)
    (hR₀η : R₀ ≤ η) (hpt : ∀ a ∈ Q, IsUnitIn R₀ (laurentMonomial e a) → a = 0)
    (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (πb), R₁ ≤ ρ → R₀ ≤ ρ) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R₂ ∈ spec A, R₂ ≤ η →
      components V (πb) R₂ = components V (πb) R₀ →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (πb) η w N), Dominates R' R₂ → IsStarSubdivisionChartOver πb V η w N R₂ R' := by
  obtain ⟨D⟩ := StarSubdivisionChart.logChartData_nonempty hI hL hCG hMonomialUnitLogCoord hCC hGS hηV hw hint hcard hch hAV hR₀A hR₀η hpt
  obtain ⟨N₀, hN₀, cc, hcc, ψ₀, hψ, hThresholdBound⟩ := hStarSubdivisionNormalFan r Q (Fin D.n) D.φ D.wt hch.2.1 D.memQ D.pointed D.inj
    D.facet D.wnn D.two D.face D.integ
  refine ⟨N₀, hN₀, fun N hNpos hdvd R₂ hR₂A hR₂η hcomp R' hR'N hdom => ?_⟩
  obtain ⟨Γ, hΓfin, hΓ, hcov, hface⟩ := hThresholdBound N hNpos hdvd
  have hJ := StarSubdivisionChart.isCoherentIdeal_starIdeal hB hVar hI hL hCG hMonomialUnitLogCoord hGS hηV hηS hw hcard N
  have hGen := StarSubdivisionChart.isGeneratedOn_starIdeal hI hL hCG hMonomialUnitLogCoord hGS hηV hηS hw hch hAV hR₀A hR₀η hU (N := N) (Γ := Γ)
    (fun g hg => ⟨(hΓ g hg).1, by rw [D.wsumE g (hΓ g hg).1]; exact (hΓ g hg).2⟩)
    (fun a ha h => hcov a ha (by rw [← D.wsumE a ha]; exact h))
  have hpt₂ := StarSubdivisionChart.eq_zero_of_isUnitIn_of_components_subset hL hCC hGS hch hAV hR₀A hR₂A hpt (fun x hx => by rw [hcomp]; exact hx)
  have hne : (components V (πb) η).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨hgood, hmono, hrest⟩ := isLogRegular_and_components_of_dominates hB hVar hI hL hCG hMonomialUnitLogCoord hCC hCF hN hBC hGS hJ (one_mem_starIdeal_of_not_le hGS N) hch hAV hR₂A hR₂η
    (StarSubdivisionChart.one_notMem_boundaryIdeal_of_le hL hGS (hAV hR₂A) hR₂η hne) hpt₂
    (D.ofComponentsEq hcomp) hcc hψ hΓfin (fun g hg => (hΓ g hg).1) hGen hface hR'N hdom
  exact ⟨hgood, hmono, hrest⟩
end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (πb) η → ℚ}

theorem exists_threshold_of_components_eq (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : StarSubdivisionChart.OrdIsMonoidValuation k)
    (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k) (hCC : LogChartComponentsAreFacets k T) (hCF : LogChartFaceIsUnitFace k T) (hN : NormalizedBlowupProperties k)
    (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGS : StarSubdivisionChart.StarSubdivisionSetting T πb V η) (hBC : BlowupChartIsToricLogChart T πb V η) (hηV : η ∈ V)
    (hηS : IsStratum (πb) η) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ boundaryMonoid (πb) η, ∃ z : ℤ, weightedOrderSum V (πb) η w m = z)
    (hcard : 2 ≤ (components V (πb) η).ncard) (C : Set (Subalgebra k K)) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R, R ∈ V → R ≤ η → components V (πb) R = C →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (πb) η w N), Dominates R' R → IsStarSubdivisionChartOver πb V η w N R R' := by
  have hne : (components V (πb) η).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hex : ∀ i : {R : Subalgebra k K // R ∈ V ∧ R ≤ η ∧ components V (πb) R = C},
      ∃ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
        (W : Fin d → K) (a₀ : Fin r → ℤ), IsToricLogChart T (πb) A e Q y W a₀ ∧ spec A ⊆ V ∧ i.1 ∈ spec A ∧
        (∀ a ∈ Q, IsUnitIn i.1 (laurentMonomial e a) → a = 0) ∧
        (∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (πb), R₁ ≤ ρ → i.1 ≤ ρ) :=
    fun i => hGS.chartAt i.1 i.2.1 i.2.2.1
  choose A r c d e Q y W a₀ hA using hex
  obtain ⟨s, hsfin, hcov⟩ := hVar.subcover (fun i => spec (A i)) hGS.var
    (fun i => isOpenSubspace_spec (hA i).1.1 (hA i).2.1)
  obtain ⟨n, hn, hP⟩ := exists_pos_forall_dvd_of_finite (fun i N => ∀ R₂ ∈ spec (A i), R₂ ≤ η →
      components V (πb) R₂ = components V (πb) i.1 →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (πb) η w N), Dominates R' R₂ → IsStarSubdivisionChartOver πb V η w N R₂ R') s hsfin
    (fun i _ => exists_threshold_on_toricLogChart hB hVar hI hL hCG hMonomialUnitLogCoord hCC hCF hN hStarSubdivisionNormalFan hGS hBC hηV hηS hw hint hcard
      (hA i).1 (hA i).2.1 (hA i).2.2.1 i.2.2.1 (hA i).2.2.2.1 (hA i).2.2.2.2)
  refine ⟨n, hn, fun N hNpos hdvd R hRV hRη hRC R' hR'N hdom => ?_⟩
  have hRi : R ∈ ⋃ i, spec (A i) := Set.mem_iUnion.mpr ⟨⟨R, hRV, hRη, hRC⟩, (hA _).2.2.1⟩
  rw [hcov] at hRi
  obtain ⟨i, hi, hRAi⟩ := Set.mem_iUnion₂.mp hRi
  exact hP i hi N hNpos hdvd R hRAi hRη (hRC.trans i.2.2.2.symm) R' hR'N hdom
end

theorem exists_starIdeal_isStarSubdivisionChartOver (k : Type u) [CommRing k] (T : EtaleChartStructure k) (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : StarSubdivisionChart.OrdIsMonoidValuation k)
    (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k) (hCC : LogChartComponentsAreFacets k T) (hCF : LogChartFaceIsUnitFace k T)
    (hN : NormalizedBlowupProperties k) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) {K : Type u} [Field K] [Algebra k K]
    [FaithfulSMul k K] (πb : IdealSheaf k K) (V : PointSpace k K) (η : Subalgebra k K) (hGS : StarSubdivisionChart.StarSubdivisionSetting T πb V η) (hBC : BlowupChartIsToricLogChart T πb V η) (hηV : η ∈ V)
    (hηS : IsStratum πb η) (w : components V πb η → ℚ) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ boundaryMonoid πb η, ∃ z : ℤ, weightedOrderSum V πb η w m = z) (hcard : 2 ≤ (components V πb η).ncard) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N →
      IsCoherentIdeal V (starIdeal V πb η w N) ∧ (∀ R ∈ V, IsMonomialIdealAt πb (starIdeal V πb η w N) R) ∧
      ∀ R ∈ V, R ≤ η → ∀ R' ∈ normalizedBlowup V (starIdeal V πb η w N), Dominates R' R → IsStarSubdivisionChartOver πb V η w N R R' := by
  have hsub := StarSubdivisionChart.boundaryIdeal_subset hGS
  have hcls : ((fun R => components V (πb) R) '' {R | R ∈ V ∧ R ≤ η}).Finite := by
    apply ((hGS.strata).image (fun R => components V (πb) R)).subset
    rintro C ⟨R, ⟨hRV, -⟩, rfl⟩
    obtain ⟨ρ, hρV, hRρ, hρS, -, hρc⟩ := hGS.face R hRV 1 (one_mem_boundaryMonoid (hsub _))
    refine ⟨ρ, ⟨hρV, hρS⟩, ?_⟩
    ext ξ
    constructor
    · intro hξ; exact ⟨hξ.1, hRρ.trans hξ.2.1, hξ.2.2⟩
    · intro hξ; exact ⟨hξ.1, (hρc ξ hξ).mpr (StarSubdivisionChart.ord_one hL hGS hξ.1 hξ.2.2), hξ.2.2⟩
  obtain ⟨N₀, hN₀, hP⟩ := exists_pos_forall_dvd_of_finite (fun C N => ∀ R, R ∈ V → R ≤ η → components V (πb) R = C →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (πb) η w N), Dominates R' R → IsStarSubdivisionChartOver πb V η w N R R') _ hcls
    (fun C _ => exists_threshold_of_components_eq hB hVar hI hL hCG hMonomialUnitLogCoord hCC hCF hN hStarSubdivisionNormalFan hGS hBC hηV hηS hw hint hcard C)
  refine ⟨N₀, hN₀, fun N hNpos hdvd => ⟨StarSubdivisionChart.isCoherentIdeal_starIdeal hB hVar hI hL hCG hMonomialUnitLogCoord hGS hηV hηS hw hcard N,
    fun R _ => isMonomialIdealAt_starIdeal V (πb) η w N R, fun R hRV hRη R' hR'N hdom => ?_⟩⟩
  exact hP _ ⟨R, ⟨hRV, hRη⟩, rfl⟩ N hNpos hdvd R hRV hRη rfl R' hR'N hdom

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartToric
