import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorsorChartUnitMulPow
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToroidalWeightIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.WittVectorInstances
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialFactorization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
universe u

theorem torsorMonomialFactorization_of_toricChartIsLogRegular (k : Type u) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hTT : RadiusTorsorRestrictMemSpecOfMemChart k)
    (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k) (hG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular k) (hToricBaseChange : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartBaseChange k) :
    EquivariantSlice.ForallFrobeniusLiftBase k fun _ t => EquivariantSlice.TorsorMonomialFactorization k t := by
  intro p _ κ _ _ red ee mt sb t ph hW0 hpu K K' _ _ _ _ _ _ _ _ j F hsc W Vt Nn Dd r T F' mp hS R' hR' m hm
  have hFp : F.p = p := by
    by_contra hne
    exact F.p_nonunit (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.isUnit_natCast_of_prime_ne hW0 F.p F.p_prime hne)
  obtain ⟨hW, hVW, hVne, hVinv, hgoodV, hr, hTH, hTor, -, -, -⟩ := hS
  obtain ⟨htr, hadj, hX, hπ, -, -, -, -⟩ := hTor
  have hH : RadiusTorsorHypotheses F W Vt Nn Dd r := ⟨hW, hVW, hVne, hVinv, hr, hTH⟩
  rw [hX] at hR'
  obtain ⟨A, m₁, m₂, hTD, hR'A⟩ := id hR'
  have hRA : comapBase R' ∈ spec A := hTT K j F W Vt Nn Dd r hH K' T htr hadj R' hR' A m₁ m₂ hTD hR'A
  set R := comapBase (K := K) R' with hRdef
  have hRV : R ∈ Vt := hTD.2.2.1 hRA
  obtain ⟨J, ⟨hJ, -, -⟩, hWeq⟩ := hW
  have hOver : ∀ R₁ ∈ Vt, ∃ R₂ ∈ F.X, Dominates R₁ R₂ := fun R₁ hR₁ => by
    have h := hVW.1 hR₁
    rw [hWeq] at h
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := h
    exact ⟨R₂, hR₂, hd⟩
  obtain ⟨⟨C0⟩, g, hg⟩ := hgoodV R hRV
  have C : LogCoordinates R (spanIn R {g}) := hg ▸ C0
  have hgR : g ∈ R := by
    have h1 : g ∈ pullback F.X F.π R := by
      rw [hg]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, (one_mul g).symm⟩
    refine ToricExtensionRegularity.spanIn_subset_self ?_ h1
    rintro f ⟨R₀, hR₀, hd, hf⟩
    exact hd.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.idealSheaf_subset_of_isCoherentIdeal F.var F.idl hR₀ hf)
  have hpg : (p : K) ∈ spanIn R {g} := by
    rw [← hg]
    obtain ⟨R₀, hR₀, hd₀⟩ := hOver R hRV
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀, hFp ▸ F.pπ R₀ hR₀⟩
  have htg : ∀ i, algebraMap k K (t i) ∈ spanIn R {g} := fun i => by
    rw [← hg]
    obtain ⟨R₀, hR₀, hd₀⟩ := hOver R hRV
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀, hsc R₀ hR₀ i⟩
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨⟨n₁, hn₁, hN₁⟩, ⟨n₂, hn₂, hD₂⟩⟩ := hTH.2.2.2.2.2 R hRV
  obtain ⟨hNm, hDm⟩ := hTD.2.2.2.2.2.2.2 R hRA
  have key : ∀ {m n : K}, m ∈ A → n ∈ boundaryMonoid (pullback F.X F.π) R → spanIn R {m} = spanIn R {n} →
      m ≠ 0 ∧ spanIn R {g} ⊆ radicalIn R {m} := by
    intro m n hmA hn hmn
    refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · have : n ∈ spanIn R {m} := by
        rw [hmn]; exact (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨1, R.one_mem, (one_mul n).symm⟩
      obtain ⟨c, -, hc⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R)).1 this
      exact hn.2.1 (by rw [hc, h0, mul_zero])
    · rw [← hg] at hx
      have := hn.2.2 hx
      unfold radicalIn at this ⊢; rw [hmn]; exact this
  obtain ⟨hm₁0, hm₁g⟩ := key hTD.2.2.2.1 hn₁ (hNm.symm.trans hN₁)
  obtain ⟨hm₂0, hm₂g⟩ := key hTD.2.2.2.2.1 hn₂ (hDm.symm.trans hD₂)
  have hdom : Dominates (comapBase R') R := ⟨le_rfl, fun _ h => h⟩
  have hgpull : algebraMap K K' g ∈ pullback F'.X F'.π R' := by
    refine Submodule.subset_span ⟨R', by rw [hX]; exact hR', ⟨le_rfl, fun _ h => h⟩, ?_⟩
    rw [hπ R' (by rw [hX]; exact hR')]
    refine Submodule.subset_span ⟨g, ⟨R, hRV, hdom, ?_⟩, rfl⟩
    rw [hg]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, (one_mul g).symm⟩
  have hgm : algebraMap K K' g ∈ radicalIn R' {m} := hm.2.2 hgpull
  by_cases hgU : IsUnitIn R g
  · have hgU' : IsUnitIn R' (algebraMap K K' g) := ⟨hdom.1 hgU.1, by simpa using hgU.2.1, by
      rw [← map_inv₀]; exact hdom.1 hgU.2.2⟩
    have h1 : (1 : K') ∈ radicalIn R' {m} := by
      obtain ⟨-, n, hn⟩ := hgm
      refine ⟨R'.one_mem, n, ?_⟩
      obtain ⟨c, hc, hce⟩ := (MinimalExponents.mem_spanIn_singleton_iff (R := R')).1 hn
      refine (MinimalExponents.mem_spanIn_singleton_iff (R := R')).2 ⟨(algebraMap K K' g)⁻¹ ^ n * c,
        R'.mul_mem (R'.pow_mem hgU'.2.2 n) hc, ?_⟩
      rw [mul_assoc, ← hce, ← mul_pow, inv_mul_cancel₀ hgU'.2.1, one_pow]
    refine ⟨m, isUnitIn_of_one_mem_radicalIn hm.1 h1, 1, 0, ?_⟩
    simp
  · exact exists_unit_mul_pow_of_mem_spec_torsorChart hB hE hG hToricBaseChange hW0 hpu hRA hTD.1 hgR hpg htg C hgU (hAR hTD.2.2.2.1) hm₁0
      hm₁g (hAR hTD.2.2.2.2.1) hm₂0 hm₂g hr htr hadj hR'A hdom m hm.1 hm.2.1 hgm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialFactorization
