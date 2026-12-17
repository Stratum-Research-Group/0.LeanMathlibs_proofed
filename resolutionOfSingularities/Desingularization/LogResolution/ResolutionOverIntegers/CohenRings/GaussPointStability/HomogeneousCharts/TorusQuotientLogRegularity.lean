import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.NormalHomogeneousChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularityOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PullbackSpan
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem existsInvariantChartOfTorusDescent_of_gradingProperties (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsInvariantChartOfTorusDescent k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  obtain ⟨-, -, -, ⟨hp, hsc⟩, -, -, -, hr, hv, -, -, -, -, -, -, -, hsnc, -⟩ := id H
  have hsc'' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase hB hsc X''
  have hT := TranscendentalLastCoordinate.transcendental_last_var X' X'' hv
  refine ⟨HomogeneousNormalChart.not_isUnit_natCast H, ?_⟩
  intro R hR
  obtain ⟨E, c, h₀, hE, hEi, hRE, hEV, huE, hfE, hh₀, hTE, hpg⟩ := HomogeneousNormalChart.exists_isNormalAffineChart_isHomogeneous_mem_spec hB hG hI H R hR
  have hff : algebraMap K' K'' (algebraMap K K' h₀) = algebraMap K K'' h₀ := by
    rw [← IsScalarTower.algebraMap_apply]
  have hERle : ∀ R₁ ∈ spec E, IsLocalSubalgebra R₁ ∧ E ≤ R₁ := fun R₁ h =>
    ⟨(hB.spec_iff.mp h).1, (hB.spec_iff.mp h).2.1⟩
  have hpiE : ∀ R₁ ∈ spec E, pullback X''.F.X X''.F.π R₁ = spanIn R₁ {algebraMap K' K'' (algebraMap K K' h₀)} := by
    intro R₁ h
    obtain ⟨R₂, -, -, he⟩ := hpg R₁ (hERle R₁ h).1 (hERle R₁ h).2
    rw [hff]
    exact he
  refine ⟨E, c, algebraMap K K' h₀, hRE, hEV, ?_, ?_, ?_, ?_⟩
  · exact
    { tr := hT
      top := TranscendentalLastCoordinate.adjoin_last_var_eq_top X' X'' hv
      pos := hr
      chart := hE
      inv := TranscendentalLastCoordinate.isWeightInvariant_of_isHomogeneous X'' hv hEi
      unit := huE
      f_mem := by rw [hff]; exact hfE
      f_ne := (map_ne_zero _).mpr hh₀
      T_mem := hTE
      T_div := fun R₁ h => HomogeneousNormalChart.exists_pow_mem_spanIn_of_mem_pullback hB hV H R₁ (hEV h) _ (by rw [hpiE R₁ h]; exact Submodule.subset_span rfl)
      p_mem := fun R₁ h => by
        obtain ⟨R₂, hR₂, hd₂, he⟩ := hpg R₁ (hERle R₁ h).1 (hERle R₁ h).2
        rw [hff, ← he]
        apply Submodule.subset_span
        refine ⟨R₂, hR₂, hd₂, ?_⟩
        have := X''.F.pπ R₂ hR₂
        rwa [X''.pEq, hp] at this
      snc := fun R₁ h => by
        have h1 := (hsnc R₁ (hEV h)).1
        have h2 : principalIdeal (algebraMap K' K'' (algebraMap K K' h₀)) R₁ = pullback X''.F.X X''.F.π R₁ := (hpiE R₁ h).symm
        unfold IsSncAt at h1 ⊢
        rw [h2]
        exact h1 }
  · intro R₁ h i
    rw [← hpiE R₁ h]
    obtain ⟨R₂, hR₂, hd₂, -⟩ := hpg R₁ (hERle R₁ h).1 (hERle R₁ h).2
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.algebraMap_mem_pullback_of_dominates hR₂ hd₂ (hsc'' R₂ hR₂) i
  · intro R₁ h
    exact TranscendentalLastCoordinate.weightIdealProduct_eq_weightIdealRangeProduct X''.F.G T (fun w => TranscendentalLastCoordinate.weightIdeal_eq_of_mem_spec hB hG X'' hv hT hEi h w) r
  · intro R₁ h R'' hR''
    obtain ⟨R₀, hR₀, j, -, -, A', -, hR''A', hdom⟩ := hR''
    rw [Set.mem_singleton_iff] at hR₀
    subst hR₀
    have hl'' : IsLocalSubalgebra R'' := (hB.spec_iff.mp hR''A').1
    have hER'' : E ≤ R'' := (hERle R₀ h).2.trans hdom.1
    obtain ⟨R₂, hR₂, hd₂, he⟩ := hpg R'' hl'' hER''
    refine ⟨by rw [hff]; exact he, ?_⟩
    exact HomogeneousNormalChart.pullback_comapBase_eq_spanIn hB hV hI H hl'' (hEV h) hdom hR₂ hd₂ hh₀ he

theorem blowupIsLogRegular_of_blowupIsLogRegularOnInvariantChart (hBr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsInvariantChartOfTorusDescent k) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.BlowupIsLogRegularOnInvariantChart k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupIsLogRegular k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H R hR
  obtain ⟨R₀, hR₀, j, hj, hj0, A', hA', hRA', hdom⟩ := hR
  obtain ⟨hK, hch⟩ := hBr K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  obtain ⟨E, c, f, hR₀E, -, hTS, hNn, hIS, hblow⟩ := hch R₀ hR₀
  have hIS₀ := hIS R₀ hR₀E
  have hRn : R ∈ normalizedBlowup {R₀} (weightIdealRangeProduct (K' := K') T r) :=
    ⟨R₀, rfl, j, hIS₀ ▸ hj, hj0, A', by rw [← hIS₀]; exact hA', hRA', hdom⟩
  obtain ⟨hpu, -⟩ := hblow R₀ hR₀E R hRn
  have hgood := (hC p κ red e mt s t φ H.1 hK K' K'' T E r c f hTS hNn R₀ hR₀E R hRn).1
  unfold IsLogRegular at hgood ⊢
  have h2 : pullback X''.F.X X''.F.π R = principalIdeal (algebraMap K' K'' f) R := hpu
  rw [h2]
  exact hgood

theorem torusQuotientIsLogRegular_of_blowupIsLogRegularOnInvariantChart (hBr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.ExistsInvariantChartOfTorusDescent k) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.BlowupIsLogRegularOnInvariantChart k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusQuotientIsLogRegular k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H R hR
  obtain ⟨R'', hR'', rfl⟩ := hR
  obtain ⟨R₀, hR₀, j, hj, hj0, A', hA', hRA', hdom⟩ := hR''
  obtain ⟨hK, hch⟩ := hBr K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  obtain ⟨E, c, f, hR₀E, -, hTS, hNn, hIS, hblow⟩ := hch R₀ hR₀
  have hIS₀ := hIS R₀ hR₀E
  have hRn : R'' ∈ normalizedBlowup {R₀} (weightIdealRangeProduct (K' := K') T r) :=
    ⟨R₀, rfl, j, hIS₀ ▸ hj, hj0, A', by rw [← hIS₀]; exact hA', hRA', hdom⟩
  obtain ⟨-, hpd⟩ := hblow R₀ hR₀E R'' hRn
  have hgood := (hC p κ red e mt s t φ H.1 hK K' K'' T E r c f hTS hNn R₀ hR₀E R'' hRn).2
  unfold IsLogRegular at hgood ⊢
  have h2 : pullback X'.F.X X'.F.π (comapBase (K := K') R'') = principalIdeal f (comapBase (K := K') R'') := hpd
  rw [h2]
  exact hgood

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
