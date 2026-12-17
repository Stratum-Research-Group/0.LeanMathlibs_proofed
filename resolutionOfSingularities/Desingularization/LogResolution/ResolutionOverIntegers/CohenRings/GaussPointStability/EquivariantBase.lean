import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableIdealGaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHull
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump.baseIsEquivariant_of_isEquivariantOfStableOnBlowup [IsLocalRing k] (hIsEquivariantOfStableOnBlowup : IsEquivariantOfStableOnBlowup k) (hN : NormalizedBlowupProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k)
    (hTo : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hP : ValuativePointProperties k) : BaseIsEquivariant k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hAC hCy F₀ N X' hbase hbig
  have e : ∀ R ∈ X'.F.X, pullback X'.F.X X'.F.π R = X'.F.π R := fun R hR =>
    CoherentIdeal.pullback_self_eq hB hG hV X'.F.var X'.F.idl hR
  have hid : IsCoherentIdeal X'.F.X (unitIdeal : IdealSheaf k K') := ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal _
  have hone : X'.F.IsAdmissibleIdeal X'.F.X unitIdeal := by
    refine ⟨hid, isHomogeneousIdeal_of_zero X'.F hid, fun R _ f hf => ?_⟩
    have hfR := MonomialHull.pullback_subset X'.F.var X'.F.idl R hf
    exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
  have h1 : ∀ P : UntiltPoint V k K' t, P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X → untiltIdealNorm X'.F.X unitIdeal P = 1 := by
    intro P hPt
    obtain ⟨w, hw⟩ := hTo mt t K' p O V hCy P
    rw [untiltIdealNorm_eq_idealNorm_of_liesOver hw]
    obtain ⟨R, hR, hc⟩ := (mem_boundaryTube_of_liesOver hw hPt).1.2.2
    exact ((hP.norm_ops X'.F.var hid hid ⟨R, hR, hc⟩).2.2.2.2.2.2 R hR hc).mpr R.one_mem
  have hstab : IsStableOn V t (some N) X' X'.F.X X'.F.X unitIdeal :=
    ⟨hone.1, hone.2.1, hone.2.2, fun P hPt Q hM => by rw [h1 P hPt, h1 Q hM.2.1]⟩
  have hop : IsOpenSubspace X'.F.X (normalizedBlowup X'.F.X unitIdeal) := by
    rw [ToricResolution.SimplicialReduction.normalizedBlowup_unitIdeal hN hB X'.F.var]; exact CoherentIdeal.isOpenSubspace_self hV X'.F.var
  have hgood : ∀ R ∈ X'.F.X, IsLogRegular (pullback X'.F.X X'.F.π) R := fun R hR => by
    unfold IsLogRegular; rw [e R hR]; exact X'.good R hR
  exact (hIsEquivariantOfStableOnBlowup K K' p O V κ red eB mt sB t φB hBlowupModel hAC hCy F₀ (some N) 0 X' hbase unitIdeal X'.F.X hone hop ⟨⊤, hV.top X'.F.var⟩
    X'.F.inv hgood hstab).1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableBump
