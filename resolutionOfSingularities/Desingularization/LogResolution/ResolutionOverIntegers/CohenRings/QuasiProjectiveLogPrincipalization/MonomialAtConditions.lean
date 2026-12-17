import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PullToExtensionIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Set
open Classical
universe u

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.BoundaryIdealIsStable : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i, IsStableOnCube V tb B T i (T.X' i).F.π

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.GeneratorIdealIsStable : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i, IsStableOnCube V tb B T (i+1) (cubeVariableIdeal T i)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.StableOfPullToExtension : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i a, IsStableOnCube V tb B T i a → IsStableOnCube V tb B T (i+1) (pullToExtension (T.X' i).F.X a)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.MonomialAtBoundaryOfMonomialAtOne : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i (s : CubeStableModel V tb B T i) (w : CubeNormSphere T i), IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 (T.X' i).F.π w.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.MonomialAtCoordinateOfMonomialAtOne : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i (s : CubeStableModel V tb B T i) (l : Fin i) (w : CubeNormSphere T i), IsSeenMonomiallyAt (T.X' i).F s.1 unitIdeal w.1 →
        IsSeenMonomiallyAt (T.X' i).F s.1 (coordIdeal T i l) w.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.MonomialAtPullToExtension : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i (s : CubeStableModel V tb B T i) J, IsStableOnCube V tb B T i J → ∀ w : CubeNormSphere T (i+1),
        IsSeenMonomiallyAt (T.X' i).F s.1 J (restrictToSubfield w.1) → IsSeenMonomiallyAt (T.X' (i+1)).F (pullToExtension (T.X' i).F.X s.1) (pullToExtension (T.X' i).F.X J) w.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.MonomialAtTrans : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i (s t : CubeStableModel V tb B T i) J, IsStableOnCube V tb B T i J → ∀ w : CubeNormSphere T i,
        IsSeenMonomiallyAt (T.X' i).F t.1 s.1 w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 J w.1 → IsSeenMonomiallyAt (T.X' i).F t.1 J w.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.MonomialAtLeftFactorOfMonomialAtMul : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i (s : CubeStableModel V tb B T i) a b, IsStableOnCube V tb B T i a → IsStableOnCube V tb B T i b → ∀ w : CubeNormSphere T i,
        IsSeenMonomiallyAt (T.X' i).F s.1 (idealMul a b) w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 a w.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.MonomialAtOfLogRatioLevelSet : Prop := FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B →
      ∀ i (s : CubeStableModel V tb B T i) (a b J J' : StableRationalIdeal V tb B T i) (w : CubeNormSphere T i),
        IsSeenMonomiallyAt (T.X' i).F s.1 a.J w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 b.J w.1 →
        (∀ w', logNorm a w' - logNorm b w' = logNorm a w - logNorm b w → logNorm J w' = logNorm J' w') →
        IsSeenMonomiallyAt (T.X' i).F s.1 J.J w.1 → IsSeenMonomiallyAt (T.X' i).F s.1 J'.J w.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.baseGermConditions_of_stable_of_monomialAt (hpi : BoundaryIdealIsStable k p κ red sb tb φ) (hmu : GeneratorIdealIsStable k p κ red sb tb φ) (hpl : StableOfPullToExtension k p κ red sb tb φ)
    (hps : MonomialAtBoundaryOfMonomialAtOne k p κ red sb tb φ) (hcr : MonomialAtCoordinateOfMonomialAtOne k p κ red sb tb φ) (hup : MonomialAtPullToExtension k p κ red sb tb φ) (htr : MonomialAtTrans k p κ red sb tb φ) (hmd : MonomialAtLeftFactorOfMonomialAtMul k p κ red sb tb φ)
    (hlo : MonomialAtOfLogRatioLevelSet k p κ red sb tb φ) : BaseGermConditions k p κ red sb tb φ := by
  intro hR K _ _ _ O _ _ _ V B T hV hB
  have := hasBoundaryVariety_of_frobeniusLiftBase hR
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ k red eb nb sb tb φ hR
  have hCy : UntiltFieldIsValued V := hV.2.2.1
  have hAC : MonicPolynomialsHaveRoots V := hV.1
  have hts := isTranscendentalTowerStep T
  have hFi : ∀ i, FaithfulSMul k (T.Kf i) := faithfulSMul_field T
  have hmul : ∀ i (s : CubeStableModel V tb B T i) (a b : IdealSheaf k (T.Kf i)), IsStableOnCube V tb B T i a → IsStableOnCube V tb B T i b → ∀ w : CubeNormSphere T i,
      (IsSeenMonomiallyAt (T.X' i).F s.1 (idealMul a b) w.1 ↔ IsSeenMonomiallyAt (T.X' i).F s.1 a w.1 ∧ IsSeenMonomiallyAt (T.X' i).F s.1 b w.1) := by
    intro i s a b ha hb w
    have := hFi i
    refine ⟨fun h => ⟨hmd hR K O V B T hV hB i s a b ha hb w h,
      hmd hR K O V B T hV hB i s b a hb ha w (by rw [idealMul_comm]; exact h)⟩,
      fun h => isSeenMonomiallyAt_idealMul (HasBoundaryVarietyAxioms.valuation_point (k := k)) (HasBoundaryVarietyAxioms.model (k := k)) (T.X' i).F (isAdmissibleIdeal_of_isStableOn _ s.2) a b w.2 ha.1 hb.1 h.1 h.2⟩
  exact
    { cpt := fun i => by have := hFi i; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms.compactSpace_normSphere (HasBoundaryVarietyAxioms.lCompact (k := k)) (T.X' i).F
      t2 := fun i => by have := hFi i; exact hausdorffSpace_normSphere (HasBoundaryVarietyAxioms.lCompact (k := k)) (T.X' i).F
      res_L := fun i w => restrictToSubfield_mem_normSphere (hts i) w
      res_cont := fun i => continuous_restrictToSubfield (hts i)
      lg_cont := fun i a => by have := hFi i; exact continuous_log_idealNorm_div (HasBoundaryVarietyAxioms.model (k := k)) (T.X' i).F (isAdmissibleIdeal_of_isStableOn _ a.hJ) a.D
      stab_one := fun i => isStableOnCube_unitIdeal T hR hCy i
      stab_pi := hpi hR K O V B T hV hB
      stab_mu := hmu hR K O V B T hV hB
      stab_mul := fun i a b ha hb => (isStableOnCube_idealMul_and_idealAdd T hR hFN hCy hAC hB.1 i a b ha hb).1
      stab_add := fun i a b ha hb => (isStableOnCube_idealMul_and_idealAdd T hR hFN hCy hAC hB.1 i a b ha hb).2
      stab_pow := fun i a n ha => isStableOnCube_idealPow T hR hCy i a n ha
      stab_pull := hpl hR K O V B T hV hB
      norm_pos := fun i a ha w => by
        have := hFi i
        exact ⟨idealNorm_pos_of_isAdmissibleIdeal (HasBoundaryVarietyAxioms.model (k := k)) (T.X' i).F (isAdmissibleIdeal_of_isStableOn _ ha) w.2,
          (idealNorm_mul_add_pow_and_le_one (HasBoundaryVarietyAxioms.valuation_point (k := k)) (T.X' i).F ha.1 ha.1 w.2).2.2.2⟩
      norm_one := fun i w => by have := hFi i; exact idealNorm_unitIdeal_of_mem_normSphere (HasBoundaryVarietyAxioms.idls (k := k)) (HasBoundaryVarietyAxioms.valuation_point (k := k)) (T.X' i).F w.2
      norm_mul := fun i a b ha hb w => by have := hFi i; exact (idealNorm_mul_add_pow_and_le_one (HasBoundaryVarietyAxioms.valuation_point (k := k)) (T.X' i).F ha.1 hb.1 w.2).1
      norm_add := fun i a b ha hb w => by have := hFi i; exact (idealNorm_mul_add_pow_and_le_one (HasBoundaryVarietyAxioms.valuation_point (k := k)) (T.X' i).F ha.1 hb.1 w.2).2.1
      norm_pow := fun i a n ha w => by
        have := hFi i; exact (idealNorm_mul_add_pow_and_le_one (HasBoundaryVarietyAxioms.valuation_point (k := k)) (T.X' i).F ha.1 ha.1 w.2).2.2.1 n
      norm_pull := fun i a ha w => idealNorm_pullToExtension_eq (hts i) ha.1 w
      ps_sub := fun i s J _ w h => by have := hFi i; exact isSeenMonomiallyAt_unitIdeal_of_isSeenMonomiallyAt (T.X' i).F s.1 J w.2 h
      ps_idl := fun i s w h => by
        have := hFi i
        exact isSeenMonomiallyAt_self_of_unitIdeal (HasBoundaryVarietyAxioms.model (k := k)) (HasBoundaryVarietyAxioms.normalizedBlowupIsVariety (k := k)) (T.X' i).F s.1 (isAdmissibleIdeal_of_isStableOn _ s.2) w.2 h
      ps_pi := hps hR K O V B T hV hB
      ps_crd := hcr hR K O V B T hV hB
      ps_trans := htr hR K O V B T hV hB
      ps_mul := hmul
      ps_sup := fun i s a b ha hb w h1 h2 => by
        have := hFi i
        exact isSeenMonomiallyAt_idealAdd (HasBoundaryVarietyAxioms.valuation_point (k := k)) (HasBoundaryVarietyAxioms.model (k := k)) (T.X' i).F (isAdmissibleIdeal_of_isStableOn _ s.2) a b w.2 ha.1 hb.1 h1 h2
      ps_pow := fun i s a n ha hn w => by
        have := hFi i
        exact isSeenMonomiallyAt_idealPow_iff (T.X' i).F s.1 (IsStableOnCube V tb B T i) (fun a n ha => isStableOnCube_idealPow T hR hCy i a n ha)
          (fun a ha => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms.subset_of_isCoherentIdeal (T.X' i).F ha.1) (fun a b ha hb => hmul i s a b ha hb w) a n ha hn
      ps_loc := hlo hR K O V B T hV hB
      ps_up := hup hR K O V B T hV hB }
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
