import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SliceCubeGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSlices
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
universe u

namespace DescentUnitLocus
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

def rationalPowerRatio {V : PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i : ℕ} (a b : StableRationalIdeal V t B T i) :
    RationalPowerRatio (T.X' i).F where
  num := { J := a.J, D := a.D, pos := a.hD, q := ⟨a.hJ.1, a.hJ.2.1, a.hJ.2.2.1⟩ }
  den := { J := b.J, D := b.D, pos := b.hD, q := ⟨b.hJ.1, b.hJ.2.1, b.hJ.2.2.1⟩ }

theorem unitLocusOfCube_eq_unitLocus {V : PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) (a b : StableRationalIdeal V t B T i)
    (W0 : PointSpace k (T.Kf (i+1))) : levelUnitLocus T i a b W0 = Slices.unitLocus (T.X' i).F W0 (rationalPowerRatio a b) (T.μ i) := rfl

theorem faithfulSMul_field {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} [FaithfulSMul k K] (T : CubeTower B.F) (i : ℕ) :
    FaithfulSMul k (T.Kf i) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (T.Kf i)]
  exact (algebraMap K (T.Kf i)).injective.comp (FaithfulSMul.algebraMap_injective k K)

theorem frame_succ_coords_eq_snoc {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ) :
    (T.X' (i+1)).v = Fin.snoc (fun l => algebraMap (T.Kf i) (T.Kf (i+1)) ((T.X' i).v l)) (T.μ i) := by
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · rw [Fin.snoc_last, T.v_last]
  · rw [Fin.snoc_castSucc, T.v_cast]

end
end DescentUnitLocus

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

theorem torusDescentHypothesesOnUnitLocus_of_frobeniusLiftBase [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ} {s : Fin e → k}
    {φ : k →+* k} (hB0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVar : VarietyProperties k) (hU : StrictNormalCrossingsSlice.UnitLocusIsHomogeneousOpen k) (hL : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k)
    {V : PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}
    (hBR : FrobeniusLiftBase k p κ red s t φ) (hG : BaseGermAxioms V t B T) (hGV : IsGoodPerfectValuation k p κ t V B) (hOK : IsAdmissibleBase k p t B) :
    TorusDescentHypothesesOnUnitLocus red s t φ V B T := by
  intro i a b W0 hW0 hne
  have := DescentUnitLocus.faithfulSMul_field T i
  have := DescentUnitLocus.faithfulSMul_field T (i+1)
  obtain ⟨Wp, hWp, hW0p, hinv0, hsnc0, heq0⟩ := hW0
  refine ⟨Wp, ?_⟩
  let Ξ : SncModelStructure (T.X' (i+1)).F := ⟨Wp, W0, hWp, hW0p, hne.mono (by intro R h; exact h.1), hinv0, hsnc0⟩
  obtain ⟨hop, hinv⟩ := hU (T.Kf i) (T.Kf (i+1)) i (T.X' i).F 1 (T.μ i) (T.X' (i+1)).F (DescentUnitLocus.rationalPowerRatio a b) Ξ one_pos
    (T.isCubeOf i)
  have hbase : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase B.F (some B.N) := ⟨B.N_pos, B.snc⟩
  have heq : IsEquivariant V t (some B.N) (T.X' (i+1)) (levelUnitLocus T i a b W0) :=
    (hL K (T.Kf (i+1)) p O V κ red e m s t φ hBR hGV.1 hGV.2.2.1 ⟨B.F, hOK.1, hOK.2.1, fun R hR => (B.snc R hR).2⟩ (some B.N) (i+1) (T.X' (i+1)) hbase Wp W0 hWp hW0p hinv0
      heq0).1 _ hop hinv
  have hloc : ∀ R ∈ W0, IsLocalSubalgebra R := by
    obtain ⟨J, -, hJ⟩ := hWp
    intro R hR
    have h := hW0p.1 hR
    rw [hJ] at h
    exact LogBlowupUnitLocus.isLocalSubalgebra_of_mem_normalizedBlowup hB0 h
  have hqa := hG.stab_pow i a.J b.D a.hJ
  have hqb := hG.stab_pow i b.J a.D b.hJ
  refine ⟨hBR, hGV.1, hGV.2.2.1, ⟨hOK.1, hOK.2.1⟩, hbase, hGV.2.2.2.2 i (T.Kf i) (T.X' i),
    hGV.2.2.2.2 (i+1) (T.Kf (i+1)) (T.X' (i+1)), Nat.mul_pos a.hD b.hD, DescentUnitLocus.frame_succ_coords_eq_snoc T i,
    ⟨hqa.1, hqa.2.1, hqa.2.2.1⟩, ⟨hqb.1, hqb.2.1, hqb.2.2.1⟩, hWp,
    ⟨fun R h => hW0p.1 (hop.1 h), hop.2⟩, hne, hinv, ?_, fun R h => hsnc0 R h.1, heq⟩
  intro R hR
  obtain ⟨hR0, a', b', ha, hb, hu⟩ := hR
  have hlR := hloc R hR0
  have hdom : Dominates R R := ⟨le_rfl, fun _ h => h⟩
  have ha0 : a' ≠ 0 := by rintro rfl; apply hu.2.1; simp
  have hb0 : b' ≠ 0 := by rintro rfl; apply hu.2.1; simp
  obtain ⟨m1, h1, hu1⟩ := LogBlowupUnitLocus.exists_pullToExtension_eq_spanIn_of_dominates hB0 hVar (T.X' i).F.var _ hlR hlR hdom ha0 ha
  obtain ⟨m2, h2, hu2⟩ := LogBlowupUnitLocus.exists_pullToExtension_eq_spanIn_of_dominates hB0 hVar (T.X' i).F.var _ hlR hlR hdom hb0 hb
  refine ⟨m1, m2, h1, h2, ?_⟩
  have hm1 : algebraMap (T.Kf i) (T.Kf (i+1)) m1 ≠ 0 := fun h => hu1.2.1 (by rw [h, zero_div])
  have e : algebraMap (T.Kf i) (T.Kf (i+1)) (m2 / m1) * T.μ i ^ (a.D * b.D) =
      (algebraMap (T.Kf i) (T.Kf (i+1)) m2 / b') * (algebraMap (T.Kf i) (T.Kf (i+1)) m1 / a')⁻¹ *
        (T.μ i ^ (a.D * b.D) * b' / a') := by
    rw [map_div₀]; field_simp
  rw [e]
  exact LogBlowupUnitLocus.isUnitIn_mul (LogBlowupUnitLocus.isUnitIn_mul hu2 (LogBlowupUnitLocus.isUnitIn_inv hu1)) hu

end

theorem torusDescentHypothesesOnUnitLocusForAllBases_of_chartAxioms (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k) (hB0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVar : VarietyProperties k)
    (hU : StrictNormalCrossingsSlice.UnitLocusIsHomogeneousOpen k) (hL : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) : TorusDescentHypothesesOnUnitLocusForAllBases k p κ red s t φ := by
  intro hBR K _ _ _ O _ _ _ V B T hG hGV hOK
  exact torusDescentHypothesesOnUnitLocus_of_frobeniusLiftBase hB0 hVar hU hL hBR hG hGV hOK

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
