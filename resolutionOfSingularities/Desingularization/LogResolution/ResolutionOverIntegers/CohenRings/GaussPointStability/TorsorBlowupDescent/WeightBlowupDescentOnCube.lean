import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

theorem DescentUnitLocus.descent_eq_empty_of_unitLocus_eq_empty {V : PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i : ℕ} {a b : StableRationalIdeal V t B T i}
    {W0 : PointSpace k (T.Kf (i+1))} (h0 : levelUnitLocus T i a b W0 = ∅) : descent T i a b W0 = ∅ := by
  have hn : normalizedBlowup (∅ : PointSpace k (T.Kf (i+1))) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct (T.X' (i+1)).F.G (a.D * b.D)) = ∅ := by
    ext R; simp [normalizedBlowup]
  unfold descent
  rw [h0, hn]
  exact Set.image_empty _

theorem weightBlowupDescendsOnCube_of_torusDescent [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ} {s : Fin e → k}
    {t : Fin m → k} {φ : k →+* k} {V : PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}
    (hP : TorusDescentHypothesesOnUnitLocus red s t φ V B T) (hBoundedSeminormsArePullbacks : BoundedSeminormsArePullbacks V κ) (hD2 : CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k) (hDI : CubeWeightIdealDescent.TorusQuotientCoveredByHomogeneousCharts k) :
    DescentIsOpenInBlowup V t B T := by
  intro i a b W0 hW0
  have := DescentUnitLocus.faithfulSMul_field T i
  have := DescentUnitLocus.faithfulSMul_field T (i+1)
  by_cases hne : (levelUnitLocus T i a b W0).Nonempty
  · obtain ⟨Wp, hH⟩ := hP i a b W0 hW0 hne
    obtain ⟨-, -, -, -, -, ⟨W, ⟨I, hI, rfl⟩, hop⟩, heq⟩ := hD2 K (T.Kf i) (T.Kf (i+1)) p O V κ red e m s t φ B.F B.N i (T.X' i)
      (T.X' (i+1)) _ _ _ _ Wp _ 1 hH hBoundedSeminormsArePullbacks one_pos (T.isCubeOf i)
    exact ⟨I, hI, hop, hDI K (T.Kf i) (T.Kf (i+1)) p O V κ red e m s t φ B.F B.N i (T.X' i) (T.X' (i+1)) _ _ _ _ Wp _ 1 hH one_pos
      (T.isCubeOf i), heq⟩
  · have hd := DescentUnitLocus.descent_eq_empty_of_unitLocus_eq_empty (Set.not_nonempty_iff_eq_empty.1 hne)
    refine ⟨a.J, ⟨a.hJ.1, a.hJ.2.1, a.hJ.2.2.1⟩, ?_, ?_, ?_⟩ <;> rw [hd]
    · exact ⟨Set.empty_subset _, fun R h => by simp at h⟩
    · exact fun R h => by simp at h
    · refine ⟨fun R h => by simp at h, fun P hP => ?_⟩
      obtain ⟨-, -, ⟨R, hR, -⟩, -⟩ := hP
      simp at hR

end

theorem weightBlowupDescendsOnCube_forAllBases_of_torusDescent (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k) (hP : TorusDescentHypothesesOnUnitLocusForAllBases k p κ red s t φ)
    (hD2 : CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k) (hDI : CubeWeightIdealDescent.TorusQuotientCoveredByHomogeneousCharts k) :
    FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
      [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
      (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → DescentIsOpenInBlowup V t B T := by
  intro hBR K _ _ _ O _ _ _ V B T hG hGV hOK
  exact weightBlowupDescendsOnCube_of_torusDescent (hP hBR K O V B T hG hGV hOK) hGV.2.1 hD2 hDI

theorem weightBlowupDescendsOnCube_forAllBases_of_chartAxioms (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : k →+* κ) {e m : ℕ} (s : Fin e → k) (t : Fin m → k) (φ : k →+* k) (hB0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hVar : VarietyProperties k)
    (hU : StrictNormalCrossingsSlice.UnitLocusIsHomogeneousOpen k) (hL : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hD2 : CubeWeightIdealDescent.CubeWeightIdealBlowupDescends k) (hDI : CubeWeightIdealDescent.TorusQuotientCoveredByHomogeneousCharts k) :
    FrobeniusLiftBase k p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
      [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
      (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → DescentIsOpenInBlowup V t B T :=
  weightBlowupDescendsOnCube_forAllBases_of_torusDescent k p κ red s t φ (torusDescentHypothesesOnUnitLocusForAllBases_of_chartAxioms k p κ red s t φ hB0 hVar hU hL) hD2 hDI

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
