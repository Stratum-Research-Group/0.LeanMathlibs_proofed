import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.LevelDataDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.SideLeafGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.WeightBlowupDescentOnCube
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}

theorem levelData_and_isPrincipalAt_of_dominates [FaithfulSMul k K] (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (h : BaseGermAxioms V t B T) {i : ℕ} (a b : StableRationalIdeal V t B T i)
    (w : CubeNormSphere T i) (u : CubeNormSphere T (i+1)) {R R' : Subalgebra k (T.Kf (i+1))} (hlev : HasLevelDataAt a b w u R)
    (hdom : Dominates R' R) (hl : IsLocalSubalgebra (comapBase (K := T.Kf i) R')) :
    HasLevelDataAt a b w u R' ∧ ∀ J : IdealSheaf k (T.Kf i), IsPrincipalAt (pullToExtension (T.X' i).F.X J) R →
      IsPrincipalAt (pullToExtension (T.X' i).F.X J) R' := by
  haveI : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T i
  obtain ⟨hμ, a', b', g, ha', hb', hA, hB, hsp, hva, hvb⟩ := hlev
  have ha0 : a' ≠ 0 := by
    intro h0
    have hpos := pow_pos (h.norm_pos i a.J a.hJ w).1 b.D
    rw [h0, v_zero] at hva
    rw [← hva] at hpos
    exact lt_irrefl _ hpos
  have hmem : a' ∈ pullToExtension (T.X' i).F.X (idealPow a.J b.D) R := by
    rw [hA]
    exact Submodule.subset_span rfl
  obtain ⟨R1, hR1, hd1⟩ := exists_dominates_comapBase_of_ne_zero hmem ha0
  have key := fun J => pullUp_eq_spanIn_pullUp_of_dominates hv (T.X' i).F.var J hR1 hd1 hdom hl
  refine ⟨⟨hdom.1 hμ, a', b', g, hdom.1 ha', hdom.1 hb', ?_, ?_, spanIn_eq_of_le_of_spanIn_eq hdom.1 hsp, hva, hvb⟩, ?_⟩
  · rw [key, hA, spanIn_spanIn_of_le hdom.1]
  · rw [key, hB, spanIn_spanIn_of_le hdom.1]
  · rintro J ⟨g', hg'⟩
    exact ⟨g', by rw [key, hg', spanIn_spanIn_of_le hdom.1]⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WallCondition
