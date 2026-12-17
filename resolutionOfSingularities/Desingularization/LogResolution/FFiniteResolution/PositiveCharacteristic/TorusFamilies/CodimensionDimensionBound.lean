import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionTranscendenceDegree
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem codDim_of_modelProperties (hGaussPointExistsUnique : GlobalPresentations.GaussPointExistsUnique k) (hResidueGradingTrdeg : GlobalPresentations.ResidueGradingTrdeg k) (hM : BirationalSubalgebras.ModelProperties k) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasCodimLEEffectiveDimAddRank k := by
  intro A w hw
  obtain ⟨hwR, hw1, R, hRX, hwc⟩ := hw
  obtain ⟨l, hl⟩ := TranscendenceDegreeOfPresentations.exists_isPresentationWordAt A.c hRX
  have hmod : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hopen : IsOpenIn A.F.X A.F.X := ⟨subset_rfl, fun R hR => by
    obtain ⟨B, hB, _, hRB, hs⟩ := A.F.inv R hR
    exact ⟨B, hB, hRB, hs⟩⟩
  obtain ⟨⟨η, hη, _⟩, hη2⟩ :=
    hGaussPointExistsUnique A.K A.j A.F A.F.X A.F.X A.c hmod hopen A.F.inv w ⟨hwR, hw1, R, hRX, hwc⟩
  obtain ⟨_, _, ξ, hξX, hξc⟩ := (hη2 η hη).1
  have htr : Algebra.trdeg k A.K ≤ ((0 + (A.effectiveDim + A.rank) : ℕ) : Cardinal) := by
    rw [TranscendenceDegreeOfPresentations.trdeg_eq hResidueGradingTrdeg A.F (TranscendenceDegreeOfPresentations.exists_trdeg_eq_natCast A.F hwR hw1), zero_add]
    rfl
  exact Or.inr ⟨R, hRX, hwc, l, hl, η, hη, ξ, hξX, hξc, 0, Fin.elim0, Fin.elim0, Fin.elim0,
    Fin.elim0, htr, fun i => Fin.elim0 i, TranscendenceDegreeOfPresentations.lcIndep_zero _ _ _⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
