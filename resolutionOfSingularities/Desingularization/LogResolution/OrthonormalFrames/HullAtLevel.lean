import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.ExpansionNormBound
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.OrthonormalFrames.PointEmbeddingRangeCard
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

theorem hullAtLevelExists_of_taylorDataConjugate {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hC : TaylorDataConjugate k p) (hFiberUniversalPolydisc : FiberIsPolydisc k p) (hT : OrthonormalTaylorExpansion.{u}) : HullAtLevelExists k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hfr hsj hbig hJ hsm hH3 hst E L Y hH
  obtain ⟨g, hg, hgη⟩ := hC K P v G ι n t s e' j hj S κ w β hv hfr hsj hbig hJ hsm hH3 hst E L Y
  obtain ⟨e, Ψ₀, -, hcoef, hpoly, -, -, -, -⟩ := hFiberUniversalPolydisc K E.Q v G L.η hfr.vff hfr.thick
    (fun g => (Y.iso g).trans (hv g)) (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardPointEmbedding.cardLtResidueField_range_pointEmbedding Y) n t s e' j hj Y.S hfr hsj E.big
  obtain ⟨H, hover⟩ := hH Y.S.M L.η g Ψ₀ (Or.inl Y.M_eq) hg hgη hpoly
  have hK : L.K' ≤ L.Kj := by
    rw [L.Kj_eq]
    exact le_sup_left
  have hval : ∀ d : ℝ, 0 < d → ∃ μ : L.Kj, ‖μ‖ = d := by
    intro d hd
    obtain ⟨c, hc⟩ := hbig.onto d hd.le
    exact ⟨⟨E.i c, hK (L.le₁ c)⟩, (E.iso c).trans hc⟩
  refine ⟨⟨H, ⟨e, Ψ₀, hover, hcoef⟩, ?_⟩⟩
  intro r h A hyp y a
  exact FiberSeries.norm_le_supNorm_sum_smul_expansion hT Y H e Ψ₀ hover hcoef hval r h A hyp y a

end Desingularization.LogResolution.DeckTransformations
