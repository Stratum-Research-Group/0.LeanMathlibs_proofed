import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PullbackExtension
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

theorem exists_at_index {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hC : TowerLayerConjecture k p) (hChartPoly : chartPolynomial k p) (hT : taylorIso.{u}) : ExistsIdealHull k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hfr hsj hbig hJ hst E L Y hH
  obtain ⟨g, hg, hgη⟩ := hC K P v ι n t s j hj S κ w β hv hfr hsj hbig hJ hst E L Y
  obtain ⟨e, Ψ₀, -, hcoef, hpoly, -, -, -, -⟩ := hChartPoly K E.Q v L.η hfr.vff hfr.thick
    (fun g => (Y.iso g).trans (hv g)) n t s j hj Y.S hfr hsj E.big
  obtain ⟨H, hover⟩ := hH Y.S.M L.η g Ψ₀ (Or.inl Y.M_eq) hg hgη hpoly
  have hval : ∀ d : ℝ, 0 < d → ∃ μ : L.Kj, ‖μ‖ = d := by
    intro d hd
    obtain ⟨c, hc⟩ := hbig.onto d hd.le
    have hK : L.K' ≤ L.Kj := by
      rw [L.Kj_eq]
      exact le_sup_left
    exact ⟨⟨E.i c, hK (L.le₁ c)⟩, (E.iso c).trans hc⟩
  refine ⟨⟨H, ⟨e, Ψ₀, hover, hcoef⟩, ?_⟩⟩
  intro r h A hyp y a
  exact HasseDerivatives.isPullback hT Y H e Ψ₀ hover hcoef hval r h A hyp y a

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
