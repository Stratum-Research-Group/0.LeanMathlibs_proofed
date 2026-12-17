import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.CoordinateChangeOverBase
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullCoordinateChange

theorem exists_coordinate_systems {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hConvexHull : ConvexHullProperty k p) (hChartPoly : chartPolynomial k p) (hAm : AdditiveCurves.amalgamation.{u}) (hBE : HullDynamics.largeExtension k) :
    ExistsHulls k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hF hs hP hJ hSt
  obtain ⟨-, Ψ₀, Ψ, -, hΨ₀, hΨ, hC₀, hC, hJP⟩ := hChartPoly K P v ι hF.vff hF.thick hv n t s j hj S hF hs hP
  obtain ⟨hJ₀, hJ⟩ := hJP hJ
  obtain ⟨Ea, Ha, Ψa, hΨa, hOa⟩ :=
    hConvexHull K P v ι hF.vff hF.thick hv hP S.M (chartBasis k t j) S.a (n - j) Ψ₀ S.pow_mem hΨ₀ hJ₀ hC₀
  obtain ⟨Eb, Hb, Ψb, hΨb, hOb⟩ :=
    hConvexHull K P v ι hF.vff hF.thick hv hP ⊤ (chartBasis k t j) 0 (n - j) Ψ (fun g => by simp) hΨ hJ hC
  obtain ⟨E₁, fa, fb, hfa, hfb, hfa1, hfb1⟩ := amalgamation_ext hAm hBE Ea Eb
  refine ⟨E₁, fun E e he hec M η g Ψ' hM hg hgη hΨ' => ?_⟩
  rcases hM with rfl | rfl
  · exact exists_coordinate_change_of_generator (e.comp fa) (fun x => by rw [AlgHom.comp_apply, he, hfa])
      (fun c => by rw [AlgHom.comp_apply, hfa1, hec]) g hg η hgη hΨ₀ hΨa hOa hΨ'
  · exact exists_coordinate_change_of_generator (e.comp fb) (fun x => by rw [AlgHom.comp_apply, he, hfb])
      (fun c => by rw [AlgHom.comp_apply, hfb1, hec]) g hg η hgη hΨ hΨb hOb hΨ'

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
