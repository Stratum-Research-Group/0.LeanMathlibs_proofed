import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SeparatingTranscendenceBasis
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.HomTransport
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange

theorem blockHom_of_valuationCompatibleFiber_of_fiberHom {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hV : HullDynamics.valuationCompatibleFiber k p) (hH : HullDynamics.fiberHom k) (hT : tangentComparison k p) (hP : pointHom k p) : blockHom k p := by
  intro K P _ _ _ _ _ v η hvff hth hv n t j hj S hBig ht
  have : Algebra.EssFiniteType k K := hvff.1
  obtain ⟨x, hx, hxb⟩ := exists_separatingTranscendenceBasis (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hfib : HullDynamics.IsFibration ⊥ x (η.comp S.M.val) S.Φ :=
    (hV S.M P n (η.comp S.M.val) S.Φ S.vc).1 x hx
  obtain ⟨hC, hpt⟩ := hH S.M P n ⊥ x (η.comp S.M.val) S.Φ hBig (relativeSeparableClosure_eq_bot hx) hfib
  refine ⟨exists_hom_of hT hP v η hvff hth hv t hj S hBig ht, jacobian_lowerBlock S hj x hxb hC, isBounded_beta S hj,
    fun a ha => ?_⟩
  obtain ⟨g, τ, Ψa, hg, hgη, -⟩ := hpt a ha
  exact ⟨g, hg, fun h => hgη h⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
