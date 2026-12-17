import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.LeibnizMapsTranscendenceBasis
import Desingularization.SemistableReduction.LevelSubgroups.IsometriesTransitiveOnFibers
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity

theorem fiberHomogeneity_of_fiberPointHomogeneity {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hV : UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers k p) (hH : UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous k) (hT : StatesDifferByTriangularAut k p) (hP : FibersPermutedByIsometries k p) : FiberNormHomogeneity k p := by
  intro K P _ _ _ _ _ v η hvff hth hv n t j hj S hBig ht
  have : Algebra.EssFiniteType k K := hvff.1
  obtain ⟨x, hx, hxb⟩ := exists_isSeparatingTranscendenceBasis_of_pow_mem (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hfib : UniversalPolydiscs.IsUniversalPolydiscFiber ⊥ x (η.comp S.M.val) S.Φ :=
    (hV S.M P n (η.comp S.M.val) S.Φ S.vc).1 x hx
  obtain ⟨hC, hpt⟩ := hH S.M P n ⊥ x (η.comp S.M.val) S.Φ hBig (isSeparatingTranscendenceBasisOver_bot hx) hfib
  refine ⟨isometriesTransitiveOnFibers_of_fiberPointHomogeneity hT hP v η hvff hth hv t hj S hBig ht, hasConstantNorm_jacobian_baseMap S hj x hxb hC, isBounded_baseMap S hj,
    fun a ha => ?_⟩
  obtain ⟨g, τ, Ψa, hg, hgη, -⟩ := hpt a ha
  exact ⟨g, hg, fun h => hgη h⟩

end Desingularization.SemistableReduction.AnalyticFrames
