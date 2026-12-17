import Desingularization.SemistableReduction.SeriesFamilies.BallPresentationSubstitution
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.IdealNormValuationBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies

universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallSubstitutions.exists_subst_subst_of_isBallPresentationAt (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hNormBlowupChartDescription : BirationalAlgebra.NormalizedBlowupChartDescription k) (hDeformationExtension : DeformationExtensionProperties k)
    (hLogChartBallPresentation : LogChartBallPresentationProperties k) (hset : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J') {z : Subalgebra k B.K} (hz : z ∈ C.X)
    {p : LocalPresentation k B.K} (hp : IsBallPresentationAt i A.uniformizerIdeal V ![T] T z p) {y : Subalgebra k A.K} (hy : y ∈ V)
    (hdy : Desingularization.LogRegularModels.Dominates z (y.map i)) {p₀ : LocalPresentation k B.K} (hp₀ : IsBallPresentation i A.uniformizerIdeal y ![T] T p₀) :
    ∃ (M : ℕ) (c' : Fin p.N → MvPowerSeries (Fin M) B.K) (c₁ : Fin M → MvPowerSeries (Fin p₀.N) B.K),
      HasZeroConstantCoeffIn (z : Set B.K) c' ∧ HasZeroConstantCoeffIn (z : Set B.K) c₁ ∧ ∀ f, p₀.τ f = subst c₁ (subst c' (p.τ f)) := by
  obtain ⟨-, R, hR, hdR, p'', hp'', cc, hrep, hpc⟩ := hp
  have hloc : BirationalAlgebra.IsLocalSubalgebra z := (hb.pt (isPoint_of_mem hV C.var hz)).1
  have hvar : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := (hNormBlowupChartDescription.var A.F.var hset.st.1.1).1
  have hRy : R = y := hV.dom_eq hvar (hset.op.1 hR) (hset.op.1 hy) (CubeCodimension.isLocalSubalgebra_comap i z hloc)
    (CubeCodimension.dominates_comap i R z hdR) (CubeCodimension.dominates_comap i y z hdy)
  subst hRy
  have hpt : BirationalAlgebra.IsPoint R := isPoint_of_mem hV hvar (hset.op.1 hR)
  have hRloc : BirationalAlgebra.IsLocalSubalgebra R := (hb.pt hpt).1
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd₁⟩ := hset.op.1 hR
  obtain ⟨hπR, hπ0⟩ := pull_subset_and_exists_ne_zero_of_dominates hb hI A.F.var A.F.idl hR₁ hRloc hd₁
  obtain ⟨cR, e'', hb''⟩ := (hLogChartBallPresentation.pres_iff i T A.uniformizerIdeal R p'').1 hp''
  obtain ⟨c0, e0, hb0⟩ := (hLogChartBallPresentation.pres_iff i T A.uniformizerIdeal R p₀).1 hp₀
  obtain ⟨τ'', hL''⟩ := (hLogChartBallPresentation.pt A.uniformizerIdeal R cR hpt hπR hπ0).1
  obtain ⟨τ0, hL0⟩ := (hLogChartBallPresentation.pt A.uniformizerIdeal R c0 hpt hπR hπ0).1
  have hvars : IsPureTranscendentalBasis i ![T] := isPureTranscendentalBasis_singleton i T hset.cube.indep hset.cube.gen
  obtain ⟨c₁, hc₁, hc₁e⟩ := hLogChartBallPresentation.rel i T A.uniformizerIdeal R z _ _ τ'' _ _ τ0 p'' p₀ e'' e0 hvars hL'' hL0 hb'' hb0 hdR.1
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.mem_of_isBallLocalization hb hset hz)
  obtain ⟨hcc0, hN, hdet⟩ := hrep
  obtain ⟨c', hc', hinv⟩ := hDeformationExtension.inv cc (Fin.cast hN.symm) hcc0 hdet
  refine ⟨p''.N, c', c₁, hc', hc₁.1, fun f => ?_⟩
  rw [hpc f, hinv, hc₁e f]

end
end Desingularization.SemistableReduction.BallFamilies.BallSubstitutions
