import Desingularization.SemistableReduction.SeriesFamilies.BallCoeffSmallness
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallFamilyCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallRankConditionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

namespace BallCoefficients
section
variable {k : Type u} [Field k] {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K}
  {V : Desingularization.LogRegularModels.Model k A.K} {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCoefficients.isOpenIn_self (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J') : Desingularization.LogRegularModels.IsOpenSubspace V V :=
  ⟨subset_rfl, fun R hR => let ⟨affineChart, h1, h2, h3⟩ := h.op.2 R hR; ⟨affineChart, h1, h2, h3⟩⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCoefficients.liesOver_space (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J') : LiesOver V A.space := fun R hR => by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h.op.1 hR
  exact ⟨R0, hR0, hdom⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCoefficients.isPoint_and_ideal_subset_and_exists_ne_zero (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J') (hCoherentIdealProperties : CoherentIdealProperties k) {y} (hy : y ∈ V) :
    IsPoint y ∧ A.uniformizerIdeal y ⊆ y ∧ ∃ f ∈ A.uniformizerIdeal y, f ≠ 0 := by
  have hid : Desingularization.LogRegularModels.IsCoherentIdeal V A.uniformizerIdeal := (hCoherentIdealProperties.pull_idl A.F.var (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCoefficients.isOpenIn_self h) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCoefficients.liesOver_space h) A.F.idl).1
  obtain ⟨h1, -, T0, -, ⟨f, hf, hf0⟩, hT⟩ := hCoherentIdealProperties.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCoefficients.isOpenIn_self h) hid hy
  refine ⟨?_, h1, f, ?_, hf0⟩
  · obtain ⟨affineChart, hA0, hyA0, -⟩ := h.op.2 y hy
    exact ⟨affineChart, hA0, hyA0⟩
  · rw [hT]
    exact Submodule.subset_span hf

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCoefficients.eq_of_dominates_map (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hNormBlowupChartDescription : NormalizedBlowupChartDescription k) (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra k B.K} (hz : z ∈ C.X) {y R : Subalgebra k A.K} (hy : y ∈ V) (hR : R ∈ V)
    (hdy : Desingularization.LogRegularModels.Dominates z (y.map i)) (hdR : Desingularization.LogRegularModels.Dominates z (R.map i)) : R = y := by
  obtain ⟨A1, hA1, hzA1, -⟩ := hVar.pt C.var hz
  have hloc : BirationalAlgebra.IsLocalSubalgebra z := (hB.pt ⟨A1, hA1, hzA1⟩).1
  have hvar : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space s) := (hNormBlowupChartDescription.var A.F.var h.st.1.1).1
  exact hVar.dom_eq hvar (h.op.1 hR) (h.op.1 hy) (CubeCodimension.isLocalSubalgebra_comap i z hloc)
    (CubeCodimension.dominates_comap i R z hdR) (CubeCodimension.dominates_comap i y z hdy)
end
end BallCoefficients

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballPresentationCoeffSmall_of_taylorBall (hLogChartBallPresProps : LogChartBallPresentationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hVar : BirationalAlgebra.NormalVarietyProperties k) (hNormBlowupChartDescription : BirationalAlgebra.NormalizedBlowupChartDescription k)
    (hCoherentIdealProperties : BirationalAlgebra.CoherentIdealProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.BallPresentationCoeffSmall k := by
  intro A B i T N s V C c J' hset z hz y hy hdom p hp n₁ hn u₁ hu d hd
  obtain ⟨-, R, hR, hdR, p'', hp'', cc, hcc, hpp⟩ := hp
  have hRy : R = y := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCoefficients.eq_of_dominates_map hB hVar hNormBlowupChartDescription hset hz hy hR hdom hdR
  subst hRy
  have hTz : T ∈ z := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.mem_of_isBallLocalization hB hset hz
  obtain ⟨hPt, hπ, hne⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCoefficients.isPoint_and_ideal_subset_and_exists_ne_zero hset hCoherentIdealProperties hR
  let S : Submodule z B.K := Submodule.span z {i n₁ * T}
  have hF : ∀ d', d' ≠ 0 → coeff d' (p''.τ (i (n₁ * u₁))) ∈ S := by
    intro d' hd'
    obtain ⟨a, ha, he⟩ := BallCoefficients.exists_coeff_expand_eq_mul_of_ne_zero hLogChartBallPresProps i A.uniformizerIdeal hPt hπ hne hdom.1 hTz hp'' hn hu d' hd'
    rw [he]
    exact BallCoefficients.mem_spanIn_singleton_iff.2 ⟨a, ha, rfl⟩
  have hmem := BallCoefficients.coeff_subst_mem_of_hasZeroConstantCoeffIn hLogChartBallPresProps hcc.1 S hF d hd
  rw [← hpp] at hmem
  exact BallCoefficients.mem_spanIn_singleton_iff.1 hmem

end Desingularization.SemistableReduction.BallFamilies
