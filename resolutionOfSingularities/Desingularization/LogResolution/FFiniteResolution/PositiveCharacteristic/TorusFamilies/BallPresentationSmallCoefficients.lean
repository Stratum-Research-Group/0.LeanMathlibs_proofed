import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogCoordinateSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace SmallBallCoefficients
section
variable {k : Type u} [Field k] {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K}
  {V : BirationalSpace k A.K} {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem isOpenIn_self (h : IsBallLocalization A B i T N s V C c J') : IsOpenIn V V :=
  ⟨subset_rfl, fun R hR => let ⟨affineChart, h1, h2, h3⟩ := h.op.2 R hR; ⟨affineChart, h1, h2, h3⟩⟩

theorem liesOver_space (h : IsBallLocalization A B i T N s V C c J') : LiesOver V A.space := fun R hR => by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h.op.1 hR
  exact ⟨R0, hR0, hdom⟩

theorem isPoint_and_boundaryIdeal_subset_and_ne_zero (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties k) {y} (hy : y ∈ V) :
    IsPoint y ∧ A.boundaryIdeal y ⊆ y ∧ ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := by
  have hid : IsCoherentIdeal V A.boundaryIdeal := (hIdealSheafProperties.pull_idl A.F.var (isOpenIn_self h) (liesOver_space h) A.F.idl).1
  obtain ⟨h1, -, T0, -, ⟨f, hf, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenIn_self h) hid hy
  refine ⟨?_, h1, f, ?_, hf0⟩
  · obtain ⟨affineChart, hA0, hyA0, -⟩ := h.op.2 y hy
    exact ⟨affineChart, hA0, hyA0⟩
  · rw [hT]
    exact Submodule.subset_span hf

theorem eq_of_dominates (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (h : IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra k B.K} (hz : z ∈ C.X) {y R : Subalgebra k A.K} (hy : y ∈ V) (hR : R ∈ V)
    (hdy : Dominates z (y.map i)) (hdR : Dominates z (R.map i)) : R = y := by
  obtain ⟨A1, hA1, hzA1, -⟩ := hVar.pt C.var hz
  have hloc : BirationalSubalgebras.IsLocalSubalgebra z := (hB.pt ⟨A1, hA1, hzA1⟩).1
  have hvar : IsNormalSeparatedVariety (normalizedBlowup A.space s) := (hNormalizedBlowupProperties.var A.F.var h.st.1.1).1
  exact hVar.dom_eq hvar (h.op.1 hR) (h.op.1 hy) (CubePullbackMonomials.isLocal_comap i z hloc)
    (CubePullbackMonomials.dominates_comap i R z hdR) (CubePullbackMonomials.dominates_comap i y z hdy)
end
end SmallBallCoefficients

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballPresentationCoeffSmall_of_ballTranslationProperties (hBallTranslationProperties : BallTranslationProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hVar : BirationalSubalgebras.VarietyProperties k) (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k)
    (hIdealSheafProperties : BirationalSubalgebras.IdealSheafProperties k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallRankConditions.BallPresentationCoeffSmall k := by
  intro A B i T N s V C c J' hset z hz y hy hdom p hp n₁ hn u₁ hu d hd
  obtain ⟨-, R, hR, hdR, p'', hp'', cc, hcc, hpp⟩ := hp
  have hRy : R = y := SmallBallCoefficients.eq_of_dominates hB hVar hNormalizedBlowupProperties hset hz hy hR hdom hdR
  subst hRy
  have hTz : T ∈ z := CongruenceModNonUnits.mem_of_isBallLocalization hB hset hz
  obtain ⟨hPt, hπ, hne⟩ := SmallBallCoefficients.isPoint_and_boundaryIdeal_subset_and_ne_zero hset hIdealSheafProperties hR
  let S : Submodule z B.K := Submodule.span z {i n₁ * T}
  have hF : ∀ d', d' ≠ 0 → coeff d' (p''.τ (i (n₁ * u₁))) ∈ S := by
    intro d' hd'
    obtain ⟨a, ha, he⟩ := SmallBallCoefficients.exists_coeff_expansion_eq_mul hBallTranslationProperties i A.boundaryIdeal hPt hπ hne hdom.1 hTz hp'' hn hu d' hd'
    rw [he]
    exact SmallBallCoefficients.mem_spanIn_singleton.2 ⟨a, ha, rfl⟩
  have hmem := SmallBallCoefficients.coeff_subst_mem_of_hasZeroConstantCoeffIn hBallTranslationProperties hcc.1 S hF d hd
  rw [← hpp] at hmem
  exact SmallBallCoefficients.mem_spanIn_singleton.1 hmem

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
