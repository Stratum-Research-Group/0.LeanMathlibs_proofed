import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentationCoeffFactorization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace SmallBallPresentation
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K}
  {V : ModelSpace vk A.K} {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K}

theorem isOpenSubspace_self (h : IsBallLocalization A B i T N s V C c J') : IsOpenSubspace V V :=
  ⟨subset_rfl, fun R hR => let ⟨affineChart, h1, h2, h3⟩ := h.op.2 R hR; ⟨affineChart, h1, h2, h3⟩⟩

theorem isOver (h : IsBallLocalization A B i T N s V C c J') : IsOver V A.variety := fun R hR => by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h.op.1 hR
  exact ⟨R0, hR0, hdom⟩

theorem isPoint_and_boundaryIdeal_subset (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties vk) {y} (hy : y ∈ V) :
    IsPoint y ∧ A.boundaryIdeal y ⊆ y ∧ ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := by
  have hid : IsCoherentIdealSheaf V A.boundaryIdeal := (hIdealSheafProperties.pull_idl A.F.var (isOpenSubspace_self h) (isOver h) A.F.idl).1
  obtain ⟨h1, -, T0, -, ⟨f, hf, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenSubspace_self h) hid hy
  refine ⟨?_, h1, f, ?_, hf0⟩
  · obtain ⟨affineChart, hA0, hyA0, -⟩ := h.op.2 y hy
    exact ⟨affineChart, hA0, hyA0⟩
  · rw [hT]
    exact Submodule.subset_span hf

theorem eq_of_dominates_map (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) (h : IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra vk.integer B.K} (hz : z ∈ C.X) {y R : Subalgebra vk.integer A.K} (hy : y ∈ V) (hR : R ∈ V)
    (hdy : Dominates z (y.map (i.restrictScalars vk.integer))) (hdR : Dominates z (R.map (i.restrictScalars vk.integer))) : R = y := by
  obtain ⟨A1, hA1, hzA1, -⟩ := hVar.pt C.var hz
  have hloc : CommutativeAlgebra.IsLocalSubalgebra z := (hB.pt ⟨A1, hA1, hzA1⟩).1
  have hvar : IsSeparatedVariety (normalizedBlowup A.variety s) := (hNormalizedBlowupProperties.var A.F.var h.st.1.1).1
  exact hVar.dom_eq hvar (h.op.1 hR) (h.op.1 hy) (CubeMonomials.isLocalSubalgebra_comap i z hloc)
    (CubeMonomials.dominates_comap i R z hdR) (CubeMonomials.dominates_comap i y z hdy)
end
end SmallBallPresentation

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem ballPresentationCoeffSmall_of_ballPresentationProperties (hBallPresentationProperties : BallPresentationProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hVar : CommutativeAlgebra.VarietyProperties vk) (hNormalizedBlowupProperties : CommutativeAlgebra.NormalizedBlowupProperties vk)
    (hIdealSheafProperties : CommutativeAlgebra.IdealSheafProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.BallCodimRankConditions.BallPresentationCoeffSmall vk := by
  intro A B i T N s V C c J' hset z hz y hy hdom p hp n₁ hn u₁ hu d hd
  obtain ⟨-, R, hR, hdR, p'', hp'', cc, hcc, hpp⟩ := hp
  have hRy : R = y := SmallBallPresentation.eq_of_dominates_map hB hVar hNormalizedBlowupProperties hset hz hy hR hdom hdR
  subst hRy
  have hTz : T ∈ z := AgreementModNonunits.mem_of_isBallLocalization hB hset hz
  obtain ⟨hPt, hπ, hne⟩ := SmallBallPresentation.isPoint_and_boundaryIdeal_subset hset hIdealSheafProperties hR
  let S : Submodule z B.K := Submodule.span z {i n₁ * T}
  have hF : ∀ d', d' ≠ 0 → coeff d' (p''.τ (i (n₁ * u₁))) ∈ S := by
    intro d' hd'
    obtain ⟨a, ha, he⟩ := SmallBallPresentation.exists_coeff_isBallPresentation_eq_mul hBallPresentationProperties i A.boundaryIdeal hPt hπ hne hdom.1 hTz hp'' hn hu d' hd'
    rw [he]
    exact SmallBallPresentation.mem_span_singleton.2 ⟨a, ha, rfl⟩
  have hmem := SmallBallPresentation.coeff_subst_mem_of_hasCoeffsInWithoutConstant hBallPresentationProperties (fun a => ⟨(hcc.1 a).1, (hcc.1 a).2.1⟩) S hF d hd
  rw [← hpp] at hmem
  exact SmallBallPresentation.mem_span_singleton.1 hmem

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
