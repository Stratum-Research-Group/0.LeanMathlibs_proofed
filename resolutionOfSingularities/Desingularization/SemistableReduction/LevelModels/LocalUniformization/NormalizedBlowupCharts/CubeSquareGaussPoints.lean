import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogBlowupCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.RemainingVariablesFree
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace TubePoints

variable {vk}

theorem isFractionSubalgebra_support_of_mem_tube (A : LocalizedFrame vk) (η : A.Point) (h : η ∈ A.F.tube A.variety) : IsFractionSubalgebra η.R := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := A.F.var
  have hm : η.R ∈ A.F.X := h.1
  rw [hX] at hm
  obtain ⟨B, hB, hR⟩ := Set.mem_iUnion₂.1 hm
  obtain ⟨p, -, hp⟩ := hR
  rw [hp]
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hch B hB).2.1 x
  exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, Algebra.subset_adjoin (Or.inl hb), hb0, rfl⟩

theorem pow_le_of_exp_neg_lt (x : ℝ) (n : ℕ) (hx : x = Real.exp (-1)) (c : ℝ) (h : Real.exp (-(n : ℝ)) < c) : x ^ n ≤ c := by
  rw [hx, ← Real.exp_nat_mul, show (n : ℝ) * -1 = -(n : ℝ) by ring]
  exact h.le

end TubePoints

theorem CubeSquareResolves.gaussPointsOfCubeSquare_of_gaussPointsOfCubes (hG : GaussExtensionProperties vk) (hGC : GaussPointsOfCubes vk) : CubeSquareResolves.GaussPointsOfCubeSquare vk := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU c r η η' ζ hc hsq hη hcb hrb hη' hζ
  have hπ : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hη.2
  have htη : η ∈ A₀.F.tube A₀.variety := hη.1
  have hpos : ∀ x, 0 < Sum.elim r c x := by
    rintro (b | a)
    · exact lt_trans (Real.exp_pos _) (hrb b).1
    · exact lt_trans (Real.exp_pos _) (hcb a).1
  have hVU : IsPurelyTranscendentalBy iU u := ⟨hsq.cU.indep, hsq.cU.gen⟩
  have hVBU : IsPurelyTranscendentalBy jU (fun b => jc (μ b)) := ⟨hsq.BU.indep, hsq.BU.gen⟩
  have hVBc : IsPurelyTranscendentalBy jc (fun a => jU (u a)) := ⟨hsq.Bc.indep, hsq.Bc.gen⟩
  have hVc : IsPurelyTranscendentalBy ic μ := ⟨hc.indep, hc.gen⟩
  have hcomp : jU.comp iU = jc.comp ic := AlgHom.ext hsq.comm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hGC A₀ AU iU υ u N hsq.cU).2 η η' c htη
      (fun a => ⟨TubePoints.pow_le_of_exp_neg_lt _ _ hπ _ (hcb a).1, (hcb a).2.le⟩) hη').1
  · refine ((hGC A₀ B (jc.comp ic) (ι ⊕ υ) _ (Sum.elim (fun _ => 1) N) hsq.B0).2 η ζ (Sum.elim r c) htη ?_ hζ).1
    rintro (b | a)
    · exact ⟨TubePoints.pow_le_of_exp_neg_lt _ 1 hπ _ (by simpa using (hrb b).1), (hrb b).2.le⟩
    · exact ⟨TubePoints.pow_le_of_exp_neg_lt _ _ hπ _ (hcb a).1, (hcb a).2.le⟩
  · have t1 := hG.trans (i := iU) (i' := jU) (v := u) (v' := fun b => jc (μ b))
      (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r c) (Equiv.sumComm υ ι)
      (η := η) (η' := η') (η'' := ζ) hVU hVBU (fun _ => rfl) (fun _ => rfl) hpos
    rw [hcomp] at t1
    exact (t1.2 hη').2 hζ
  · obtain ⟨ζ', hζ', -⟩ := hG.ex ic μ r η hVc (TubePoints.isFractionSubalgebra_support_of_mem_tube A₀ η htη) (fun b => hpos (Sum.inl b))
    refine ⟨ζ', ((hGC A₀ Ac ic ι μ (fun _ => 1) hc).2 η ζ' r htη
      (fun b => ⟨TubePoints.pow_le_of_exp_neg_lt _ 1 hπ _ (by simpa using (hrb b).1), (hrb b).2.le⟩) hζ').1, hζ', ?_⟩
    have t2 := hG.trans (i := ic) (i' := jc) (v := μ) (v' := fun a => jU (u a))
      (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r c) (Equiv.refl _)
      (η := η) (η' := ζ') (η'' := ζ) hVc hVBc (fun _ => rfl) (fun _ => rfl) hpos
    exact (t2.2 hζ').2 hζ

theorem CubeSquareResolves.remainingVariablesFree : CubeSquareResolves.RemainingVariablesFree vk := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TubePoints.remainingVariablesFree vk

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
