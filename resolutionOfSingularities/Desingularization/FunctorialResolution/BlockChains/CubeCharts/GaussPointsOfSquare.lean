import Desingularization.SemistableReduction.CubeCharts.GaussPointsOfSquare
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.VariablesOfComplementInCube
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace TubePoints

variable {k}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TubePoints.spansFractionField_ring_of_mem_tube (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (η : A.Point) (h : η ∈ A.F.tube A.space) : SpansFractionField η.R := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := A.F.var
  have hm : η.R ∈ A.F.X := h.1
  rw [hX] at hm
  obtain ⟨B, hB, hR⟩ := Set.mem_iUnion₂.1 hm
  obtain ⟨p, -, hp⟩ := hR
  rw [hp]
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hch B hB).2.1 x
  exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, Algebra.subset_adjoin (Or.inl hb), hb0, rfl⟩

end TubePoints

namespace ExistsGoodModelOnProductCube
theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.gaussPointsOfSquare_of_cubeGaussPoints (hG : GaussExtensionProperties k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.GaussPointsOfSquare k := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU c r η η' ζ hc hsq hη hcb hrb hη' hζ
  have hπ : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hη.2
  have htη : η ∈ A₀.F.tube A₀.space := hη.1
  have hpos : ∀ x, 0 < Sum.elim r c x := by
    rintro (b | a)
    · exact lt_trans (Real.exp_pos _) (hrb b).1
    · exact lt_trans (Real.exp_pos _) (hcb a).1
  have hVU : IsPureTranscendentalExtension iU u := ⟨hsq.cU.indep, hsq.cU.gen⟩
  have hVBU : IsPureTranscendentalExtension jU (fun b => jc (μ b)) := ⟨hsq.BU.indep, hsq.BU.gen⟩
  have hVBc : IsPureTranscendentalExtension jc (fun a => jU (u a)) := ⟨hsq.Bc.indep, hsq.Bc.gen⟩
  have hVc : IsPureTranscendentalExtension ic μ := ⟨hc.indep, hc.gen⟩
  have hcomp : jU.comp iU = jc.comp ic := AlgHom.ext hsq.comm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hGC A₀ AU iU υ u N hsq.cU).2 η η' c htη
      (fun a => ⟨TubePoints.exp_neg_one_pow_le_of_exp_neg_lt _ _ hπ _ (hcb a).1, (hcb a).2.le⟩) hη').1
  · refine ((hGC A₀ B (jc.comp ic) (ι ⊕ υ) _ (Sum.elim (fun _ => 1) N) hsq.B0).2 η ζ (Sum.elim r c) htη ?_ hζ).1
    rintro (b | a)
    · exact ⟨TubePoints.exp_neg_one_pow_le_of_exp_neg_lt _ 1 hπ _ (by simpa using (hrb b).1), (hrb b).2.le⟩
    · exact ⟨TubePoints.exp_neg_one_pow_le_of_exp_neg_lt _ _ hπ _ (hcb a).1, (hcb a).2.le⟩
  · have t1 := hG.trans (i := iU) (i' := jU) (v := u) (v' := fun b => jc (μ b))
      (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r c) (Equiv.sumComm υ ι)
      (η := η) (η' := η') (η'' := ζ) hVU hVBU (fun _ => rfl) (fun _ => rfl) hpos
    rw [hcomp] at t1
    exact (t1.2 hη').2 hζ
  · obtain ⟨ζ', hζ', -⟩ := hG.ex ic μ r η hVc (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TubePoints.spansFractionField_ring_of_mem_tube A₀ η htη) (fun b => hpos (Sum.inl b))
    refine ⟨ζ', ((hGC A₀ Ac ic ι μ (fun _ => 1) hc).2 η ζ' r htη
      (fun b => ⟨TubePoints.exp_neg_one_pow_le_of_exp_neg_lt _ 1 hπ _ (by simpa using (hrb b).1), (hrb b).2.le⟩) hζ').1, hζ', ?_⟩
    have t2 := hG.trans (i := ic) (i' := jc) (v := μ) (v' := fun a => jU (u a))
      (v'' := Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (c'' := Sum.elim r c) (Equiv.refl _)
      (η := η) (η' := ζ') (η'' := ζ) hVc hVBc (fun _ => rfl) (fun _ => rfl) hpos
    exact (t2.2 hζ').2 hζ
end ExistsGoodModelOnProductCube

namespace ExistsGoodModelOnProductCube
theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.varsOfComplementInCube : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.VarsOfComplementInCube k := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TubePoints.varsOfComplementInCube k
end ExistsGoodModelOnProductCube

end Desingularization.SemistableReduction.CubeTranslations
