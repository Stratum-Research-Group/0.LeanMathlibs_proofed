import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ChartPackageData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.PBasisOfFormallyUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartEtaleSeparable
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

theorem exists_pBasis_extension : PBasisOfFormallyUnramified.{u} := by
  intro kb KY _ _ _ _ r A C C' hC hm he hsep' hfg hfrac hunr
  let σ : Fin (r + (C.m + C.e)) ≃ Fin r ⊕ Fin C.m ⊕ Fin C.e :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  have hu : (MvPolynomial.aeval (R := ℤ)
      (fun i => (⟨C.allCoords (σ i), hC _⟩ : A))).toRingHom.FormallyUnramified := by
    have e : (MvPolynomial.aeval (R := ℤ) (fun a => (⟨C.allCoords a, hC a⟩ : A))).toRingHom =
        (MvPolynomial.aeval (R := ℤ) (fun i => (⟨C.allCoords (σ i), hC _⟩ : A))).toRingHom.comp
          (MvPolynomial.rename σ.symm).toRingHom :=
      MvPolynomial.ringHom_ext (by simp) (by simp)
    rw [e] at hunr
    exact RingHom.FormallyUnramified.of_comp hunr
  have hS := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.PBasisOfFormallyUnramified.isPBasisOfFormallyUnramified kb KY A
    (fun i => (⟨C.allCoords (σ i), hC _⟩ : A)) hfrac hu hfg
    ⟨_, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.EtaleSeparableCoordinates.isPBasisRing_comp_equiv (finCongr (by rw [hm, he])) hsep'⟩
  exact ⟨hS.2, fun i => hC (σ i), hS.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
