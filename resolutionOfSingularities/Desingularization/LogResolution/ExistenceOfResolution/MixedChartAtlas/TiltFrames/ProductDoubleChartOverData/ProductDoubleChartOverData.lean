import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TiltWithProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.TiltFramePointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData.ProductDoubleChartOverData
universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {jj r : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (FGh : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading Λ Kh (jj + r))
    (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ Kh kb Kb)
    (zc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart (k := Λ) (K := K) F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) F.X) where
  matchedSet : Finset (Fin r)
  matchedCoords : Finset (Fin zc.n)
  matching : {i // i ∈ matchedSet} ≃ {l // l ∈ matchedCoords}
  numExtra : ℕ
  unitFactor : Fin r → D.R
  extraCoord : Fin numExtra → D.R
  h₀ : Kh
  hJ : matchedCoords ⊆ zc.C.xs
  unitJ : ∀ l ∈ zc.C.xs, l ∉ matchedCoords → ∃ u : D.R, IsUnit u ∧ (u : Kh) = ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordValue zc l)
  hlam : ∀ i (hi : i ∈ matchedSet), IsUnit (unitFactor i) ∧ ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordValue zc (matching ⟨i, hi⟩).1) = X i / ((unitFactor i : D.R) : Kh) ∧
      ∃ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordValue zc (matching ⟨i, hi⟩).1 ∈ F.G.pc l ∧ ((unitFactor i : D.R) : Kh) ∈ FGh.pc (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.torusWeight jj r i - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.extendWeight jj r l)
  unitX : ∀ i ∉ matchedSet, ∃ x : D.R, (x : Kh) = X i ∧ IsUnit x
  memzc : ∀ l ∉ matchedCoords, ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordValue zc l) ∈ D.R
  homphi : ∀ k, ∃ g, ((extraCoord k : D.R) : Kh) ∈ FGh.pc g
  indep : ∀ P : MvPolynomial ({i // i ∈ matchedSet} ⊕ {i // i ∉ matchedSet} ⊕ Fin numExtra) K,
      MvPolynomial.eval₂ ι.toRingHom (Sum.elim (fun i => ((unitFactor i.1 : D.R) : Kh))
        (Sum.elim (fun i => X i.1) (fun k => ((extraCoord k : D.R) : Kh)))) P = 0 → P = 0
  σ : Fin D.n ≃ Fin r ⊕ {l : Fin zc.n // l ∉ matchedCoords} ⊕ {i : Fin r // i ∈ matchedSet} ⊕ Fin numExtra
  hσ : ∀ l, ∃ x : D.R, D.ι x = Ideal.Quotient.mk _ (D.C.coord l) ∧
      (x : Kh) = Sum.elim X (Sum.elim (fun l' => ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartCoordValue zc l'.1))
        (Sum.elim (fun i => ((unitFactor i.1 : D.R) : Kh)) (fun k => ((extraCoord k : D.R) : Kh)))) (σ l)
  B₀ : Subalgebra Λ Kh
  hB₀ : B₀ = Algebra.adjoin Λ ((fun a : zc.A => ι (a : K)) '' Set.univ ∪
        {x | ∃ i ∈ matchedSet, x = (unitFactor i : Kh) ∨ x = (unitFactor i : Kh)⁻¹} ∪ {x | ∃ i ∉ matchedSet, x = X i ∨ x = (X i)⁻¹} ∪
        Set.range (fun k => ((extraCoord k : D.R) : Kh)))
  h₀B : h₀ ∈ B₀
  h₀ne : h₀ ≠ 0
  hR : (D.R : Subalgebra Λ Kh) = Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h₀⁻¹})

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData.numUnmatched {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [CommRing kb]
    [Field Kb] [Algebra kb Kb] {jj r : ℕ} {F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj} {FGh : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading Λ Kh (jj + r)}
    {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ Kh kb Kb}
    {zc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart (k := Λ) (K := K) F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) F.X} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData F FGh ι X D zc) : ℕ :=
  Fintype.card {i : Fin r // i ∉ P.matchedSet}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData.componentLabel {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh]
    [CommRing kb] [Field Kb] [Algebra kb Kb] {jj r : ℕ} {F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj} {FGh : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading Λ Kh (jj + r)}
    {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ Kh kb Kb}
    {zc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart (k := Λ) (K := K) F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) F.X} (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData F FGh ι X D zc) : Fin r ≃ ↥P.matchedCoords ⊕ Fin P.numUnmatched :=
  (Equiv.sumCompl (· ∈ P.matchedSet)).symm.trans (Equiv.sumCongr P.matching (Fintype.equivFin _))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.CorrespondModUniformizer {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
    {red : Λ →+* kb} {K : Type u} [Field K] [Algebra Λ K] {jj : ℕ} {F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj}
    (TD : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltWithProductCharts Vp Λ kb red K jj F) (g : TD.AA) (hb : TD.AAb) (x : TD.Kh) (xb : TD.Kb) : Prop :=
  ∃ (m : ℕ) (a : TD.AA) (b : TD.AAb), x * (g : TD.Kh) ^ m = a ∧ xb * (hb : TD.Kb) ^ m = b ∧
    TD.κ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData.ProductDoubleChartOverData
