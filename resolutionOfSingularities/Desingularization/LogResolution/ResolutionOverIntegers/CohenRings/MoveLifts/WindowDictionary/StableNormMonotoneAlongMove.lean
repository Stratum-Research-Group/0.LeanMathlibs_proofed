import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoefficientNormOfPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SymmetricMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.StableNormLeAlongMove

universe u

theorem stableNormLeAlongMove : StableNormLeAlongMove.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J' hJ' z z' w w' hzz hw hw'
  have hJX : ∀ R ∈ yy.A.F.X, J' R ⊆ R := TorusGaussNorm.subset_of_isCoherentIdeal yy.A.F.var hJ'.1.1
  have gens : ∀ i, ∃ S : Set yy.A.K, S ⊆ yy.D.A i ∧ (∀ f ∈ S, ∃ l, f ∈ yy.A.F.G.pc l) ∧
      ∀ R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A i), J' R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R S := fun i =>
    hJ'.1.2.1 (yy.D.A i) (yy.D.chart i).1 (yy.prod.graded i).1 (yy.D.chart i).2
  obtain ⟨mA, mB, hM, hA, hB⟩ := yy.chain
  rcases hzz with h | h
  · obtain ⟨i, q, hq, hmv⟩ := (yy.omY_eq z z').1 h
    obtain ⟨S, hSA, -, hS⟩ := gens i
    refine idealNorm_le_of_isOpenMove yy.A.F.X yy.A.F.var J' (yy.D.chart i).2 S hSA hS hmv hw hw' ?_
    intro Rw hRw hcw g hg d
    have hgJ : g ∈ J' Rw := by
      rw [hS Rw hRw]
      exact Submodule.subset_span hg
    rcases hq with hq | hq
    · exact toFun_coeff_le_idealNorm_of_isMixedTaylorPresentation yy.D yy.A.c J' hJ' yy.D.CA (fun i => ⟨(yy.D.dimN i).1, (yy.D.dimN i).2.2.1⟩)
        (fun i => (yy.D.X_eq i).1) (fun i => (yy.D.sep i).1) (fun i => (yy.D.etale i).1) yy.D.compatA mA
        (by rw [hM]; simp) hA i q hq hRw hcw hgJ d
    · exact toFun_coeff_le_idealNorm_of_isMixedTaylorPresentation yy.D yy.A.c J' hJ' yy.D.CB (fun i => ⟨(yy.D.dimN i).2.1, (yy.D.dimN i).2.2.2⟩)
        (fun i => (yy.D.X_eq i).2) (fun i => (yy.D.sep i).2) (fun i => (yy.D.etale i).2) yy.D.compatB mB
        (by rw [hM]; simp) hB i q hq hRw hcw hgJ d
  · obtain ⟨i, hmv⟩ := (yy.torY_eq z z').1 h
    obtain ⟨S, hSA, hSh, hS⟩ := gens i
    refine idealNorm_le_of_isOpenMove yy.A.F.X yy.A.F.var J' (yy.D.chart i).2 S hSA hS hmv hw hw' ?_
    intro Rw hRw hcw g hg d
    have hgJ : g ∈ J' Rw := by
      rw [hS Rw hRw]
      exact Submodule.subset_span hg
    obtain ⟨l, hl⟩ := hSh g hg
    exact toFun_coeff_torusPres_le_idealNorm yy.D J' hJX ((yy.D.chart i).2 hRw) hcw hgJ hl d

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
