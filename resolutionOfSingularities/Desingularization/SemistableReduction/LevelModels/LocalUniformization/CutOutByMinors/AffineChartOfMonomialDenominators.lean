import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TorusInvariantSetup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StandardEtaleSetup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

theorem mem_of_isStandardEtale {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {ι : Type} {x : ι → K} {A : Subalgebra vk.integer K} {h : K}
    (hs : IsStandardEtale (Set.range x) x A h) : h ∈ A := by
  obtain ⟨θ, g, hg, hc, hθ, hθA, hx, hh, ⟨h', hh'D, hh'⟩, hf⟩ := hs
  have hDA : Algebra.adjoin vk.integer (insert θ (Set.range x)) ≤ A := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | ⟨i, rfl⟩)
    · exact hθA
    · exact hx i
  set D := Algebra.adjoin vk.integer (insert θ (Set.range x))
  have hθD : θ ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hcD : ∀ i, g.coeff i ∈ D := fun i => Algebra.adjoin_mono (Set.subset_insert _ _) (hc i)
  have hdD : (Polynomial.derivative g).eval θ ∈ D := eval_mem_of_coeff_mem (fun i => by
    rw [Polynomial.coeff_derivative]
    exact mul_mem (hcD _) (add_mem (natCast_mem D i) (one_mem D))) hθD
  rw [hh']
  exact hDA (mul_mem hh'D hdD)

theorem exists_isAffineChart_of_hasMonomialDenominators {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (hRS : SemistableChartLogCoordinates vk) {K : Type u} [Field K] [Algebra k K]
    {η : SeminormPoint vk K} (C : FramedSemistableRing η) {A' : Subalgebra vk.integer K} (hfg : A'.FG) (hden : C.HasMonomialDenominators A') {f0 : K}
    (hf0 : f0 / ∏ i, C.x i ∈ C.R) :
    ∃ (Am : Subalgebra vk.integer K) (b : K), GlobalPrincipalization.IsAffineChart Am ∧ C.R ∈ spec Am ∧ A' ≤ Am ∧ Am ≤ C.R ∧ (∀ i, C.x i ∈ Am) ∧
      f0 / ∏ i, C.x i ∈ Am ∧ b ∈ A' ∧ C.IsMonomial b ∧ ∀ f ∈ Am, ∃ t : ℕ, f * b ^ t ∈ A' := by
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨A₂, hch2, hmem2⟩ := C.pt
  set T : Set K := (s : Set K) ∪ Set.range C.x ∪ {f0 / ∏ i, C.x i} with hT
  have hTfin : T.Finite := (s.finite_toSet.union (Set.finite_range _)).union (Set.finite_singleton _)
  have hxR : ∀ i, C.x i ∈ C.R := fun i => ((hRS.mon C).1 i).1
  have hTsub : T ⊆ C.R := by
    rintro y ((hy | ⟨i, rfl⟩) | hy)
    · exact hden.1 (hs ▸ (Algebra.subset_adjoin hy : y ∈ Algebra.adjoin vk.integer (s : Set K)))
    · exact hxR i
    · rw [Set.mem_singleton_iff.1 hy]
      exact hf0
  obtain ⟨g, hg, hgu, hTg⟩ := hB.spread hmem2 hTfin hTsub
  obtain ⟨hchm, hspec⟩ := hB.away_chart hch2 hg hgu.2.1
  have hmemm : C.R ∈ spec (away A₂ g) := by
    rw [hspec]
    exact ⟨hmem2, hgu⟩
  have hAmR : away A₂ g ≤ C.R := (hB.spec_iff.1 hmemm).2.1
  have hA'Am : A' ≤ away A₂ g := by
    rw [← hs]
    exact Algebra.adjoin_le fun y hy => hTg (Or.inl (Or.inl hy))
  obtain ⟨b, hb, hbm, hbd⟩ := exists_common_denominator_of_fg hchm.1 C.IsMonomial (isMonomial_one C) (fun a b ha hb => isMonomial_mul C ha hb)
    (fun y hy => hden.2 y (hAmR hy))
  exact ⟨away A₂ g, b, hchm, hmemm, hA'Am, hAmR, fun i => hTg (Or.inl (Or.inr ⟨i, rfl⟩)), hTg (Or.inr rfl),
    hb, hbm, hbd⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StandardEtaleSetup
