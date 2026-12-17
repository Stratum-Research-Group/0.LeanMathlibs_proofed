import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RenameVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.AffineChartOfMonomialDenominators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.FramedSemistableRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GaussExtensionPushData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StandardEtaleSetup Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussExtensionLift
universe u

theorem existsPreparedChart_of_localUniformization {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (n : ℕ) (hB : SpecLocalizationProperties vk) (hPt : ValuationPointProperties vk) (hA : CoeffSpanProperties vk)
    (hG : WeightedBoundProperties vk) (hW : SeparableAlgebraicityOfWords vk) (hRS : SemistableChartLogCoordinates vk) (hFS : InvariantFieldSeparatingBasis vk) (hFib : TranslationBallInvariantUnderSmallPolydisc vk) (hBS : ExistsBallAndStandardEtale vk)
    (hPushedValuationInvariant : PushedValuationInvariant vk) (hK : LocalUniformizationAtTorusInvariant vk n) : ExistsPreparedChart vk n := by
  intro K _ _ j K₀ χ η A R₀ P hS hn Ψ hΨ
  obtain ⟨m, e, q, v, B0, r, A', h0, hfixq, hB0, hr, hfr, hAA', hfg, hv, hstd⟩ :=
    exists_isTranslationBall_isStandardEtale_of_setup hB hA hG hW hFS hFib hBS hS
  obtain ⟨R₀', hS'⟩ := exists_torusInvariantSetup_of_le hB hW hPt hS hAA' hfg hv
  have hh0 : h0 ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, hh0, _, _⟩ := hstd
    exact hh0
  have hh0A : h0 ∈ A' := mem_of_isStandardEtale hstd
  obtain ⟨C, hch, hden, hΨs, hh0m, ⟨f0, hf0A, hf00, hf0v, hf0m, hf0R⟩, hden0, hdenS, hT⟩ :=
    exists_framedSemistableRing_of_localUniformization hK hS hS' hn Ψ hΨ hh0 hv
  have hΨm : ∀ ψ ∈ Ψ, C.IsMonomial ψ := fun ψ hψ => (hΨs ψ hψ).1
  obtain ⟨Am, b, hchm, hmemm, hA'Am, hAmR, hxAm, hf0Am, hbA', hbm, hbd⟩ :=
    exists_isAffineChart_of_hasMonomialDenominators hB hRS C hfg hden hf0R
  obtain ⟨n', hstdm⟩ := exists_isStandardEtale_of_le hstd hA'Am hbA' (ne_zero_of_isMonomial C hbm) hf0A hf00 hbd
  let eqv : Fin m ⊕ Fin e ≃ Fin (m + e) := finSumFinEquiv
  have hrange : Set.range (Sum.elim q v) = Set.range (Sum.elim q v ∘ eqv.symm) :=
    (eqv.symm.surjective.range_comp _).symm
  refine ⟨A', R₀', Am, C, m + e, Sum.elim q v ∘ eqv.symm, RenameVariables.renameVars eqv B0,
    h0 * (h0 ^ n' * b) * (h0 ^ n' * f0), ?_, hΨs⟩
  have hmemh : h0 * (h0 ^ n' * b) * (h0 ^ n' * f0) ∈ Am :=
    hA'Am (mul_mem (mul_mem hh0A (mul_mem (pow_mem hh0A _) hbA')) (mul_mem (pow_mem hh0A _) hf0A))
  refine
    { setup := hS'
      chart := hch
      le := hAA'
      le' := hA'Am
      ch := hchm
      mem := hmemm
      den0 := hden0
      den1 := fun f hf => hden.2 f (hAmR hf)
      denS := hdenS
      psi := hΨm
      f0 := ⟨f0, hf0A, hf0v, hf0m⟩
      ball := RenameVariables.isTranslationBall_renameVars eqv hB0
      std := isStandardEtale_of_range_eq hrange hstdm
      h_mem := hmemh
      h_mon := isMonomial_mul C (isMonomial_mul C hh0m (isMonomial_mul C (isMonomial_pow C hh0m n') hbm))
        (isMonomial_mul C (isMonomial_pow C hh0m n') hf0m)
      div := fun i => ⟨hxAm i, ?_⟩
      push := ?_
      T_mem := hT }
  · have hprod : ∏ l, C.x l = C.x i * ∏ l ∈ Finset.univ.erase i, C.x l :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hxi := C.x_ne i
    have hpe : ∏ l ∈ Finset.univ.erase i, C.x l ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => C.x_ne l
    have e1 : h0 * (h0 ^ n' * b) * (h0 ^ n' * f0) / C.x i =
        h0 * (h0 ^ n' * b) * h0 ^ n' * (f0 / ∏ l, C.x l) * ∏ l ∈ Finset.univ.erase i, C.x l := by
      rw [hprod]
      field_simp
    rw [e1]
    have h0m := hA'Am hh0A
    exact mul_mem
      (mul_mem (mul_mem (mul_mem h0m (mul_mem (pow_mem h0m _) (hA'Am hbA'))) (pow_mem h0m _)) hf0Am)
      (prod_mem fun l _ => hxAm l)
  · intro H hH hkeep
    have hk0 := RenameVariables.mapsCoeffsInto_rescaleBy_of_renameVars eqv hkeep
    have hl' := (hB.spec_iff.1 hS'.mem).2
    have hp : ∀ p ∈ P, ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ →
        ∀ η₁, IsGaussPointOfBall η B0 Am m' η₁ → IsInvariantUnderUnitPolydisc η₁ p.τ := by
      intro p hp
      obtain ⟨S, hSf, -⟩ := hdenS p hp
      refine hPushedValuationInvariant η p.τ m e q v B0 Am S H r hS.val p.id0 hSf.isInvariantUnderUnitPolydisc (hfixq p hp) hB0 hr hfr hchm.1
        hchm.2.1 hH hk0 (fun f hf => (C.cen.2 f (hAmR hf)).1) hSf.frac hSf.car.2.1 (fun f hf => ?_)
      obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hl'.2 f (hSf.car.1 hf)
      exact ⟨a, hA'Am ha, c, hA'Am hc, toFun_eq_one_of_isUnitIn hS'.cen hcu, rfl⟩
    obtain ⟨m₀, hm0, hmin⟩ :=
      exists_pos_forall_le_forall_mem_list P (fun p m' => ∀ η₁, IsGaussPointOfBall η B0 Am m' η₁ → IsInvariantUnderUnitPolydisc η₁ p.τ) hp
    exact ⟨m₀, hm0, fun m' h1 h2 η₁ hpush p hpP =>
      hmin m' h1 h2 p hpP η₁ (RenameVariables.isGaussPointOfBall_of_renameVars eqv hpush)⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
