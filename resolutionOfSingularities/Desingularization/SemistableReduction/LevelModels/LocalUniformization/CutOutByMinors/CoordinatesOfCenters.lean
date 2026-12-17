import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MonomialColonSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_of_hasCenter {η : SeminormPoint vk K} {R S : Subalgebra vk.integer K} (hR : η.HasCenter R) (hS : η.HasCenter S) {b : K} (hbS : b ∈ S)
    (hb : IsUnitIn R b) : IsUnitIn S b := by
  by_contra hn
  exact ((hR.2 b hb.1).2.1 (((hS.2 b hbS).2).2 hn)) hb

theorem toFun_eq_one_of_isUnitIn {η : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hR : η.HasCenter R) {e : K} (he : IsUnitIn R e) : η.v e = 1 :=
  le_antisymm (hR.2 e he.1).1 (not_lt.1 fun h => ((hR.2 e he.1).2.1 h) he)

theorem le_of_hasCenter (hB : SpecLocalizationProperties vk) {η : SeminormPoint vk K} {A R S : Subalgebra vk.integer K} (hRsp : R ∈ spec A) (hR : η.HasCenter R)
    (hS : η.HasCenter S) (hAS : A ≤ S) : R ≤ S := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((hB.spec_iff).1 hRsp).2.2 x hx
  rw [div_eq_mul_inv]
  exact S.mul_mem (hAS ha) (isUnitIn_of_hasCenter hR hS (hAS hb) hbu).2.2

theorem preservesCoordinates_of_mem_spec (hB : SpecLocalizationProperties vk) (hR : SemistableChartLogCoordinates vk) (hKD : MapsCoeffsIntoDescends vk) {σ : Type} {η' η₁' : SeminormPoint vk K'} (C' : FramedSemistableRing η')
    (C₁ : FramedSemistableRing η₁') (R' : Subalgebra vk.integer K') (p : K') (τ : PowerSeriesHom vk K' σ) (hτ : IsDeformationMap τ)
    (hRz : R' ≤ C'.R) (hz1 : C₁.R ∈ spec C'.R) (hp : p ∈ C'.R) (hp0 : p ≠ 0)
    (hsat : ∀ f ∈ C₁.R, ∀ n : ℕ, p ^ n * f ∈ C'.R → f ∈ C'.R)
    (hmono : ∀ m ∈ C'.R, m ∈ monomials (CubeTowers.principalIdeal p) C'.R ↔ C'.IsMonomial m)
    (hden : C'.HasMonomialDenominators R') (hr : C'.r = C₁.r) (hxr : ∀ l, IsUnitIn C₁.R (C'.x l / C₁.x (Fin.cast hr l)))
    (hxs : ∀ j, C₁.IsMonomial (C'.x' j)) (hk1 : C₁.PreservesCoordinates τ) (hcoef : ∀ f ∈ R', HasCoeffsIn (away C'.R p : Set K') (τ f)) : C'.PreservesCoordinates τ := by
  have hpt := hB.pt C'.pt
  have hz1' : C'.R ≤ C₁.R := (hB.spec_iff.1 hz1).2.1
  have hx1 : ∀ l, C₁.IsMonomial (C'.x l) := fun l => by
    have e := div_mul_cancel₀ (C'.x l) (C₁.x_ne (Fin.cast hr l))
    rw [← e]
    exact isMonomial_mul_of_isUnitIn C₁ (hxr l) (isMonomial_boundaryCoord C₁ _)
  have hmon1 : ∀ b, C'.IsMonomial b → C₁.IsMonomial b := fun b hb =>
    isMonomial_map hR C' C₁ (AlgHom.id k K') hx1 hxs (fun e he => isUnitIn_of_le hz1' he) hb
  obtain ⟨hk, hsc⟩ := hKD τ R' C'.R C₁.R p hτ hpt.1 hRz hz1' hp hp0 hsat
    (fun f hf d => (hB.mem_away hp hp0).1 (hcoef f hf d))
    (fun f hf => by
      obtain ⟨b, hb, hbm, hfb⟩ := hden.2 f hf
      exact ⟨b, hb, (hmono b (hRz hb)).2 hbm, hfb⟩)
    hk1.1
    (fun b hb => (hR.mon C₁).2.2.2.2 τ hτ hk1 b (hmon1 b ((hmono b hb.1).1 hb)))
  exact ⟨hk, fun l => hsc _ ((hmono _ ((hR.mon C').1 l).1).2 (isMonomial_boundaryCoord C' l)),
    fun j => hsc _ ((hmono _ (frameCoord_mem_nonunitsIn C' j).1).2 (isMonomial_frameCoord C' j))⟩
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
