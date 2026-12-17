import Desingularization.SemistableReduction.SncBlowups.MonomialLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_of_hasCenter {η : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K} (hR : η.HasCenter R) (hS : η.HasCenter S) {b : K} (hbS : b ∈ S)
    (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn S b := by
  by_contra hn
  exact ((hR.2 b hb.1).2.1 (((hS.2 b hbS).2).2 hn)) hb

theorem toFun_eq_one_of_isUnitIn {η : Desingularization.LogRegularModels.SeminormPoint k K} {R : Subalgebra k K} (hR : η.HasCenter R) {e : K} (he : Desingularization.LogRegularModels.IsUnitIn R e) : η.v e = 1 :=
  le_antisymm (hR.2 e he.1).1 (not_lt.1 fun h => ((hR.2 e he.1).2.1 h) he)

theorem le_of_hasCenter_of_mem_spec (hB : SubalgebraSpectrumProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} {A R S : Subalgebra k K} (hRsp : R ∈ Desingularization.LogRegularModels.spec A) (hR : η.HasCenter R)
    (hS : η.HasCenter S) (hAS : A ≤ S) : R ≤ S := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := ((hB.spec_iff).1 hRsp).2.2 x hx
  rw [div_eq_mul_inv]
  exact S.mul_mem (hAS ha) (isUnitIn_of_hasCenter hR hS (hAS hb) hbu).2.2

theorem preservesChart_of_localization (hB : SubalgebraSpectrumProperties k) (hR : RegularChartLogCoordCorrespondence k) (hKD : PreservesCoeffsDescendsToSpecialization k) {σ : Type} {η' η₁' : Desingularization.LogRegularModels.SeminormPoint k K'} (C' : LogCoordinateSystem η')
    (C₁ : LogCoordinateSystem η₁') (R' : Subalgebra k K') (p : K') (τ : SeriesAlgHom k K' σ) (hτ : IsDeformation τ)
    (hRz : R' ≤ C'.R) (hz1 : C₁.R ∈ Desingularization.LogRegularModels.spec C'.R) (hp : p ∈ C'.R) (hp0 : p ≠ 0)
    (hsat : ∀ f ∈ C₁.R, ∀ n : ℕ, p ^ n * f ∈ C'.R → f ∈ C'.R)
    (hmono : ∀ m ∈ C'.R, m ∈ Desingularization.LogRegularModels.monomials (Cubes.principalIdeal p) C'.R ↔ C'.IsMonomial m)
    (hden : C'.HasMonomialDenominators R') (hr : C'.r = C₁.r) (hxr : ∀ l, Desingularization.LogRegularModels.IsUnitIn C₁.R (C'.x l / C₁.x (Fin.cast hr l)))
    (hk1 : C₁.PreservesChart τ) (hcoef : ∀ f ∈ R', HasCoeffsIn (away C'.R p : Set K') (τ f)) : C'.PreservesChart τ := by
  have hpt := hB.pt C'.pt
  have hz1' : C'.R ≤ C₁.R := (hB.spec_iff.1 hz1).2.1
  have hx1 : ∀ l, C₁.IsMonomial (C'.x l) := fun l => by
    have e := div_mul_cancel₀ (C'.x l) (C₁.x_ne (Fin.cast hr l))
    rw [← e]
    exact isMonomial_unit_mul C₁ (hxr l) (isMonomial_monomialCoord C₁ _)
  have hmon1 : ∀ b, C'.IsMonomial b → C₁.IsMonomial b := fun b hb =>
    isMonomial_map hR C' C₁ (AlgHom.id k K') hx1 (fun e he => isUnitIn_of_le hz1' he) hb
  obtain ⟨hk, hsc⟩ := hKD τ R' C'.R C₁.R p hτ hpt.1 hRz hz1' hp hp0 hsat
    (fun f hf d => (hB.mem_away hp hp0).1 (hcoef f hf d))
    (fun f hf => by
      obtain ⟨b, hb, hbm, hfb⟩ := hden.2 f hf
      exact ⟨b, hb, (hmono b (hRz hb)).2 hbm, hfb⟩)
    hk1.1
    (fun b hb => (hR.mon C₁).2.2.2.2 τ hτ hk1 b (hmon1 b ((hmono b hb.1).1 hb)))
  exact ⟨hk, fun l => hsc _ ((hmono _ ((hR.mon C').1 l).1).2 (isMonomial_monomialCoord C' l))⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
