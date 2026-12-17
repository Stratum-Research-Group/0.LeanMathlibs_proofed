import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.VariableTorusComposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MonomialsAndUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialsOfFramedRings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {η : SeminormPoint vk K} (C : FramedSemistableRing η)

theorem isMonomial_mul {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates.isMonomial_mul C hf hg

theorem isMonomial_inv {f : K} (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates.isMonomial_inv C hf

theorem isMonomial_pow {f : K} (hf : C.IsMonomial f) (n : ℕ) : C.IsMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | succ n ih => rw [pow_succ]; exact isMonomial_mul C ih hf

theorem isMonomial_zpow {f : K} (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isMonomial_pow C hf n
  | negSucc n => rw [zpow_negSucc]; exact isMonomial_inv C (isMonomial_pow C hf _)

theorem isMonomial_prod_zpow {ι : Type} (s : Finset ι) (y : ι → K) (a : ι → ℤ) (h : ∀ l ∈ s, C.IsMonomial (y l)) :
    C.IsMonomial (∏ l ∈ s, y l ^ a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isMonomial_of_isUnitIn C (isUnitIn_one _)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    exact isMonomial_mul C (isMonomial_zpow C (h b (Finset.mem_insert_self b s)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem isMonomial_map {η' : SeminormPoint vk K'} (C' : FramedSemistableRing η') (φ : K →ₐ[k] K')
    (hx : ∀ l, C'.IsMonomial (φ (C.x l))) (hx' : ∀ l, C'.IsMonomial (φ (C.x' l))) (hu : ∀ e, IsUnitIn C.R e → IsUnitIn C'.R (φ e)) {f : K}
    (hf : C.IsMonomial f) : C'.IsMonomial (φ f) := by
  obtain ⟨γ, a, b, hγ, ha⟩ := hf
  have hne : algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) (SemistableChartLogCoordinates.prod_boundaryCoord_zpow_ne_zero C a)) (SemistableChartLogCoordinates.prod_frameCoord_zpow_ne_zero C b)
  have hf : f = (f / (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j)) *
      (algebraMap k K γ * (∏ i, C.x i ^ a i) * ∏ j, C.x' j ^ b j) := (div_mul_cancel₀ _ hne).symm
  rw [hf, map_mul]
  simp only [map_mul, map_prod, map_zpow₀, AlgHom.commutes]
  exact isMonomial_mul_of_isUnitIn C' (hu _ ha) (isMonomial_mul C' (isMonomial_mul C' (isMonomial_algebraMap C' hγ) (isMonomial_prod_zpow C' _ _ _ fun l _ => hx l))
    (isMonomial_prod_zpow C' _ _ _ fun l _ => hx' l))

end

section
variable {k K' K'' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']

theorem map_mem_of_mem_spec_of_hasCenter (hB : SpecLocalizationProperties vk) {S R : Subalgebra vk.integer K'} (hR : R ∈ spec S) {w : SeminormPoint vk K'} (hc : w.HasCenter R)
    (i' : K' →ₐ[k] K'') {w'' : SeminormPoint vk K''} (hres : ∀ f, w.v f = w''.v (i' f)) {T : Subalgebra vk.integer K''}
    (hcT : w''.HasCenter T) (hS : ∀ f ∈ S, i' f ∈ T) : ∀ f ∈ R, i' f ∈ T := by
  intro f hf
  obtain ⟨-, -, hfr⟩ := hB.spec_iff.1 hR
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr f hf
  have hb1 : w''.v (i' b) = 1 := by rw [← hres]; exact toFun_eq_one_of_isUnitIn hc hbu
  have hbT := isUnitIn_of_hasCenter hcT (hS b hb) hb1
  rw [map_div₀, div_eq_mul_inv]
  exact T.mul_mem (hS a ha) hbT.2.2

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension
