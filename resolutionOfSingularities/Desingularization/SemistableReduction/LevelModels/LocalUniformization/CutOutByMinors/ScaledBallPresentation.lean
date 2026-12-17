import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ClosedUnitBallCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ScaledBallExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_rescaleBy {σ : Type} (w : K') (τ : K' → MvPowerSeries σ K') (f : K') (d : σ →₀ ℕ) :
    coeff d (rescaleBy (fun _ => w) τ f) = w ^ Finsupp.degree d * coeff d (τ f) := by
  simp only [rescaleBy, coeff_rescale]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem isScaledExtension_of_isExtensionFixing (i : K →ₐ[k] K') (w : K') {σ : Type} (B : PowerSeriesHom vk K σ) (q' ψ : PowerSeriesHom vk K' σ) (hq' : IsDeformationMap q')
    (hE : IsExtensionFixing i ![w] B q') (hψ : ∀ f, ψ f = rescaleBy (fun _ => w) q' f) : IsScaledExtension i w B ψ := by
  classical
  refine ⟨fun f => ?_, fun f d => ?_, ?_⟩
  · have h := coeff_rescaleBy w q' f 0
    rw [← hψ] at h
    rw [← coeff_zero_eq_constantCoeff_apply, h, map_zero, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply]
    exact hq' f
  · rw [hψ, coeff_rescaleBy, hE.1]
  · have h2 : q' w = C w := hE.2 0
    ext d
    rw [hψ, coeff_rescaleBy, h2, coeff_C]
    by_cases hd : d = 0
    · subst hd; simp
    · simp [hd]

theorem apply_map_eq_C_add_C_mul_X_of_isTranslationBy (i : K →ₐ[k] K') (w : K') {N : ℕ} (B : PowerSeriesHom vk K (Fin N)) (x : Fin N → K) (ψ : PowerSeriesHom vk K' (Fin N))
    (hT : IsTranslationBy B x (fun _ => false) X 1) (hS : IsScaledExtension i w B ψ) (l : Fin N) :
    ψ (i (x l)) = C (i (x l)) + C w * X l := by
  classical
  ext d
  rw [hS.2.1, hT l]
  simp only [Bool.false_eq_true, if_false, map_one, one_mul, map_add, coeff_C, coeff_X, coeff_C_mul]
  by_cases h0 : d = 0
  · subst h0
    have : (0 : Fin N →₀ ℕ) ≠ Finsupp.single l 1 := fun h => by
      have := congrArg (fun f => f l) h; simp at this
    simp [this]
  · by_cases h1 : d = Finsupp.single l 1
    · subst h1; simp
    · simp [h0, h1]

theorem hasCoeffsIn_mul {σ : Type} (S : Subalgebra vk.integer K') {F G : MvPowerSeries σ K'} (hF : HasCoeffsIn (S : Set K') F)
    (hG : HasCoeffsIn (S : Set K') G) : HasCoeffsIn (S : Set K') (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact S.sum_mem fun p _ => S.mul_mem (hF _) (hG _)

theorem scalesByUnit_mul {σ : Type} (S : Subalgebra vk.integer K') (τ : PowerSeriesHom vk K' σ) {a b : K'} (ha : ScalesByUnit (S : Set K') τ a)
    (hb : ScalesByUnit (S : Set K') τ b) : ScalesByUnit (S : Set K') τ (a * b) := by
  classical
  obtain ⟨p, hp, hp1, hpa⟩ := ha
  obtain ⟨q, hq, hq1, hqb⟩ := hb
  refine ⟨p * q, hasCoeffsIn_mul S hp hq, by rw [map_mul, hp1, hq1, one_mul], ?_⟩
  rw [map_mul, hpa, hqb, map_mul]
  ring

theorem scalesByUnit_mono {σ : Type} {S S' : Set K'} (hle : S ⊆ S') {τ : K' → MvPowerSeries σ K'} {a : K'}
    (h : ScalesByUnit S τ a) : ScalesByUnit S' τ a := by
  obtain ⟨p, hp, hp1, hpa⟩ := h
  exact ⟨p, fun d => hle (hp d), hp1, hpa⟩

def scaledBallPresentation {N : ℕ} (τ : PowerSeriesHom vk K' (Fin N)) (hm : IsDeformationMap τ) (w : K') (hw : τ w = C w) (hl : MapsFieldOfDefinitionToPowerSeries vk τ) : LocalPresentation vk K' :=
  ⟨N, τ, hm, w, fun _ => false, hw, hl⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ScaledBallExtension
