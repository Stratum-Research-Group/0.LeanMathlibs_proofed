import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorusCharacter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ}

lemma isUnit_prodOneAddXPow (R : Type*) [CommRing R] {n : ℕ} (a : Fin n → ℕ) : IsUnit (prodOneAddXPow R a) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_prodOneAddXPow]
  exact isUnit_one

theorem expansion_eq_C_mul_character_of_isTorusPresentation {G : TorusGrading vk K j} {p : LocalPresentation vk K} (hp : IsTorusPresentation G p) :
    ∃ h : p.N = j, ∀ l, ∀ f ∈ G.pc l, p.τ f = C f * character K (fun i => l (Fin.cast h i)) := by
  obtain ⟨-, -, h, hτ⟩ := hp
  refine ⟨h, fun l f hf => ?_⟩
  have hc := character_mul_prodOneAddXPow K (fun i : Fin p.N => l (Fin.cast h i))
  have hu := isUnit_prodOneAddXPow K (fun i : Fin p.N => (-l (Fin.cast h i)).toNat)
  simp only [prodOneAddXPow] at hc hu
  apply hu.mul_right_cancel
  rw [mul_assoc, hc]
  exact hτ l f hf

theorem algHom_ext_torusGrading {L : Type*} [CommRing L] [Algebra k L] (G : TorusGrading vk K j)
    (φ ψ : K →ₐ[k] L) (h : ∀ l, ∀ f ∈ G.pc l, φ f = ψ f) : φ = ψ := by
  have hle : (⨆ l, G.pc l) ≤ LinearMap.eqLocus φ.toLinearMap ψ.toLinearMap :=
    iSup_le fun l y hy => LinearMap.mem_eqLocus.mpr (h l y hy)
  have hsup : ∀ x ∈ ⨆ l, G.pc l, φ x = ψ x := fun x hx => LinearMap.mem_eqLocus.mp (hle hx)
  ext x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have hub : IsUnit (φ b) := (IsUnit.mk0 b hb0).map φ
  have hab : a / b * b = a := div_mul_cancel₀ a hb0
  apply hub.mul_right_cancel
  calc φ (a / b) * φ b = φ a := by rw [← map_mul, hab]
    _ = ψ a := hsup a ha
    _ = ψ (a / b) * ψ b := by rw [← map_mul, hab]
    _ = ψ (a / b) * φ b := by rw [hsup b hb]

noncomputable def homogeneousPieceMulChar (G : TorusGrading vk K j) (l : Fin j → ℤ) : G.pc l →ₗ[k] MvPowerSeries (Fin j) K :=
  (LinearMap.mulRight k (character K l)) ∘ₗ
    ((Algebra.ofId K (MvPowerSeries (Fin j) K)).restrictScalars k).toLinearMap ∘ₗ (G.pc l).subtype

lemma homogeneousPieceMulChar_apply (G : TorusGrading vk K j) (l : Fin j → ℤ) (f : G.pc l) : homogeneousPieceMulChar G l f = C (f : K) * character K l := by
  rfl

noncomputable def gradedSum (G : TorusGrading vk K j) : (Π₀ l, G.pc l) →ₗ[k] K := DFinsupp.lsum ℕ fun l => (G.pc l).subtype

noncomputable def dfinsuppToMvPowerSeries (G : TorusGrading vk K j) : (Π₀ l, G.pc l) →ₗ[k] MvPowerSeries (Fin j) K := DFinsupp.lsum ℕ (homogeneousPieceMulChar G)

lemma ker_gradedSum_eq_bot (G : TorusGrading vk K j) : LinearMap.ker (gradedSum G) = ⊥ := by
  exact LinearMap.ker_eq_bot.mpr G.indep.dfinsupp_lsum_injective

noncomputable def toMvPowerSeriesLinear (G : TorusGrading vk K j) : K →ₗ[k] MvPowerSeries (Fin j) K :=
  dfinsuppToMvPowerSeries G ∘ₗ (LinearMap.exists_leftInverse_of_injective (gradedSum G) (ker_gradedSum_eq_bot G)).choose

lemma toMvPowerSeriesLinear_of_mem_component (G : TorusGrading vk K j) (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    toMvPowerSeriesLinear G f = C f * character K l := by
  have hinv := (LinearMap.exists_leftInverse_of_injective (gradedSum G) (ker_gradedSum_eq_bot G)).choose_spec
  have hs : gradedSum G (DFinsupp.single l ⟨f, hf⟩) = f := by
    rw [gradedSum, DFinsupp.lsum_single]
    rfl
  have key : (LinearMap.exists_leftInverse_of_injective (gradedSum G) (ker_gradedSum_eq_bot G)).choose f =
      DFinsupp.single l ⟨f, hf⟩ := by
    conv_lhs => rw [← hs]
    rw [← LinearMap.comp_apply, hinv, LinearMap.id_apply]
  rw [toMvPowerSeriesLinear, LinearMap.comp_apply, key, dfinsuppToMvPowerSeries, DFinsupp.lsum_single,
    homogeneousPieceMulChar_apply]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
