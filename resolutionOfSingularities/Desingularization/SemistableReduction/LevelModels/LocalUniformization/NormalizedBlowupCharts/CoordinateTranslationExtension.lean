import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.UnitScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K' Kc : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc] {σ : Type}

theorem apply_eq_map_of_isExtensionFixing {ι : Type} {κ : Kc →ₐ[k] K'} {w : ι → K'} {αc : PowerSeriesHom vk Kc σ} {α' : PowerSeriesHom vk K' σ}
    (h : IsExtensionFixing κ w αc α') (f : Kc) : α' (κ f) = MvPowerSeries.map (κ : Kc →+* K') (αc f) := by
  ext d
  rw [coeff_map]
  exact h.1 f d

theorem map_complementaryCoord_mul_prod_boundaryCoord {η₁ : SeminormPoint vk K'} (C' : FramedSemistableRing η₁) (α : PowerSeriesHom vk K' σ) :
    α C'.complementaryCoord * ∏ i, α (C'.x i) = C (algebraMap k K' C'.ϖ) := by
  rw [← map_prod, ← map_mul, FramedSemistableRing.complementaryCoord,
    div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => C'.x_ne i),
    AlgHom.commutes, MvPowerSeries.algebraMap_apply]

theorem exists_isCoordinateTranslation_extension (hGE : GaussExtensionProperties vk) {ζ : SeminormPoint vk Kc} {η₁ : SeminormPoint vk K'} (Cr : FramedSemistableRing ζ) (C' : FramedSemistableRing η₁) (em : Cr.CoordIndex ↪ C'.CoordIndex)
    {s : ℕ} (nv : Fin s → C'.CoordIndex) (κ : Kc →ₐ[k] K') (w : Fin s → K') {ι' : Type} [Finite ι'] (w' : ι' → K') (hw' : IsPurelyTranscendentalBy κ w')
    (hww : ∀ b, ∃ a, w b = w' a) (hem : ∀ a, C'.coord (em a) = κ (Cr.coord a) ∧ C'.isMultiplicative (em a) = Cr.isMultiplicative a)
    (hnv : ∀ b, C'.coord (nv b) = w b) (hdis : ∀ a b, em a ≠ nv b) (hcov : ∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b)
    (l : Cr.CoordIndex) (αc : PowerSeriesHom vk Kc Unit) (hax : Cr.IsCoordinateTranslation l αc) :
    ∃ α' : PowerSeriesHom vk K' Unit, IsDeformationMap α' ∧ IsExtensionFixing κ w' αc α' ∧ C'.IsCoordinateTranslation (em l) α' := by
  obtain ⟨α', hmove, hext⟩ := (hGE.extM hw').1 αc hax.1
  refine ⟨α', hmove, hext, hmove, map_complementaryCoord_mul_prod_boundaryCoord C' α', fun i => ?_⟩
  rcases hcov i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [(hem a).1, apply_eq_map_of_isExtensionFixing hext, hax.2.2 a, (hem a).2]
    by_cases h : a = l
    · subst h
      simp only [if_true]
      split_ifs <;> simp [map_mul, map_add]
    · rw [if_neg h, if_neg (fun h' => h (em.injective h'))]
      simp
  · obtain ⟨a, ha⟩ := hww b
    rw [hnv b, ha, hext.2 a, if_neg (fun h' => hdis l b h'.symm)]

theorem exists_isCoordinateTranslation_adjoined_coord (hB : PowerSeriesExtensionProperties vk) {ζ : SeminormPoint vk Kc} {η₁ : SeminormPoint vk K'} (Cr : FramedSemistableRing ζ) (C' : FramedSemistableRing η₁) (em : Cr.CoordIndex ↪ C'.CoordIndex)
    {s : ℕ} (nv : Fin s → C'.CoordIndex) (κ : Kc →ₐ[k] K') (w : Fin s → K') (hV : IsPurelyTranscendentalBy κ w)
    (hem : ∀ a, C'.coord (em a) = κ (Cr.coord a)) (hnv : ∀ b, C'.coord (nv b) = w b ∧ C'.isMultiplicative (nv b) = true)
    (hnvinj : Function.Injective nv) (hdis : ∀ a b, em a ≠ nv b) (hcov : ∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b)
    (b : Fin s) : ∃ τ : PowerSeriesHom vk K' Unit, IsDeformationMap τ ∧ (∀ f, τ (κ f) = C (κ f)) ∧
      (∀ a, τ (w a) = if a = b then C (w a) * (1 + X ()) else C (w a)) ∧ C'.IsCoordinateTranslation (nv b) τ := by
  classical
  let ψ : Kc →ₐ[k] MvPowerSeries Unit K' := (IsScalarTower.toAlgHom k K' (MvPowerSeries Unit K')).comp κ
  have hψ : ∀ f, ψ f = C (κ f) := fun f => by
    simp only [ψ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  obtain ⟨τ, hmove, hτ1, hτ2⟩ := hB.ext κ w ψ
    (fun a => if a = b then C (w a) * (1 + X ()) else C (w a)) hV.1 hV.2
    (fun f => by rw [hψ]; simp) (fun a => by split_ifs <;> simp)
  have h1 : ∀ f, τ (κ f) = C (κ f) := fun f => by rw [hτ1, hψ]
  refine ⟨τ, hmove, h1, hτ2, hmove, map_complementaryCoord_mul_prod_boundaryCoord C' τ, fun i => ?_⟩
  rcases hcov i with ⟨a, rfl⟩ | ⟨b', rfl⟩
  · rw [hem a, h1, if_neg (hdis a b)]
  · rw [(hnv b').1, hτ2, (hnv b').2]
    by_cases h : b' = b
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (hnvinj h'))]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
