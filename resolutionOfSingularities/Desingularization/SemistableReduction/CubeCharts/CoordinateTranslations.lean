import Desingularization.SemistableReduction.CubeCharts.UnitMultipleOperations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K' Kc : Type u} [Field k] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc] {σ : Type}

theorem apply_eq_map_of_extendsFixing {ι : Type} {κ : Kc →ₐ[k] K'} {w : ι → K'} {αc : SeriesAlgHom k Kc σ} {α' : SeriesAlgHom k K' σ}
    (h : ExtendsFixing κ w αc α') (f : Kc) : α' (κ f) = MvPowerSeries.map (κ : Kc →+* K') (αc f) := by
  ext d
  rw [coeff_map]
  exact h.1 f d

theorem exists_isCoordinateTranslation_extendsFixing (hGE : GaussExtensionProperties k) {ζ : Desingularization.LogRegularModels.SeminormPoint k Kc} {η₁ : Desingularization.LogRegularModels.SeminormPoint k K'} (Cr : LogCoordinateSystem ζ) (C' : LogCoordinateSystem η₁) (em : Cr.CoordinateIndex ↪ C'.CoordinateIndex)
    {s : ℕ} (nv : Fin s → C'.CoordinateIndex) (κ : Kc →ₐ[k] K') (w : Fin s → K') {ι' : Type} (w' : ι' → K') (hw' : IsPureTranscendentalExtension κ w')
    (hww : ∀ b, ∃ a, w b = w' a) (hem : ∀ a, C'.coord (em a) = κ (Cr.coord a) ∧ C'.isMonomialIndex (em a) = Cr.isMonomialIndex a)
    (hnv : ∀ b, C'.coord (nv b) = w b) (hdis : ∀ a b, em a ≠ nv b) (hcov : ∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b)
    (l : Cr.CoordinateIndex) (αc : SeriesAlgHom k Kc Unit) (hax : Cr.IsCoordinateTranslation l αc) :
    ∃ α' : SeriesAlgHom k K' Unit, IsDeformation α' ∧ ExtendsFixing κ w' αc α' ∧ C'.IsCoordinateTranslation (em l) α' := by
  obtain ⟨α', hmove, hext⟩ := (hGE.extM hw').1 αc hax.1
  refine ⟨α', hmove, hext, hmove, fun i => ?_⟩
  rcases hcov i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [(hem a).1, apply_eq_map_of_extendsFixing hext, hax.2 a, (hem a).2]
    by_cases h : a = l
    · subst h
      simp only [if_true]
      split_ifs <;> simp [map_mul, map_add]
    · rw [if_neg h, if_neg (fun h' => h (em.injective h'))]
      simp
  · obtain ⟨a, ha⟩ := hww b
    rw [hnv b, ha, hext.2 a, if_neg (fun h' => hdis l b h'.symm)]

theorem exists_isCoordinateTranslation_one_add_X (hB : DeformationExtensionProperties k) {ζ : Desingularization.LogRegularModels.SeminormPoint k Kc} {η₁ : Desingularization.LogRegularModels.SeminormPoint k K'} (Cr : LogCoordinateSystem ζ) (C' : LogCoordinateSystem η₁) (em : Cr.CoordinateIndex ↪ C'.CoordinateIndex)
    {s : ℕ} (nv : Fin s → C'.CoordinateIndex) (κ : Kc →ₐ[k] K') (w : Fin s → K') (hV : IsPureTranscendentalExtension κ w)
    (hem : ∀ a, C'.coord (em a) = κ (Cr.coord a)) (hnv : ∀ b, C'.coord (nv b) = w b ∧ C'.isMonomialIndex (nv b) = true)
    (hnvinj : Function.Injective nv) (hdis : ∀ a b, em a ≠ nv b) (hcov : ∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b)
    (b : Fin s) : ∃ τ : SeriesAlgHom k K' Unit, IsDeformation τ ∧ (∀ f, τ (κ f) = C (κ f)) ∧
      (∀ a, τ (w a) = if a = b then C (w a) * (1 + X ()) else C (w a)) ∧ C'.IsCoordinateTranslation (nv b) τ := by
  classical
  let ψ : Kc →ₐ[k] MvPowerSeries Unit K' := (IsScalarTower.toAlgHom k K' (MvPowerSeries Unit K')).comp κ
  have hψ : ∀ f, ψ f = C (κ f) := fun f => by
    simp only [ψ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  obtain ⟨τ, hmove, hτ1, hτ2⟩ := hB.ext κ w ψ (fun a => if a = b then C (w a) * (1 + X ()) else C (w a)) hV.1 hV.2
    (fun f => by rw [hψ]; simp) (fun a => by split_ifs <;> simp)
  have h1 : ∀ f, τ (κ f) = C (κ f) := fun f => by rw [hτ1, hψ]
  refine ⟨τ, hmove, h1, hτ2, hmove, fun i => ?_⟩
  rcases hcov i with ⟨a, rfl⟩ | ⟨b', rfl⟩
  · rw [hem a, h1, if_neg (hdis a b)]
  · rw [(hnv b').1, hτ2, (hnv b').2]
    by_cases h : b' = b
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (hnvinj h'))]
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
