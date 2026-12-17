import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InducedTorusPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_map_of_le {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}
    (hR : R ≤ ξ) (hR' : residueImage ρ R ≤ R') (δ : ξ) (hδ : IsUnitIn R (δ : K)) : IsUnitIn R' (ρ δ) := by
  obtain ⟨h1, h2, h3⟩ := hδ
  let ε : ξ := ⟨(δ : K)⁻¹, hR h3⟩
  have hm : δ * ε = 1 := Subtype.ext (by simp [ε, mul_inv_cancel₀ h2])
  have hm' : ρ δ * ρ ε = 1 := by rw [← map_mul, hm, map_one]
  refine ⟨hR' (Subalgebra.mem_map.mpr ⟨δ, h1, rfl⟩), left_ne_zero_of_mul_eq_one hm', ?_⟩
  rw [inv_eq_of_mul_eq_one_right hm']
  exact hR' (Subalgebra.mem_map.mpr ⟨ε, h3, rfl⟩)

theorem hasCoeffsIn_map_liftToSubalgebra {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'}
    (hR' : residueImage ρ R ≤ R') {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F)
    (hFR : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R' : Set K') (map ρ.toRingHom (liftToSubalgebra hF)) := by
  intro d
  rw [coeff_map, coeff_liftToSubalgebra]
  exact hR' (Subalgebra.mem_map.mpr ⟨_, hFR d, rfl⟩)

theorem constantCoeff_liftToSubalgebra_eq_zero {ξ : Subalgebra vk.integer K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F)
    (h0 : constantCoeff F = 0) : constantCoeff (liftToSubalgebra hF) = 0 :=
  Subtype.ext (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftToSubalgebra]; simp [h0])

theorem exists_isChangeOfParameters_of_inducesPresentation (hRLev : ResidueMapPreservesLargeFieldOfDefinition vk) (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (p q : LocalPresentation vk K) (p' q' : LocalPresentation vk K')
    (R : Subalgebra vk.integer K) (R' : Subalgebra vk.integer K') : Function.Surjective ρ → IsPoint ξ → R ≤ ξ → residueImage ρ R ≤ R' →
    InducesPresentation ξ ρ p p' → InducesPresentation ξ ρ q q' → (∃ c, IsChangeOfParameters R c ∧ ∀ f, q.τ f = subst c (p.τ f)) →
      ∃ c, IsChangeOfParameters R' c ∧ ∀ f, q'.τ f = subst c (p'.τ f) := by
  intro hs hpt hR hR' hp hq hc
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  rcases q with ⟨M, υ, j0, U, η, fU⟩
  rcases q' with ⟨M', υ', j0', U', η', fU'⟩
  obtain ⟨hN, -⟩ := id hp
  obtain ⟨hM, -⟩ := id hq
  subst hN hM
  rw [inducesPresentation_mk_iff] at hp hq
  obtain ⟨-, -, hp⟩ := hp
  obtain ⟨-, -, hq⟩ := hq
  obtain ⟨c, ⟨hc, hCoeffBound, hdet⟩, heq⟩ := hc
  have hcξ : ∀ i, HasCoeffsIn (ξ : Set K) (c i) := fun i d => hR ((hc i).1 d)
  let cξ : Fin N' → MvPowerSeries (Fin M') ξ := fun i => liftToSubalgebra (hcξ i)
  have hc0 : ∀ i, constantCoeff (cξ i) = 0 := fun i => constantCoeff_liftToSubalgebra_eq_zero _ (hc i).2.1
  refine ⟨fun i => map ρ.toRingHom (cξ i), ⟨fun i => ⟨hasCoeffsIn_map_liftToSubalgebra ρ hR' _ (hc i).1, ?_,
    hasCoeffsInFieldOfDefinition_map_liftToSubalgebra hRLev (isResidueMap_of_isPoint_of_surjective hpt hs) hpt _ (hc i).2.2⟩, hCoeffBound, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc0 i, map_zero]
  · let Mξ : Matrix (Fin N') (Fin N') ξ :=
      Matrix.of fun i l => coeff (Finsupp.single (Fin.cast hCoeffBound.symm l) 1) (cξ i)
    have h1 : IsUnitIn R ((ξ.val.toRingHom) Mξ.det) := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      exact hdet
    have h2 : IsUnitIn R' (ρ.toRingHom Mξ.det) := isUnitIn_map_of_le ρ hR hR' Mξ.det h1
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at h2
    exact h2
  · intro x
    obtain ⟨f, rfl⟩ := hs x
    obtain ⟨Gp, hp1, hp2⟩ := hp.exists_mvPowerSeries_map_eq f
    obtain ⟨Gq, hq1, hq2⟩ := hq.exists_mvPowerSeries_map_eq f
    have key : Gq = subst cξ Gp := map_val_injective ξ _ (by
      rw [map_subst _ cξ hc0, hq1, hp1]
      have : (fun i => map ξ.val.toRingHom (cξ i)) = c := funext fun i => map_liftToSubalgebra _
      rw [this]
      exact heq f)
    show υ' (ρ f) = subst (fun i => map ρ.toRingHom (cξ i)) (τ' (ρ f))
    rw [← hq2, ← hp2, key, map_subst _ cξ hc0]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
