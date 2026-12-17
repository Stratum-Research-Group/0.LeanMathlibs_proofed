import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InducedTorusPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_map_of_residueImage_le {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hR : R ≤ ξ) (hR' : residueImage ρ R ≤ R') (δ : ξ) (hδ : IsUnitIn R (δ : K)) : IsUnitIn R' (ρ δ) := by
  obtain ⟨h1, h2, h3⟩ := hδ
  let ε : ξ := ⟨(δ : K)⁻¹, hR h3⟩
  have hm : δ * ε = 1 := Subtype.ext (by simp [ε, mul_inv_cancel₀ h2])
  have hm' : ρ δ * ρ ε = 1 := by rw [← map_mul, hm, map_one]
  refine ⟨hR' (Subalgebra.mem_map.mpr ⟨δ, h1, rfl⟩), left_ne_zero_of_mul_eq_one hm', ?_⟩
  rw [inv_eq_of_mul_eq_one_right hm']
  exact hR' (Subalgebra.mem_map.mpr ⟨ε, h3, rfl⟩)

theorem hasCoeffsIn_map_liftCoeffs_of_residueImage_le {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hR' : residueImage ρ R ≤ R') {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F)
    (hFR : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R' : Set K') (map ρ.toRingHom (liftCoeffs hF)) := by
  intro d
  rw [coeff_map, coeff_liftCoeffs]
  exact hR' (Subalgebra.mem_map.mpr ⟨_, hFR d, rfl⟩)

theorem constantCoeff_liftCoeffs_eq_zero {ξ : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F)
    (h0 : constantCoeff F = 0) : constantCoeff (liftCoeffs hF) = 0 :=
  Subtype.ext (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftCoeffs]; simp [h0])

theorem exists_isReparametrization_of_inducesPresentation (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p q : LocalPresentation k K) (p' q' : LocalPresentation k K')
    (R : Subalgebra k K) (R' : Subalgebra k K') : Function.Surjective ρ → R ≤ ξ → residueImage ρ R ≤ R' →
    InducesPresentation ξ ρ p p' → InducesPresentation ξ ρ q q' → (∃ c, IsReparametrization R c ∧ ∀ f, q.τ f = subst c (p.τ f)) →
      ∃ c, IsReparametrization R' c ∧ ∀ f, q'.τ f = subst c (p'.τ f) := by
  intro hs hR hR' hp hq hc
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
  let cξ : Fin N' → MvPowerSeries (Fin M') ξ := fun i => liftCoeffs (hcξ i)
  have hc0 : ∀ i, constantCoeff (cξ i) = 0 := fun i => constantCoeff_liftCoeffs_eq_zero _ (hc i).2
  refine ⟨fun i => map ρ.toRingHom (cξ i), ⟨fun i => ⟨hasCoeffsIn_map_liftCoeffs_of_residueImage_le ρ hR' _ (hc i).1, ?_⟩, hCoeffBound, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc0 i, map_zero]
  · let Mξ : Matrix (Fin N') (Fin N') ξ :=
      Matrix.of fun i l => coeff (Finsupp.single (Fin.cast hCoeffBound.symm l) 1) (cξ i)
    have h1 : IsUnitIn R ((ξ.val.toRingHom) Mξ.det) := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      exact hdet
    have h2 : IsUnitIn R' (ρ.toRingHom Mξ.det) := isUnitIn_map_of_residueImage_le ρ hR hR' Mξ.det h1
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at h2
    exact h2
  · intro x
    obtain ⟨f, rfl⟩ := hs x
    obtain ⟨Gp, hp1, hp2⟩ := hp.exists_mvPowerSeries_map_eq f
    obtain ⟨Gq, hq1, hq2⟩ := hq.exists_mvPowerSeries_map_eq f
    have key : Gq = subst cξ Gp := map_val_injective ξ _ (by
      rw [map_subst_of_constantCoeff_eq_zero _ cξ hc0, hq1, hp1]
      have : (fun i => map ξ.val.toRingHom (cξ i)) = c := funext fun i => map_liftCoeffs _
      rw [this]
      exact heq f)
    show υ' (ρ f) = subst (fun i => map ρ.toRingHom (cξ i)) (τ' (ρ f))
    rw [← hq2, ← hp2, key, map_subst_of_constantCoeff_eq_zero _ cξ hc0]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties
