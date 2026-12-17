import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelFieldTranscendenceDegree
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t}

theorem forall_mem_genericPoint_of_compatible {XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S} {c : ℕ} {H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t c} (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H)
    (hη : ym.η = S.e.η)
    (hag : ∀ x : S.e.η, ∃ hx : (x : S.KY) ∈ ym.η, ∃ hy : ym.ρ ⟨x, hx⟩ ∈ xm.η, xm.ρ ⟨_, hy⟩ = XT.toLevelField c (S.e.ρ x))
    (hagT : ∀ i, ∃ h : ym.T i ∈ xm.η, xm.ρ ⟨_, h⟩ = XT.torusCoordinates c i) : ∀ z : H.K, z ∈ xm.η := by
  have hle : ym.η ≤ S.e.η := hη ▸ le_rfl
  have hρm : ∀ x : ym.η, ym.ρ x ∈ xm.η := by
    intro x
    obtain ⟨hx, hy, _⟩ := hag (Subalgebra.inclusion hle x)
    exact hy
  have hρv : ∀ x : ym.η, xm.ρ ⟨ym.ρ x, hρm x⟩ = XT.toLevelField c (S.e.ρ (Subalgebra.inclusion hle x)) := by
    intro x
    obtain ⟨hx, hy, h⟩ := hag (Subalgebra.inclusion hle x)
    exact h
  have hTm : ∀ i, ym.T i ∈ xm.η := fun i => (hagT i).1
  have hTv : ∀ i, xm.ρ ⟨ym.T i, hTm i⟩ = XT.torusCoordinates c i := fun i => (hagT i).2
  let ρ' : ym.η →+* xm.η := (ym.ρ.toRingHom).codRestrict xm.η hρm
  let Φ : MvPolynomial (Fin c) ym.η →+* xm.η := MvPolynomial.eval₂Hom ρ' (fun i => ⟨ym.T i, hTm i⟩)
  let κ : ym.η →+* XT.KT 0 :=
    XT.base.toRingEquiv.toRingHom.comp (S.e.ρ.toRingHom.comp (Subalgebra.inclusion hle).toRingHom)
  letI := algebraBaseLevel XT c
  have hχ : (xm.ρ.toRingHom).comp Φ = MvPolynomial.eval₂Hom ((algebraMap (XT.KT 0) (XT.KT c)).comp κ) (XT.torusCoordinates c) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, Φ]
      rw [algebraMap_algebraBaseLevel_apply]
      have h1 : ρ' a = ⟨ym.ρ a, hρm a⟩ := rfl
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, hρv, κ]
      simp
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Φ]
      exact hTv i
  have hinj : ∀ P, xm.ρ (Φ P) = 0 → Φ P = 0 := by
    intro P hP
    have h1 : MvPolynomial.aeval (XT.torusCoordinates c) (MvPolynomial.map κ P) = 0 := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← MvPolynomial.coe_eval₂Hom, ← hχ]
      exact hP
    have h2 : MvPolynomial.map κ P = 0 := algebraicIndependent_torusCoordinates XT c (by rw [h1, map_zero])
    have h3 : ∀ m, ym.ρ (P.coeff m) = 0 := by
      intro m
      have h4 : κ (P.coeff m) = 0 := by rw [← MvPolynomial.coeff_map, h2, MvPolynomial.coeff_zero_apply]
      have h5 : S.e.ρ (Subalgebra.inclusion hle (P.coeff m)) = 0 := by
        simpa [κ] using h4
      rw [S.e.ker] at h5
      rw [ym.ker]
      intro hu; apply h5
      show IsUnitIn S.e.η ((P.coeff m : ym.η) : S.KY)
      rw [← hη]; exact hu
    have h6 : Φ P = MvPolynomial.eval₂Hom ρ' (fun i => ⟨ym.T i, hTm i⟩) P := rfl
    rw [h6, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    refine Finset.sum_eq_zero fun m _ => ?_
    have : ρ' (P.coeff m) = 0 := Subtype.ext (h3 m)
    rw [this, zero_mul]
  have hB : ∀ b ∈ Algebra.adjoin Λ (Set.range ym.ρ ∪ Set.range ym.T), ∃ P, (Φ P : H.K) = b := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨y, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨MvPolynomial.C y, by simp [Φ, ρ']⟩
      · exact ⟨MvPolynomial.X i, by simp [Φ]⟩
    | algebraMap r =>
      refine ⟨MvPolynomial.C (algebraMap Λ ym.η r), ?_⟩
      simp [Φ, ρ']
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx; obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, by rw [map_add, Subalgebra.coe_add, hP, hQ]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx; obtain ⟨Q, hQ⟩ := hy
      exact ⟨P * Q, by rw [map_mul, Subalgebra.coe_mul, hP, hQ]⟩
  intro z
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := ym.gen z
  obtain ⟨P, hP⟩ := hB a ha
  obtain ⟨Q, hQ⟩ := hB b hb
  have hu : IsUnitIn xm.η b := by
    by_contra hn
    have h0 : xm.ρ (Φ Q) = 0 := by
      have : Φ Q = ⟨b, hQ ▸ (Φ Q).2⟩ := Subtype.ext hQ
      rw [this, xm.ker]; exact hn
    have := hinj Q h0
    apply hb0; rw [← hQ, this]; rfl
  rw [div_eq_mul_inv, ← hP]
  exact xm.η.mul_mem (Φ P).2 hu.2.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
