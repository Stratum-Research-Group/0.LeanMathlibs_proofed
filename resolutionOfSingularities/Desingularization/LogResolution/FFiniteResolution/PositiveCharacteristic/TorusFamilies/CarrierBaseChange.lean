import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalModuloRestriction
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace RescaledSeries
variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {σ : Type}

private lemma mvPowerSeriesMap_coe_mvPolynomial {R : Type*} [CommRing R] (ψ : R →+* K') (h : MvPolynomial σ R) :
    MvPowerSeries.map ψ (h : MvPowerSeries σ R) = ((h.map ψ : MvPolynomial σ K') : MvPowerSeries σ K') := by
  ext d
  rw [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

lemma isRationalModulo_map_of_isRationalMod {R : Type*} [CommRing R] (A' : Subalgebra k K') (ψ : R →+* K') (hψ : ∀ a, ψ a ∈ A') (t : R)
    (F : MvPowerSeries σ R) (hr : IsRationalMod t F) : IsRationalModulo (A' : Set K') (ψ t) (MvPowerSeries.map ψ F) := by
  obtain ⟨h, P, G, h0, e⟩ := hr
  refine ⟨h.map ψ, P.map ψ, MvPowerSeries.map ψ G,
    fun d => by rw [MvPolynomial.coeff_map]; exact hψ _,
    fun d => by rw [MvPolynomial.coeff_map]; exact hψ _, ?_, fun d => by rw [coeff_map]; exact hψ _, ?_⟩
  · rw [MvPolynomial.coeff_map, h0, map_one]
  · have := congrArg (MvPowerSeries.map ψ) e
    rw [map_sub, map_mul, map_mul, mvPowerSeriesMap_coe_mvPolynomial, mvPowerSeriesMap_coe_mvPolynomial, MvPowerSeries.map_C] at this
    exact this

end RescaledSeries

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem carrierBaseChange : CarrierBaseChange k := by
  intro K K' _ _ _ _ ι A A' φ p p' v hAlg hChart hφ hInd hv htop hKeep
  obtain ⟨N, τ, id0, T, ε, fixT⟩ := p
  obtain ⟨N', τ', id0', T', ε', fixT'⟩ := p'
  obtain ⟨hN, hε, ⟨hTA, hT'⟩, hcoef⟩ := hInd
  dsimp only at hN hε hT' hcoef hAlg hv hKeep ⊢
  subst hN
  obtain ⟨-, hkA, hrA, hktA⟩ := hAlg
  have hT'A : T' ∈ A' := by rw [hT']; exact hφ _
  have hφ' : ∀ a, φ.toRingHom a ∈ A' := hφ
  have hτφ : ∀ a : A, τ' (φ a) = MvPowerSeries.map φ.toRingHom (RescaledSeries.restrictCoeffs A (τ a) (hkA a a.2)) := by
    intro a
    ext d
    rw [coeff_map]
    obtain ⟨hf, e⟩ := hcoef a d
    rw [e]
    show φ _ = φ _
    congr 1
    apply Subtype.ext
    show coeff _ (τ a) = coeff d (τ a)
    simp
  refine ⟨hT'A, hKeep, ?_, ?_⟩
  · refine RescaledSeries.isRationalModulo_pow_of_adjoin_eq_top A' hChart τ' id0' T' hT'A hKeep (Set.range φ) ?_ ?_ ?_ v hv htop
    · rintro _ ⟨a, rfl⟩; exact hφ a
    · rintro _ ⟨a, rfl⟩ n
      have h1 := RescaledSeries.isRationalMod_restrictCoeffs_of_isRationalModulo A (⟨T, hTA⟩ ^ n) (τ a) (hkA a a.2) (by simpa using hrA a a.2 n)
      have h2 := RescaledSeries.isRationalModulo_map_of_isRationalMod A' φ.toRingHom hφ' _ _ h1
      rw [map_pow] at h2
      rw [hτφ a, hT']
      exact h2
    · intro c
      exact ⟨algebraMap k A c, φ.commutes c⟩
  · intro c
    obtain ⟨G, hG, e⟩ := hktA c
    refine ⟨MvPowerSeries.map φ.toRingHom (RescaledSeries.restrictCoeffs A G hG), fun d => by rw [coeff_map]; exact hφ _, ?_⟩
    have eA := congrArg (MvPowerSeries.map φ.toRingHom) (RescaledSeries.eq_of_map_val_eq A
      (F := RescaledSeries.restrictCoeffs A (τ (algebraMap k A c : A)) (hkA _ (algebraMap k A c).2) - C (algebraMap k A c))
      (G := C ⟨T, hTA⟩ * RescaledSeries.restrictCoeffs A G hG)
      (by rw [map_sub, map_mul, RescaledSeries.map_val_restrictCoeffs, RescaledSeries.map_val_restrictCoeffs, MvPowerSeries.map_C, MvPowerSeries.map_C]; exact e))
    rw [map_sub, map_mul, ← hτφ, MvPowerSeries.map_C, MvPowerSeries.map_C] at eA
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at eA
    rw [φ.commutes, ← hT'] at eA
    exact eA

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
