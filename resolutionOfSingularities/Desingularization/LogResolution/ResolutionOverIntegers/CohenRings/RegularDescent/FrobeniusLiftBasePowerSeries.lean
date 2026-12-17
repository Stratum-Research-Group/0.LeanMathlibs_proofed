import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBaseCohenRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WeightedFiltration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.PowerSeriesResolutionComparison
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace WeightedFiltrationFrobeniusLift

open MvPowerSeries IsLocalRing

theorem succ_le_ringKrullDim_mvPowerSeries (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    ∀ k : ℕ, ((k + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin k) O)
  | 0 => by
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) O).toRingEquiv,
      IsDiscreteValuationRing.ringKrullDim_eq_one O]
    simp
  | k + 1 => by
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv O k).toRingEquiv]
    refine le_trans ?_ (ringKrullDim_succ_le_ringKrullDim_powerseries (R := MvPowerSeries (Fin k) O))
    have := succ_le_ringKrullDim_mvPowerSeries O k
    push_cast at this ⊢
    gcongr

theorem ringKrullDim_le_succ_of_maximalIdeal_eq_span (p : ℕ) {Λ : Type*} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] {m : ℕ} (t : Fin m → Λ)
    (hmax : maximalIdeal Λ = Ideal.span (insert (p : Λ) (Set.range t))) :
    ringKrullDim Λ ≤ ((m + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  let s : Finset Λ := insert (p : Λ) (Finset.univ.image t)
  have hs : (s : Set Λ) = insert (p : Λ) (Set.range t) := by simp [s]
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card s
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hmax, hs]; exact Ideal.subset_span)
  rw [hs, ← hmax, ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 inferInstance), zero_add] at h1
  have hc : s.card ≤ m + 1 := (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))
  exact h1.trans (by exact_mod_cast hc)

end WeightedFiltrationFrobeniusLift

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WeightedFiltrationFrobeniusLift in
theorem existsFrobeniusLiftBasePowerSeries : ExistsFrobeniusLiftBasePowerSeries.{u} := by
  intro p hp κ _ _ e sb hsb O _ _ _ hO m
  obtain ⟨red0, s0, φ0, hs0, hB0⟩ := existsFrobeniusLiftBaseCohenRing p κ e sb hsb O hO
  have hO2 : IsPBasisPair p s0 := isPBasisPair_of_isCohenRing p hO red0 hB0.red_surj hB0.red_ker s0 hB0.pbasis
  have hFP := PBasisPair.isPAdicPBasisPair_mvPowerSeries_C_append_X (N := m) hO2
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := existsUnique_frobeniusLift_of_isPBasisPair p hFP
  have hmax : IsLocalRing.maximalIdeal (MvPowerSeries (Fin m) O) =
      Ideal.span (insert (p : MvPowerSeries (Fin m) O) (Set.range fun i => MvPowerSeries.X i)) := by
    rw [QuasiExcellentResolution.EmbeddedResolutionComparison.maximalIdeal_mvPowerSeries_eq_primeAndVariablesIdeal p O m hO.maxl]; rfl
  have hpc : IsAdicComplete (Ideal.span {(p : O)}) O := by rw [← hO.maxl]; exact hO.complete
  have hMI : idealOfConstAndVars m (p : O) = IsLocalRing.maximalIdeal (MvPowerSeries (Fin m) O) := by
    rw [hmax, idealOfConstAndVars, map_natCast]
  refine ⟨inferInstance, red0.comp MvPowerSeries.constantCoeff, fun i => MvPowerSeries.C (s0 i), φ,
    fun i => by simp [hs0], ?_⟩
  exact {
    noeth := inferInstance
    maxl := hmax
    dim := le_antisymm (ringKrullDim_le_succ_of_maximalIdeal_eq_span p _ hmax) (succ_le_ringKrullDim_mvPowerSeries O m)
    complete := by rw [← hMI]; exact isAdicComplete_idealOfConstAndVars _ hpc
    red_surj := fun k => by
      obtain ⟨a, ha⟩ := hB0.red_surj k
      exact ⟨MvPowerSeries.C a, by simp [ha]⟩
    red_ker := by
      ext f
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hB0.red_ker,
        QuasiExcellentResolution.EmbeddedResolutionComparison.mem_maximalIdeal_iff_constantCoeff_mem]
    pbasis := by simpa using hB0.pbasis
    frob_s := fun i => by simpa using hφ1 (Fin.castAdd m i)
    frob_t := fun j => by simpa using hφ1 (Fin.natAdd e j)
    frob_lift := hφ2 }

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
