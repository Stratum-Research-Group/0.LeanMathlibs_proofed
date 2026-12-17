import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CohenFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBasePowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteNoetherNormalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.PolynomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete

theorem exists_injective_finite_comp_map_C_eq (R : Type u) [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hR : HasContentFactorization R) : ∀ (m : ℕ) (D : Type u) [CommRing D] [IsDomain D]
      (φ : MvPowerSeries (Fin m) R →+* D), Function.Surjective φ → Function.Injective (φ.comp C) →
      ∃ (n : ℕ) (ψ : MvPowerSeries (Fin n) R →+* MvPowerSeries (Fin m) R), (∀ r, ψ (C r) = C r) ∧
        Function.Injective (φ.comp ψ) ∧ (φ.comp ψ).Finite := by
  intro m
  induction m with
  | zero =>
    intro D _ _ φ hsurj hinj
    refine ⟨0, RingHom.id _, fun _ => rfl, ?_, RingHom.Finite.of_surjective φ hsurj⟩
    have hC : ∀ x : MvPowerSeries (Fin 0) R, x = C (constantCoeff x) := by
      intro x; ext d
      have : d = 0 := Subsingleton.elim _ _
      subst this; simp
    intro x y hxy
    change φ x = φ y at hxy
    rw [hC x, hC y] at hxy ⊢
    exact congrArg C (hinj hxy)
  | succ n ih =>
    intro D _ _ φ hsurj hinj
    by_cases hφ : Function.Injective φ
    · exact ⟨n + 1, RingHom.id _, fun _ => rfl, hφ, RingHom.Finite.of_surjective φ hsurj⟩
    obtain ⟨f, hf, hf0⟩ : ∃ f, φ f = 0 ∧ f ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ ((injective_iff_map_eq_zero φ).2 h)
    obtain ⟨c, hc, f', rfl, hf'⟩ := hR (n + 1) f hf0
    have hφf' : φ f' = 0 := by
      rw [map_mul] at hf
      have hc' : φ (C c) ≠ 0 := fun h0 =>
        hc ((injective_iff_map_eq_zero (φ.comp C)).1 hinj c h0)
      exact (mul_eq_zero.1 hf).resolve_left hc'
    obtain ⟨w, hw, k, hk⟩ := exists_shearSubst_residue_coeff_ne_zero f' hf'
    set A := MvPowerSeries (Fin n) R
    have hb := hasSubst_shearSubstInv (R := R) hw
    let σ : MvPowerSeries (Fin (n+1)) R →+* MvPowerSeries (Fin (n+1)) R := (substAlgHom hb).toRingHom
    have hσ : ∀ h, σ (subst (shearSubst (R := R) w) h) = h := by
      intro h
      change substAlgHom hb _ = h
      rw [coe_substAlgHom]; exact subst_shearSubstInv_subst_shearSubst hw h
    let e := MvPowerSeries.finSuccEquiv R n
    let ψ0 : PowerSeries A →+* D := (φ.comp σ).comp e.symm.toRingEquiv.toRingHom
    have hψs : Function.Surjective ψ0 := by
      intro d
      obtain ⟨x, rfl⟩ := hsurj d
      refine ⟨e (subst (shearSubst (R := R) w) x), ?_⟩
      simp [ψ0, hσ]
    set g := subst (shearSubst (R := R) w) f'
    have hψg : ψ0 (e g) = 0 := by simp [ψ0, g, hσ, hφf']
    have hgen : (e g).map (residue A) ≠ 0 := by
      intro h0
      have h1 := congrArg (PowerSeries.coeff k) h0
      rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, mvPowerSeries_mem_maximalIdeal_iff,
        ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv,
        show Finsupp.cons k (0 : Fin n →₀ ℕ) = Finsupp.single 0 k from
          Finsupp.cons_eq_single_zero_iff.2 ⟨rfl, rfl⟩] at h1
      exact hk ((residue_eq_zero_iff _).2 h1)
    have := CohenStructureAndGRings.NoetherNormalizationComplete.isAdicComplete_maximalIdeal_mvPowerSeries (R := R) n
    have hfin := finite_comp_C_of_map_residue_ne_zero ψ0 hψs (e g) hgen hψg
    let ι : A →+* MvPowerSeries (Fin (n+1)) R :=
      (σ.comp e.symm.toRingEquiv.toRingHom).comp (PowerSeries.C (R := A))
    let χ : A →+* D := φ.comp ι
    have hχ0 : χ = ψ0.comp (PowerSeries.C (R := A)) := RingHom.ext fun _ => rfl
    have hι : ∀ r, ι (C r) = C r := by
      intro r
      have h1 : e.symm (PowerSeries.C (C r)) = C r := by
        rw [AlgEquiv.symm_apply_eq]; exact (MvPowerSeries.finSuccEquiv_C r).symm
      have h2 : σ (C r) = C r := by
        change substAlgHom hb _ = _
        rw [coe_substAlgHom, subst_C]
      simp only [ι, RingHom.comp_apply]
      erw [h1]
      rw [h2]
    have hχ : ∀ r, χ (C r) = φ (C r) := fun r => by
      simp only [χ, RingHom.comp_apply, hι]
    let D' := χ.range
    obtain ⟨n', ψ', hψ'C, hψ'i, hψ'f⟩ := ih D' χ.rangeRestrict χ.rangeRestrict_surjective (by
      intro r s hrs
      have : χ (C r) = χ (C s) := congrArg Subtype.val hrs
      rw [hχ, hχ] at this
      exact hinj this)
    have hcomp : φ.comp (ι.comp ψ') = D'.subtype.comp (χ.rangeRestrict.comp ψ') :=
      RingHom.ext fun _ => rfl
    refine ⟨n', ι.comp ψ', fun r => by simp [hψ'C, hι], ?_, ?_⟩
    · rw [hcomp]; exact Subtype.val_injective.comp hψ'i
    · have hsub : D'.subtype.Finite := by
        refine RingHom.Finite.of_comp_finite (f := χ.rangeRestrict) ?_
        rw [show D'.subtype.comp χ.rangeRestrict = χ from RingHom.ext fun _ => rfl, hχ0]
        exact hfin
      rw [hcomp]
      exact hsub.comp hψ'f

theorem ringKrullDim_le_of_faithfulSMul_of_isIntegral (B A : Type*) [CommRing B] [CommRing A] [Algebra B A]
    [FaithfulSMul B A] [Algebra.IsIntegral B A] : ringKrullDim B ≤ ringKrullDim A := by
  refine iSup_le fun l => ?_
  obtain ⟨⟨P, hP, hPl⟩⟩ := (inferInstance : Nonempty (l.head.asIdeal.primesOver A))
  obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

theorem finite_comp_C_of_ringKrullDim_le_one (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hR : HasContentFactorization O) (m : ℕ) (D : Type u) [CommRing D] [IsDomain D]
    (φ : MvPowerSeries (Fin m) O →+* D) (hs : Function.Surjective φ) (hi : Function.Injective (φ.comp C))
    (hd : ringKrullDim D ≤ 1) : (φ.comp C).Finite := by
  obtain ⟨n, ψ, hψC, hinj, hfin⟩ := exists_injective_finite_comp_map_C_eq O hR m D φ hs hi
  have hn : n = 0 := by
    let _ := (φ.comp ψ).toAlgebra
    have : Algebra.IsIntegral (MvPowerSeries (Fin n) O) D :=
      ⟨fun x => (RingHom.IsIntegral.of_finite hfin) x⟩
    have : FaithfulSMul (MvPowerSeries (Fin n) O) D :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    have h1 := ringKrullDim_le_of_faithfulSMul_of_isIntegral (MvPowerSeries (Fin n) O) D
    have h2 := WeightedFiltrationFrobeniusLift.succ_le_ringKrullDim_mvPowerSeries O n
    have h3 := (h2.trans h1).trans hd
    have h4 : n + 1 ≤ 1 := by exact_mod_cast h3
    omega
  subst hn
  have hCs : Function.Surjective (C : O →+* MvPowerSeries (Fin 0) O) := fun x =>
    ⟨constantCoeff x, by ext d; have : d = 0 := Subsingleton.elim _ _; subst this; simp⟩
  have : φ.comp C = (φ.comp ψ).comp C := RingHom.ext fun r => by simp [hψC]
  rw [this]
  exact hfin.comp (RingHom.Finite.of_surjective _ hCs)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.PolynomialCoordinates
