import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CohenFiniteForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteNoetherNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.PowerSeriesEmbeddedResolution
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete

namespace FiniteOverPowerSeries

theorem isLocalHom_powerSeries_C {A : Type*} [CommRing A] : IsLocalHom (PowerSeries.C (R := A)) :=
  ⟨fun a ha => by simpa using ha.map (PowerSeries.constantCoeff (R := A))⟩

theorem isLocalHom_ringHom_comp {A B E : Type*} [Semiring A] [Semiring B] [Semiring E] (f : A →+* B) (g : B →+* E)
    (hf : IsLocalHom f) (hg : IsLocalHom g) : IsLocalHom (g.comp f) := by
  have := hf
  have := hg
  infer_instance

theorem exists_isLocalHom_finite_of_surjective_mvPowerSeries (R : Type u) [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hR : HasContentFactorization R) : ∀ (m : ℕ) (D : Type u) [CommRing D] [IsDomain D]
      (φ : MvPowerSeries (Fin m) R →+* D), Function.Surjective φ → Function.Injective (φ.comp C) →
      ∃ (n : ℕ) (ψ : MvPowerSeries (Fin n) R →+* MvPowerSeries (Fin m) R), IsLocalHom ψ ∧
        Function.Injective (φ.comp ψ) ∧ (φ.comp ψ).Finite := by
  intro m
  induction m with
  | zero =>
    intro D _ _ φ hsurj hinj
    refine ⟨0, RingHom.id _, isLocalHom_id _, ?_, RingHom.Finite.of_surjective φ hsurj⟩
    have hC : ∀ x : MvPowerSeries (Fin 0) R, x = C (constantCoeff x) := by
      intro x
      ext d
      have : d = 0 := Subsingleton.elim _ _
      subst this
      simp
    intro x y hxy
    change φ x = φ y at hxy
    rw [hC x, hC y] at hxy ⊢
    exact congrArg C (hinj hxy)
  | succ n ih =>
    intro D _ _ φ hsurj hinj
    by_cases hφ : Function.Injective φ
    · exact ⟨n + 1, RingHom.id _, isLocalHom_id _, hφ, RingHom.Finite.of_surjective φ hsurj⟩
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
      rw [coe_substAlgHom]
      exact subst_shearSubstInv_subst_shearSubst hw h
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
    have := isAdicComplete_maximalIdeal_mvPowerSeries (R := R) n
    have hfin := finite_comp_C_of_map_residue_ne_zero ψ0 hψs (e g) hgen hψg
    let ι : A →+* MvPowerSeries (Fin (n+1)) R :=
      (σ.comp e.symm.toRingEquiv.toRingHom).comp (PowerSeries.C (R := A))
    let χ : A →+* D := φ.comp ι
    have hχ0 : χ = ψ0.comp (PowerSeries.C (R := A)) := RingHom.ext fun _ => rfl
    have hχ : ∀ r, χ (C r) = φ (C r) := by
      intro r
      have h1 : e.symm (PowerSeries.C (C r)) = C r := by
        rw [AlgEquiv.symm_apply_eq]
        exact (MvPowerSeries.finSuccEquiv_C r).symm
      have h2 : σ (C r) = C r := by
        change substAlgHom hb _ = _
        rw [coe_substAlgHom, subst_C]
      simp only [χ, ι, RingHom.comp_apply]
      erw [h1]
      rw [h2]
    have hσs : Function.Surjective σ := fun h => ⟨_, hσ h⟩
    have hιl : IsLocalHom ι := by
      refine isLocalHom_ringHom_comp _ _ isLocalHom_powerSeries_C (isLocalHom_ringHom_comp _ _ ?_ (IsLocalHom.of_surjective σ hσs))
      exact ⟨fun a ha => by
        have h := ha.map e.toRingEquiv.toRingHom
        simpa using h⟩
    let D' := χ.range
    obtain ⟨n', ψ', hψ'l, hψ'i, hψ'f⟩ := ih D' χ.rangeRestrict χ.rangeRestrict_surjective (by
      intro r s hrs
      have : χ (C r) = χ (C s) := congrArg Subtype.val hrs
      rw [hχ, hχ] at this
      exact hinj this)
    have hcomp : φ.comp (ι.comp ψ') = D'.subtype.comp (χ.rangeRestrict.comp ψ') :=
      RingHom.ext fun _ => rfl
    refine ⟨n', ι.comp ψ', isLocalHom_ringHom_comp _ _ hψ'l hιl, ?_, ?_⟩
    · rw [hcomp]
      exact Subtype.val_injective.comp hψ'i
    · have hsub : D'.subtype.Finite := by
        refine RingHom.Finite.of_comp_finite (f := χ.rangeRestrict) ?_
        rw [show D'.subtype.comp χ.rangeRestrict = χ from RingHom.ext fun _ => rfl, hχ0]
        exact hfin
      rw [hcomp]
      exact hsub.comp hψ'f

end FiniteOverPowerSeries

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.FiniteOverPowerSeries in
theorem cohenFinite_mixedCharacteristic (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] : CohenFiniteFormMixedChar p κ := by
  intro O _ _ _ hO m q hq hpq
  have := hq
  have := hO.complete
  have hirr : Irreducible (p : O) := IsDiscreteValuationRing.irreducible_iff_uniformizer _ |>.2 hO.maxl
  have hp0 : (p : O) ≠ 0 := hirr.ne_zero
  set φ : MvPowerSeries (Fin m) O →+* MvPowerSeries (Fin m) O ⧸ q := Ideal.Quotient.mk q
  have hCp : φ (C (p : O)) = (p : MvPowerSeries (Fin m) O ⧸ q) := by
    rw [show (C (p : O) : MvPowerSeries (Fin m) O) = (p : MvPowerSeries (Fin m) O) from map_natCast C p,
      map_natCast]
  have hpD : (p : MvPowerSeries (Fin m) O ⧸ q) ≠ 0 := by
    intro h
    apply hpq
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact h
  have hinj : Function.Injective (φ.comp C) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hr0
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hirr
    rw [RingHom.comp_apply, map_mul, map_mul, map_pow, map_pow, hCp] at hr
    rcases mul_eq_zero.1 hr with h | h
    · exact ((u.isUnit.map C).map φ).ne_zero h
    · exact hpD (pow_eq_zero_iff'.1 h).1
  exact exists_isLocalHom_finite_of_surjective_mvPowerSeries O (hasContentFactorization_of_maximalIdeal_eq_span p hO.maxl hp0) m _ φ Ideal.Quotient.mk_surjective hinj

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
