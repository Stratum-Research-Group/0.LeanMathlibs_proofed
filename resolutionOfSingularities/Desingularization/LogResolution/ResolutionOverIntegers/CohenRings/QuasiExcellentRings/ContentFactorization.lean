import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.AdicCompletePowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ShearSubstitution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete

open MvPowerSeries IsLocalRing

theorem finite_quotient_span_of_map_residue_ne_zero {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (g : PowerSeries A) (hg : g.map (residue A) ≠ 0) :
    Module.Finite A (PowerSeries A ⧸ Ideal.span {g}) := by
  obtain ⟨f, h, H⟩ := g.exists_isWeierstrassFactorization hg
  have : Module.Finite A (Polynomial A ⧸ Ideal.span {f}) := H.isDistinguishedAt.monic.finite_quotient
  exact Module.Finite.equiv H.algEquivQuotient.toLinearEquiv

theorem finite_comp_C_of_map_residue_ne_zero {A D : Type*} [CommRing A] [IsLocalRing A] [CommRing D]
    [IsAdicComplete (maximalIdeal A) A] (ψ : PowerSeries A →+* D) (hψ : Function.Surjective ψ)
    (g : PowerSeries A) (hg : g.map (residue A) ≠ 0) (hψg : ψ g = 0) :
    (ψ.comp (PowerSeries.C (R := A))).Finite := by
  have hfin := finite_quotient_span_of_map_residue_ne_zero g hg
  have hker : ∀ a ∈ Ideal.span {g}, ψ a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hψg, mul_zero]
  let ψ' := Ideal.Quotient.lift (Ideal.span {g}) ψ hker
  have hψ' : Function.Surjective ψ' := Ideal.Quotient.lift_surjective_of_surjective _ _ hψ
  have h1 : (algebraMap A (PowerSeries A ⧸ Ideal.span {g})).Finite := RingHom.finite_algebraMap.2 hfin
  have : ψ.comp (PowerSeries.C (R := A)) = ψ'.comp (algebraMap A (PowerSeries A ⧸ Ideal.span {g})) := by
    ext a
    change _ = ψ' (Ideal.Quotient.mk _ (PowerSeries.C a))
    rw [Ideal.Quotient.lift_mk]; rfl
  rw [this]
  exact (RingHom.Finite.of_surjective ψ' hψ').comp h1

theorem mvPowerSeries_mem_maximalIdeal_iff {R : Type*} [CommRing R] [IsLocalRing R] {σ : Type*}
    (f : MvPowerSeries σ R) : f ∈ maximalIdeal (MvPowerSeries σ R) ↔ constantCoeff f ∈ maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff]

def HasContentFactorization (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ (m : ℕ) (f : MvPowerSeries (Fin m) R), f ≠ 0 →
    ∃ c : R, c ≠ 0 ∧ ∃ f' : MvPowerSeries (Fin m) R, f = C c * f' ∧ f'.map (residue R) ≠ 0

theorem exists_injective_finite_of_hasContentFactorization (R : Type u) [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hR : HasContentFactorization R) : ∀ (m : ℕ) (D : Type u) [CommRing D] [IsDomain D]
      (φ : MvPowerSeries (Fin m) R →+* D), Function.Surjective φ → Function.Injective (φ.comp C) →
      ∃ (n : ℕ) (g : MvPowerSeries (Fin n) R →+* D), Function.Injective g ∧ g.Finite := by
  intro m
  induction m with
  | zero =>
    intro D _ _ φ hsurj hinj
    refine ⟨0, φ, ?_, RingHom.Finite.of_surjective φ hsurj⟩
    have hC : ∀ x : MvPowerSeries (Fin 0) R, x = C (constantCoeff x) := by
      intro x; ext d
      have : d = 0 := Subsingleton.elim _ _
      subst this; simp
    intro x y hxy
    rw [hC x, hC y] at hxy ⊢
    exact congrArg C (hinj hxy)
  | succ n ih =>
    intro D _ _ φ hsurj hinj
    by_cases hφ : Function.Injective φ
    · exact ⟨n + 1, φ, hφ, RingHom.Finite.of_surjective φ hsurj⟩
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
    let ψ : PowerSeries A →+* D := (φ.comp σ).comp e.symm.toRingEquiv.toRingHom
    have hψs : Function.Surjective ψ := by
      intro d
      obtain ⟨x, rfl⟩ := hsurj d
      refine ⟨e (subst (shearSubst (R := R) w) x), ?_⟩
      simp [ψ, hσ]
    set g := subst (shearSubst (R := R) w) f'
    have hψg : ψ (e g) = 0 := by simp [ψ, g, hσ, hφf']
    have hgen : (e g).map (residue A) ≠ 0 := by
      intro h0
      have h1 := congrArg (PowerSeries.coeff k) h0
      rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, mvPowerSeries_mem_maximalIdeal_iff,
        ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv,
        show Finsupp.cons k (0 : Fin n →₀ ℕ) = Finsupp.single 0 k from
          Finsupp.cons_eq_single_zero_iff.2 ⟨rfl, rfl⟩] at h1
      exact hk ((residue_eq_zero_iff _).2 h1)
    have := isAdicComplete_maximalIdeal_mvPowerSeries (R := R) n
    have hfin := finite_comp_C_of_map_residue_ne_zero ψ hψs (e g) hgen hψg
    let χ : A →+* D := ψ.comp (PowerSeries.C (R := A))
    have hχ : ∀ r, χ (C r) = φ (C r) := by
      intro r
      have h1 : e.symm (PowerSeries.C (C r)) = C r := by
        rw [AlgEquiv.symm_apply_eq]; exact (MvPowerSeries.finSuccEquiv_C r).symm
      have h2 : σ (C r) = C r := by
        change substAlgHom hb _ = _
        rw [coe_substAlgHom, subst_C]
      simp only [χ, ψ, RingHom.comp_apply]
      erw [h1]
      rw [h2]
    let D' := χ.range
    obtain ⟨n', g', hg'i, hg'f⟩ := ih D' χ.rangeRestrict χ.rangeRestrict_surjective (by
      intro r s hrs
      have : χ (C r) = χ (C s) := congrArg Subtype.val hrs
      rw [hχ, hχ] at this
      exact hinj this)
    refine ⟨n', D'.subtype.comp g', Subtype.val_injective.comp hg'i, ?_⟩
    have hsub : D'.subtype.Finite := by
      refine RingHom.Finite.of_comp_finite (f := χ.rangeRestrict) ?_
      exact hfin
    exact hsub.comp hg'f

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete
