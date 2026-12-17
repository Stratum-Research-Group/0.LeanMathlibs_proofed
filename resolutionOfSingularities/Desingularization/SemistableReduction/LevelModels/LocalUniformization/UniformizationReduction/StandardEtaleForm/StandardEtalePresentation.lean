import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.StandardEtaleForm.LocalizationAtCenter
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter

variable {O : Type*} [CommRing O] {Ω : Type u} [Field Ω] [Algebra O Ω] {w : Valuation Ω ℝ≥0}

theorem isLocalization_lift_mem_localizationAtCenter (A : Subalgebra O Ω) {M : Submonoid A} (hM : ∀ m ∈ M, w ((m : A) : Ω) = 1)
    {S : Type*} [CommRing S] [Algebra A S] [IsLocalization M S]
    (hu : ∀ m : M, IsUnit (A.val.toRingHom (m : A))) (y : S) :
    IsLocalization.lift hu y ∈ localizationAtCenter w A := by
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M y
  refine ⟨a, a.2, m, (m : A).2, hM _ m.2, ?_⟩
  rw [IsLocalization.lift_mk'_spec]
  simp [mul_div_cancel₀ _ (ne_zero_of_valuation_eq_one (hM _ m.2))]

theorem eval₂_mem_of_coeff_mem {R : Type*} [CommRing R] {S : Subalgebra O Ω} (f : R →+* Ω) (x : Ω) (p : R[X])
    (hf : ∀ i, f (p.coeff i) ∈ S) (hx : x ∈ S) : p.eval₂ f x ∈ S := by
  rw [eval₂_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hf i) (Subalgebra.pow_mem _ hx _)

set_option maxHeartbeats 1600000 in
theorem exists_standardEtale_presentation_of_isUnramifiedAt {R : Type*} [CommRing R] (A : Subalgebra O Ω) (hA : ∀ f ∈ A, w f ≤ 1)
    [Algebra R A] [Algebra.FiniteType R A] (ρ : R →+* Ω)
    (hρ : ∀ a, ((algebraMap R A a : A) : Ω) = ρ a) (D0 : Subalgebra O Ω)
    (hT : ∀ a, ρ a ∈ D0) [Algebra.IsUnramifiedAt R (centerIdeal A hA)] :
    ∃ (θ : Ω) (G : R[X]), G.Monic ∧ (G.map ρ).eval θ = 0 ∧
      w ((derivative (G.map ρ)).eval θ) = 1 ∧ θ ∈ localizationAtCenter w A ∧
      ∀ a ∈ A, a ∈ localizationAtCenter w (D0 ⊔ Algebra.adjoin O {θ}) := by
  obtain ⟨f, hfq, P, ψ, hψ⟩ :=
    Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := R) (centerIdeal A hA)
  have hf1 : w ((f : A) : Ω) = 1 := le_antisymm (hA _ f.2) (not_lt.1 hfq)
  have hM : ∀ m ∈ Submonoid.powers f, w ((m : A) : Ω) = 1 := by
    rintro _ ⟨n, rfl⟩; simp [hf1]
  have hu : ∀ m : Submonoid.powers f, IsUnit (A.val.toRingHom (m : A)) := fun m =>
    isUnit_iff_ne_zero.2 (ne_zero_of_valuation_eq_one (hM _ m.2))
  let χ : Localization.Away f →+* Ω := IsLocalization.lift (M := Submonoid.powers f) hu
  have hχA : ∀ a : A, χ (algebraMap A _ a) = a := fun a => IsLocalization.lift_eq hu a
  have hχR : χ.comp (algebraMap R (Localization.Away f)) = ρ := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R A (Localization.Away f), hχA, hρ]
  have hχc : ∀ y, χ y ∈ localizationAtCenter w A := isLocalization_lift_mem_localizationAtCenter A hM hu
  have hle : ∀ y, w (χ y) ≤ 1 := fun y => valuation_le_one_of_mem_localizationAtCenter hA _ (hχc y)
  set θ := χ (ψ P.X) with hθ
  have hev : ∀ Q : R[X], χ (ψ (aeval P.X Q)) = (Q.map ρ).eval θ := by
    intro Q
    rw [← Polynomial.aeval_algHom_apply, aeval_def, hom_eval₂, hχR, eval_map]
  have hX := P.hasMap_X
  obtain ⟨p1, p2, n, hc⟩ := P.cond
  have hu' : IsUnit (aeval P.X (derivative P.f)) := by
    have := congrArg (aeval P.X) hc
    simp only [map_add, map_mul, map_pow, hX.1, zero_mul, add_zero] at this
    exact isUnit_of_mul_isUnit_left (this ▸ hX.2.pow n)
  refine ⟨θ, P.f, P.monic_f, ?_, ?_, hχc _, ?_⟩
  · rw [← hev, hX.1, map_zero, map_zero]
  · rw [derivative_map, ← hev]
    obtain ⟨u, hu1⟩ := hu'
    have h1 := congrArg (fun t => χ (ψ t)) u.mul_inv
    simp only [map_mul, map_one] at h1
    rw [← hu1]
    exact left_eq_one_of_mul_eq_one_of_le_one (hle _) (hle (ψ (↑u⁻¹ : P.Ring))) (by rw [← map_mul, h1, map_one])
  set D := D0 ⊔ Algebra.adjoin O {θ}
  have hθD : θ ∈ D := (le_sup_right : Algebra.adjoin O {θ} ≤ D) (Algebra.subset_adjoin rfl)
  have hρD : ∀ r, ρ r ∈ D := fun r => (le_sup_left : D0 ≤ D) (hT r)
  let I : Ideal R[X][X] := Ideal.span {C P.f, X * C P.g - 1}
  let mk : R[X][X] →+* P.Ring := Ideal.Quotient.mk I
  let Φ : R[X][X] →+* Ω := (χ.comp ψ.toRingHom).comp mk
  have hmkC : ∀ r : R, mk (C (C r)) = algebraMap R P.Ring r := fun r => rfl
  have hmkX : mk (C X) = P.X := rfl
  have hΦC' : Φ.comp C = eval₂RingHom ρ θ := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [Φ, RingHom.comp_apply, hmkC, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.commutes, coe_eval₂RingHom, eval₂_C]
      rw [← RingHom.comp_apply, hχR]
    · simp only [Φ, RingHom.comp_apply, hmkX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coe_eval₂RingHom, eval₂_X, hθ]
  have hΦC : ∀ c : R[X], Φ (C c) = c.eval₂ ρ θ := fun c => DFunLike.congr_fun hΦC' c
  have hΦD : ∀ c : R[X], Φ (C c) ∈ D := fun c => by
    rw [hΦC]; exact eval₂_mem_of_coeff_mem _ _ _ (fun i => hρD _) hθD
  have hY : Φ X * Φ (C P.g) = 1 := by
    have : mk (X * C P.g - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    rw [map_sub, map_one, sub_eq_zero] at this
    rw [← map_mul, show Φ (X * C P.g) = χ (ψ (mk (X * C P.g))) from rfl, this, map_one, map_one]
  have hleΦ : ∀ c, w (Φ c) ≤ 1 := fun c => hle _
  have hg1 : w (Φ (C P.g)) = 1 :=
    left_eq_one_of_mul_eq_one_of_le_one (hleΦ _) (hleΦ X) (by rw [← map_mul, mul_comm, hY, map_one])
  have hYD : Φ X ∈ localizationAtCenter w D := by
    rw [eq_inv_of_mul_eq_one_left hY]
    exact inv_mem_localizationAtCenter (le_localizationAtCenter D (hΦD _)) hg1
  have hΦ : Φ = eval₂RingHom (Φ.comp C) (Φ X) := by
    apply Polynomial.ringHom_ext
    · intro c; simp
    · simp
  intro a ha
  obtain ⟨t, ht⟩ := hψ (algebraMap A (Localization.Away f) ⟨a, ha⟩)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) t
  have h2 : Φ p ∈ localizationAtCenter w D := by
    rw [hΦ]
    exact eval₂_mem_of_coeff_mem _ _ _ (fun i => le_localizationAtCenter D (hΦD _)) hYD
  have h3 : Φ p = a := by
    show χ (ψ (mk p)) = a
    rw [show mk p = Ideal.Quotient.mk I p from rfl, ht, hχA]
  rwa [h3] at h2

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter
