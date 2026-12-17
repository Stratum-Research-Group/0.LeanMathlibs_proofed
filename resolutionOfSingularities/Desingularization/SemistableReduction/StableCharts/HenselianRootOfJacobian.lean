import Desingularization.SemistableReduction.StableCharts.AwayJacobian
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
namespace LocalHenselianPoint
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_isHenselianRoot_of_norm_jacobianDet_eq_one {R : Subalgebra k Ω} (hR : ∀ f ∈ R, ‖f‖ ≤ 1) (hloc : ∀ f ∈ R, ‖f‖ = 1 → f⁻¹ ∈ R) {m : ℕ}
    (H : Fin m → MvPolynomial (Fin m) R) (δ₀ : Fin m → R) (δ : Fin m → Ω)
    (hsol : ∀ i, MvPolynomial.eval₂ (algebraMap R Ω) δ (H i) = 0) (hnear : ∀ i, ‖δ i - δ₀ i‖ < 1)
    (hdet : ‖MvPolynomial.eval₂ (algebraMap R Ω) δ (HenselEtaleLift.jacobianDet H)‖ = 1) :
    ∃ (G : Polynomial Ω) (θ₀ θ : Ω), IsHenselianRoot (normValuation Ω) R G θ₀ θ ∧
      ∀ i, δ i ∈ localizationAtCenterSubalgebra (normValuation Ω) (R ⊔ Algebra.adjoin k {θ}) := by
  classical
  set ι : R →+* Ω := algebraMap R Ω with hι
  let χB : quotientRing H →+* Ω := Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom ι δ) (fun a ha => by
    have : Ideal.span (Set.range H) ≤ RingHom.ker (MvPolynomial.eval₂Hom ι δ) :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hsol i)
    exact this ha)
  have hχB : ∀ p, χB (Ideal.Quotient.mk _ p) = MvPolynomial.eval₂ ι δ p := fun p => rfl
  have hu : IsUnit (χB (jacobianDetMk H)) := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have e0 : χB (jacobianDetMk H) = MvPolynomial.eval₂ ι δ (HenselEtaleLift.jacobianDet H) := hχB _
    rw [e0] at h0
    rw [h0, norm_zero] at hdet
    exact zero_ne_one hdet
  let χ : awayJacobian H →+* Ω := IsLocalization.Away.lift (jacobianDetMk H) hu
  have hχ : ∀ b, χ (algebraMap (quotientRing H) (awayJacobian H) b) = χB b := fun b => IsLocalization.Away.lift_eq (jacobianDetMk H) hu b
  have hδn : ∀ i, ‖δ i‖ ≤ 1 := fun i => norm_le_one_of_norm_sub_lt_one (hR _ (δ₀ i).2) (hnear i)
  have goodB : ∀ b, IsNearSubalgebra R (χB b) := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hχB]
    obtain ⟨h1, h2⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.norm_eval₂_le_one_and_sub_lt_one ι (fun f => hR _ f.2) δ (fun i => ι (δ₀ i)) hδn (fun i => hR _ (δ₀ i).2)
      hnear p
    rw [Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval] at h2
    exact ⟨h1, _, (MvPolynomial.aeval δ₀ p).2, h2⟩
  have hdn : ∀ n : ℕ, ‖χB (jacobianDetMk H ^ n)‖ = 1 := fun n => by
    rw [map_pow, norm_pow, show χB (jacobianDetMk H) = MvPolynomial.eval₂ ι δ (HenselEtaleLift.jacobianDet H) from hχB _, hdet, one_pow]
  have goodE : ∀ e, IsNearSubalgebra R (χ e) := by
    intro e
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (jacobianDetMk H)) e
    obtain ⟨n, hn⟩ := s.2
    change jacobianDetMk H ^ n = s at hn
    have hs : χB (s : quotientRing H) ≠ 0 := by
      intro h0; have := hdn n; rw [hn, h0, norm_zero] at this; exact zero_ne_one this
    have e1 : χ (IsLocalization.mk' (awayJacobian H) b s) = χB b / χB s := by
      rw [eq_div_iff hs, ← hχ, ← map_mul, IsLocalization.mk'_spec, hχ]
    rw [e1]
    refine isNearSubalgebra_div hloc (goodB b) (goodB _) ?_
    rw [← hn]; exact hdn n
  let Q : Ideal (awayJacobian H) :=
    { carrier := {e | ‖χ e‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, RingHom.map_add] at *
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (goodE c).1) hx }
  have hQ : ∀ e, e ∈ Q ↔ ‖χ e‖ < 1 := fun e => Iff.rfl
  have hQp : Q.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} hab => ?_⟩
    · rw [hQ, map_one, norm_one] at h; exact lt_irrefl _ h
    · rw [hQ] at hab
      rw [hQ, hQ]
      by_contra hc
      push Not at hc
      have h1 : ‖χ a‖ = 1 := le_antisymm (goodE a).1 hc.1
      have h2 : ‖χ b‖ = 1 := le_antisymm (goodE b).1 hc.2
      rw [map_mul, norm_mul, h1, h2, one_mul] at hab
      exact lt_irrefl _ hab
  have := etale_awayJacobian H
  obtain ⟨f, hfQ, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  have hf1 : ‖χ f‖ = 1 := le_antisymm (goodE f).1 (not_lt.1 fun h => hfQ ((hQ f).2 h))
  have hfu : IsUnit (χ f) := isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0, norm_zero] at hf1; exact zero_ne_one hf1
  let χf : Localization.Away f →+* Ω := IsLocalization.Away.lift f hfu
  have hχf : ∀ e, χf (algebraMap (awayJacobian H) (Localization.Away f) e) = χ e := fun e =>
    IsLocalization.Away.lift_eq f hfu e
  have goodF : ∀ e, IsNearSubalgebra R (χf e) := by
    intro e
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) e
    obtain ⟨n, hn⟩ := s.2
    change f ^ n = s at hn
    have hs1 : ‖χ (s : awayJacobian H)‖ = 1 := by rw [← hn, map_pow, norm_pow, hf1, one_pow]
    have hs : χ (s : awayJacobian H) ≠ 0 := by intro h0; rw [h0, norm_zero] at hs1; exact zero_ne_one hs1
    have e1 : χf (IsLocalization.mk' (Localization.Away f) b s) = χ b / χ s := by
      rw [eq_div_iff hs, ← hχf, ← map_mul, IsLocalization.mk'_spec, hχf]
    rw [e1]
    exact isNearSubalgebra_div hloc (goodE b) (goodE _) hs1
  have hχR : ∀ r : R, χf (algebraMap R (Localization.Away f) r) = algebraMap R Ω r := by
    intro r
    have e1 : algebraMap R (awayJacobian H) r = algebraMap (quotientRing H) (awayJacobian H) (Ideal.Quotient.mk _ (MvPolynomial.C r)) :=
      rfl
    have e2 : algebraMap R (Localization.Away f) r = algebraMap (awayJacobian H) (Localization.Away f) (algebraMap R (awayJacobian H) r) :=
      rfl
    rw [e2, hχf, e1, hχ, hχB,
      MvPolynomial.eval₂_C]
  let φ : Localization.Away f →ₐ[R] Ω := { χf with commutes' := hχR }
  have hφ : ∀ e, φ e = χf e := fun _ => rfl
  obtain ⟨Pr⟩ := hst.nonempty_standardEtalePresentation
  set θ := φ Pr.x with hθ
  obtain ⟨-, θ₀, hθ₀, hθθ₀⟩ := goodF Pr.x
  have hbound : ∀ e, ‖χf e‖ ≤ 1 := fun e => (goodF e).1
  have hunit : ∀ u, IsUnit u → ‖φ u‖ = 1 := fun u hu => norm_map_eq_one_of_isUnit χf hbound hu
  have hev : ∀ p : Polynomial R, aeval θ p = φ (aeval Pr.x p) := fun p =>
    Polynomial.aeval_algHom_apply φ Pr.x p
  refine ⟨Pr.f.map (algebraMap R Ω), θ₀, θ, ⟨Pr.monic_f.map _, fun i => ?_, hθ₀, ?_, ?_, normValuation_lt_one_iff.2 hθθ₀⟩,
    fun i => ?_⟩
  · rw [coeff_map]; exact (Pr.f.coeff i).2
  · rw [eval_map, ← aeval_def, hev, Pr.hasMap.1, map_zero]
  · rw [derivative_map, eval_map, ← aeval_def, hev]
    exact normValuation_eq_one_iff.2 (hunit _ Pr.hasMap.isUnit_derivative_f)
  · let ei : Localization.Away f :=
      algebraMap (awayJacobian H) _ (algebraMap (quotientRing H) (awayJacobian H) (Ideal.Quotient.mk _ (MvPolynomial.X i)))
    have hei : φ ei = δ i := by rw [hφ, hχf, hχ, hχB, MvPolynomial.eval₂_X]
    obtain ⟨p, n, hpn⟩ := Pr.exists_mul_aeval_x_g_pow_eq_aeval_x ei
    have h2 := congrArg φ hpn
    rw [map_mul, map_pow, hei, ← hev, ← hev] at h2
    have hg1 : ‖aeval θ Pr.g‖ = 1 := by rw [hev]; exact hunit _ Pr.hasMap.2
    have hg0 : (aeval θ Pr.g) ^ n ≠ 0 :=
      pow_ne_zero _ (by intro h0; rw [h0, norm_zero] at hg1; exact zero_ne_one hg1)
    exact ⟨aeval θ p, aeval_mem_sup_adjoin R θ p, (aeval θ Pr.g) ^ n, pow_mem (aeval_mem_sup_adjoin R θ Pr.g) n,
      by rw [map_pow, normValuation_eq_one_iff.2 hg1, one_pow], eq_div_of_mul_eq hg0 h2⟩

end LocalHenselianPoint
end Desingularization.SemistableReduction.FormalFlows
