import Foliation.Curves.Local.Derivations.HenselisationNormalFormStatements
import Foliation.Curves.Local.Derivations.HenselLiftUniversalProperty

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem localizationAtContraction_le_adjoinLocalization (S : Subalgebra k Ω) (η : Ω) : localizationAtContraction S ≤ adjoinLocalization S η := by
  rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
  exact ⟨C ⟨a, ha⟩, C ⟨s, hs⟩, by simpa using hs1, by simp⟩

theorem le_localizationAtContraction (S : Subalgebra k Ω) : S ≤ localizationAtContraction S := fun s hs =>
  ⟨s, hs, 1, S.one_mem, norm_one, by rw [div_one]⟩

def toLocalizationAtContraction (S : Subalgebra k Ω) : S →+* localizationAtContraction S := (Subalgebra.inclusion (le_localizationAtContraction S)).toRingHom

@[simp] theorem toLocalizationAtContraction_coe (S : Subalgebra k Ω) (s : S) : ((toLocalizationAtContraction S s : localizationAtContraction S) : Ω) = s := rfl

theorem val_comp_toLocalizationAtContraction (S : Subalgebra k Ω) :
    ((localizationAtContraction S).val.toRingHom).comp (toLocalizationAtContraction S) = algebraMap S Ω := RingHom.ext fun _ => rfl

theorem isUnit_toLocalizationAtContraction (S : Subalgebra k Ω) (s : S) (hs : ‖(s : Ω)‖ = 1) : IsUnit (toLocalizationAtContraction S s) := by
  have hs0 : (s : Ω) ≠ 0 := by intro e; rw [e, norm_zero] at hs; exact zero_ne_one hs
  refine IsUnit.of_mul_eq_one (⟨(s : Ω)⁻¹, 1, S.one_mem, s, s.2, hs, (one_div _).symm⟩ : localizationAtContraction S) ?_
  exact Subtype.ext (by simp [hs0])

theorem exists_map_toLocalizationAtContraction_eq_C_mul (S : Subalgebra k Ω) (p : Polynomial (localizationAtContraction S)) :
    ∃ s : S, ‖(s : Ω)‖ = 1 ∧ ∃ p' : Polynomial S, p'.map (toLocalizationAtContraction S) = C (toLocalizationAtContraction S s) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨s1, h1, p1, e1⟩ := hp
    obtain ⟨s2, h2, p2, e2⟩ := hq
    refine ⟨s1 * s2, by simp [h1, h2], C s2 * p1 + C s1 * p2, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, e1, e2, _root_.map_mul]
    ring
  | monomial n a =>
    obtain ⟨a0, ha0, s0, hs0, h1, e⟩ := a.2
    have hs0' : s0 ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨⟨s0, hs0⟩, h1, monomial n ⟨a0, ha0⟩, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    apply Subtype.ext
    show a0 = s0 * (a : Ω)
    rw [e, mul_div_cancel₀ _ hs0']

theorem minpoly_map_dvd_of_aeval_eq_zero_localizationAtContraction (S : Subalgebra k Ω) [IsIntegrallyClosed S] {η : Ω} (hint : IsIntegral S η)
    (p : Polynomial (localizationAtContraction S)) (hp : (p.map (localizationAtContraction S).val.toRingHom).eval η = 0) :
    (minpoly S η).map (toLocalizationAtContraction S) ∣ p := by
  obtain ⟨s, hs1, p', e⟩ := exists_map_toLocalizationAtContraction_eq_C_mul S p
  have hp' : aeval η p' = 0 := by
    have : p'.map (algebraMap S Ω) = (p'.map (toLocalizationAtContraction S)).map (localizationAtContraction S).val.toRingHom := by
      rw [Polynomial.map_map, val_comp_toLocalizationAtContraction]
    rw [aeval_def, eval₂_eq_eval_map, this, e, Polynomial.map_mul, eval_mul, hp, mul_zero]
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint hp'
  have hu := isUnit_toLocalizationAtContraction S s hs1
  refine ⟨C (↑hu.unit⁻¹ : localizationAtContraction S) * q.map (toLocalizationAtContraction S), ?_⟩
  have h2 := congrArg (Polynomial.map (toLocalizationAtContraction S)) hq
  rw [e, Polynomial.map_mul] at h2
  calc p = C (↑hu.unit⁻¹ : localizationAtContraction S) * (C (toLocalizationAtContraction S s) * p) := by
        rw [← mul_assoc, ← C_mul, Units.inv_mul_of_eq hu.unit_spec, C_1, one_mul]
    _ = _ := by rw [h2]; ring

section Et
variable [IsUltrametricDist Ω]

theorem essentiallyEtale_adjoinLocalization_over_localizationAtContraction (S : Subalgebra k Ω) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) [IsIntegrallyClosed S]
    {η : Ω} (hη : IsHenselRootMinpoly S η)
    {R : Type u} [CommRing R] [Algebra (localizationAtContraction S) R] (j : R →+* Ω) (hj : Function.Injective j)
    (hjA : ∀ a : localizationAtContraction S, j (algebraMap (localizationAtContraction S) R a) = a)
    (himg : ∀ x : Ω, x ∈ adjoinLocalization S η ↔ ∃ r, j r = x) : Algebra.EssentiallyEtale (localizationAtContraction S) R := by
  classical
  have hjc : j.comp (algebraMap (localizationAtContraction S) R) = (localizationAtContraction S).val.toRingHom := RingHom.ext fun a => hjA a
  have hjev : ∀ (p : Polynomial (localizationAtContraction S)) (r : R), j (aeval r p) = (p.map (localizationAtContraction S).val.toRingHom).eval (j r) := by
    intro p r
    rw [aeval_def, hom_eval₂, hjc, eval_map]
  have hjS : ∀ (p : Polynomial S) (r : R), j (aeval r (p.map (toLocalizationAtContraction S))) = (p.map (algebraMap S Ω)).eval (j r) := by
    intro p r
    rw [hjev, Polynomial.map_map, val_comp_toLocalizationAtContraction]
  have hnorm : ∀ r : R, ‖j r‖ ≤ 1 := by
    intro r
    obtain ⟨x, hx⟩ : j r ∈ adjoinLocalization S η := (himg _).2 ⟨r, rfl⟩
    exact norm_le_one_of_mem_adjoinLocalization hS hη.2.1.le ⟨x, hx⟩
  have hunit : ∀ r : R, IsUnit r ↔ ‖j r‖ = 1 := by
    intro r
    constructor
    · rintro ⟨u, rfl⟩
      have e : ‖j u‖ * ‖j ↑u⁻¹‖ = 1 := by rw [← norm_mul, ← _root_.map_mul, Units.mul_inv, _root_.map_one, norm_one]
      refine le_antisymm (hnorm _) (not_lt.1 fun hlt => ?_)
      have : ‖j u‖ * ‖j ↑u⁻¹‖ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hnorm _)) hlt
      rw [e] at this; exact lt_irrefl _ this
    · intro h1
      have hm : j r ∈ adjoinLocalization S η := (himg _).2 ⟨r, rfl⟩
      obtain ⟨r', hr'⟩ := (himg _).1 (inv_mem_adjoinLocalization hm h1)
      have h0 : j r ≠ 0 := by intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
      refine IsUnit.of_mul_eq_one r' (hj ?_)
      rw [_root_.map_mul, hr', _root_.map_one, mul_inv_cancel₀ h0]
  have hnt : Nontrivial R := ⟨⟨0, 1, fun h => by
    have := congrArg j h; rw [_root_.map_zero, _root_.map_one] at this; exact zero_ne_one this⟩⟩
  have hloc : IsLocalRing R := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    by_cases h : ‖j a‖ = 1
    · exact Or.inl ((hunit a).2 h)
    · right
      rw [hunit, _root_.map_sub, _root_.map_one]
      exact norm_one_sub_eq_one_of_norm_lt_one (lt_of_le_of_ne (hnorm a) h)
  have hmax : ∀ r : R, r ∈ maximalIdeal R ↔ ‖j r‖ < 1 := by
    intro r
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
    exact ⟨fun h => lt_of_le_of_ne (hnorm r) h, fun h => h.ne⟩

  set f : Polynomial (localizationAtContraction S) := (minpoly S η).map (toLocalizationAtContraction S) with hf
  have hfm : f.Monic := (minpoly.monic hη.1).map _
  let P : StandardEtalePair (localizationAtContraction S) :=
    { f := f, monic_f := hfm, g := derivative f, cond := ⟨1, 0, 1, by simp⟩ }
  obtain ⟨ηR, hηR⟩ := (himg η).1 (self_mem_adjoinLocalization S η)
  have hfη : aeval ηR f = 0 := by
    apply hj
    rw [hf, hjS, hηR, _root_.map_zero, eval_map_algebraMap]
    exact minpoly.aeval S η
  have hdη : ‖(((minpoly S η).map (algebraMap S Ω)).derivative).eval η‖ = 1 := by
    have e1 : ((minpoly S η).map (algebraMap S Ω)).derivative.eval η = aeval η (derivative (minpoly S η)) := by
      rw [derivative_map, eval_map_algebraMap]
    have e2 := norm_aeval_sub_coeff_zero_lt_one hS hη.2.1 (derivative (minpoly S η))
    have hc : ‖(((derivative (minpoly S η)).coeff 0 : S) : Ω)‖ = 1 := by
      rw [coeff_derivative]; simpa using hη.2.2
    have : aeval η (derivative (minpoly S η)) = ((derivative (minpoly S η)).coeff 0 : Ω) +
        (aeval η (derivative (minpoly S η)) - ((derivative (minpoly S η)).coeff 0 : Ω)) := by ring
    rw [e1, this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hc]; exact ne_of_gt e2), hc,
      max_eq_left e2.le]
  have hgη : IsUnit (aeval ηR (derivative f)) := by
    rw [hunit, hf, derivative_map, hjS, hηR]
    rw [← derivative_map]; exact hdη
  have hmap : P.HasMap ηR := ⟨hfη, hgη⟩
  let ψ : P.Ring →ₐ[localizationAtContraction S] R := P.lift ηR hmap
  have hψX : ψ P.X = ηR := P.lift_X ηR hmap
  have hψa : ∀ p : Polynomial (localizationAtContraction S), ψ (aeval P.X p) = aeval ηR p := by
    intro p; rw [← aeval_algHom_apply, hψX]
  let Pres : StandardEtalePresentation (localizationAtContraction S) P.Ring :=
    { P := P, x := P.X, hasMap := StandardEtalePair.hasMap_X,
      lift_bijective := by rw [StandardEtalePair.lift_X_left]; exact Function.bijective_id }
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨p, n, e⟩ := Pres.exists_mul_aeval_x_g_pow_eq_aeval_x z
    have hp0 : aeval ηR p = 0 := by
      rw [← hψa]; change ψ (aeval P.X p) = 0
      rw [← show z * aeval P.X P.g ^ n = aeval P.X p from e, _root_.map_mul, hz, zero_mul]
    have hdvd : f ∣ p := by
      apply minpoly_map_dvd_of_aeval_eq_zero_localizationAtContraction S hη.1
      have := congrArg j hp0
      rwa [hjev, hηR, _root_.map_zero] at this
    have hX0 : aeval P.X p = 0 := by
      obtain ⟨c, rfl⟩ := hdvd
      rw [_root_.map_mul, (StandardEtalePair.hasMap_X (P := P)).1, zero_mul]
    have e' : z * aeval P.X P.g ^ n = 0 := by rw [show z * aeval P.X P.g ^ n = aeval P.X p from e, hX0]
    exact ((StandardEtalePair.hasMap_X (P := P)).2.pow n).mul_left_eq_zero.1 e'
  letI : Algebra P.Ring R := ψ.toRingHom.toAlgebra
  set q : Ideal P.Ring := (maximalIdeal R).comap ψ with hq
  haveI : q.IsPrime := Ideal.IsPrime.comap ψ
  have hqmem : ∀ z : P.Ring, z ∈ q ↔ ‖j (ψ z)‖ < 1 := fun z => hmax _
  haveI : IsLocalization.AtPrime R q := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      have : ¬ ‖j (ψ y)‖ < 1 := fun h => hy ((hqmem y).2 h)
      exact (hunit _).2 (le_antisymm (hnorm _) (not_lt.1 this))
    · intro z
      obtain ⟨P0, Q0, hQ0, hz⟩ := (himg (j z)).2 ⟨z, rfl⟩
      have hQ0' : aeval P.X (Q0.map (toLocalizationAtContraction S)) ∈ q.primeCompl := by
        show ¬ _ ∈ q
        rw [hqmem, hψa, hjS, hηR, eval_map_algebraMap, hQ0]; exact lt_irrefl 1
      refine ⟨⟨aeval P.X (P0.map (toLocalizationAtContraction S)), ⟨_, hQ0'⟩⟩, hj ?_⟩
      show j (z * ψ (aeval P.X (Q0.map (toLocalizationAtContraction S)))) = j (ψ (aeval P.X (P0.map (toLocalizationAtContraction S))))
      have hQne : aeval η Q0 ≠ 0 := by intro e; rw [e, norm_zero] at hQ0; exact zero_ne_one hQ0
      rw [_root_.map_mul, hψa, hψa, hjS, hjS, hηR, eval_map_algebraMap, eval_map_algebraMap, hz,
        div_mul_cancel₀ _ hQne]
    · intro x y h
      exact ⟨1, by rw [hψinj h]⟩
  let e : Localization.AtPrime q ≃ₐ[P.Ring] R := IsLocalization.algEquiv q.primeCompl _ R
  haveI : IsScalarTower (localizationAtContraction S) P.Ring R := IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  refine ⟨P.Ring, inferInstance, inferInstance, inferInstance, q, inferInstance,
    ⟨AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun a => ?_⟩⟩
  rw [IsScalarTower.algebraMap_apply (localizationAtContraction S) P.Ring (Localization.AtPrime q)]
  show e (algebraMap P.Ring _ _) = _
  rw [AlgEquiv.commutes]
  exact ψ.commutes a

end Et

end Foliation.Curves.Local.Derivations
