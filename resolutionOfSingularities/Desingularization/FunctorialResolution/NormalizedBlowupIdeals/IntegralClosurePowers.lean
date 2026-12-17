import Desingularization.FunctorialResolution.NormalizedBlowupIdeals.EffectiveCartier
import Desingularization.FunctorialResolution.SupportPowers
import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosurePowerSheaf
import Desingularization.FunctorialResolution.Ingredients.NormalizationProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupIdeals

open Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.IntegralClosurePowers

theorem integralClosureIdeal_span_mul {C : Type u} [CommRing C]
    (hloc : ∀ (m : Ideal C) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m))
    {a : C} (ha : a ∈ nonZeroDivisors C) (J : Ideal C) :
    integralClosureIdeal (Ideal.span {a} * J) = Ideal.span {a} * integralClosureIdeal J := by
  have hpow : ∀ j : ℕ, (Ideal.span {a} * J) ^ j = Ideal.span {a ^ j} * J ^ j := fun j => by
    rw [mul_pow, Ideal.span_singleton_pow]
  apply le_antisymm
  · intro x hx
    rw [mem_integralClosureIdeal_iff] at hx
    obtain ⟨n, c, hc, hx⟩ := hx
    have hd : ∀ j, ∃ d ∈ J ^ j, a ^ j * d = c j := fun j => by
      have h := hc j
      rw [hpow, Ideal.mem_span_singleton_mul] at h
      exact h
    choose d hdJ hdc using hd
    have hx' : x ^ n + ∑ i ∈ Finset.range n, d (n - i) * a ^ (1 * (n - i)) * x ^ i = 0 := by
      rw [← hx]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hdc, one_mul]
      ring
    obtain ⟨y, hy⟩ := pow_dvd_of_integral_equation_of_locally_normal hloc a ha x 1 n d hx'
    rw [pow_one] at hy
    subst hy
    rw [Ideal.mem_span_singleton_mul]
    refine ⟨y, ?_, rfl⟩
    rw [mem_integralClosureIdeal_iff]
    refine ⟨n, d, hdJ, ?_⟩
    have hscale := integral_polynomial_scale_eq a y n d
    have hzero : a ^ n * (y ^ n + ∑ i ∈ Finset.range n, d (n - i) * y ^ i) = 0 := by
      rw [← hscale, ← hx]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hdc]
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem ha n)).mp hzero
  · intro x hx
    rw [Ideal.mem_span_singleton_mul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [mem_integralClosureIdeal_iff] at hy ⊢
    obtain ⟨n, c, hc, h⟩ := hy
    refine ⟨n, fun j => a ^ j * c j, fun j => ?_, integral_equation_mul_left a y n c h⟩
    rw [hpow]
    exact Ideal.mem_span_singleton_mul.mpr ⟨c j, hc j, rfl⟩

theorem isNormal_normalization (hNC : NormalizationSectionsEqIntegralClosure.{u}) (hNN : NormalizationIsNormal.{u})
    {S X : Scheme.{u}} [IsNoetherian S] [IsReduced S] (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (K : S.IdealSheafData) (hK : IsNowhereDense (K.support : Set S)) (hπ : IsNormalizedBlowup π K) :
    IsNormalScheme π.normalization := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (π.fromNormalization.base x)) isOpen_univ
  have hV : IsAffineOpen (π.fromNormalization ⁻¹ᵁ U) := hU.preimage π.fromNormalization
  have hx : x ∈ π.fromNormalization ⁻¹ᵁ U := hxU
  obtain ⟨φ, -⟩ := hNC S X π K hK hπ ⟨U, hU⟩
  haveI : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  set P := (hV.primeIdealOf ⟨x, hx⟩).asIdeal with hP
  set Q : Ideal (integralClosure Γ(S, U) (FractionRing Γ(S, U))) := P.map φ with hQ
  haveI : Q.IsPrime := Ideal.map_isPrime_of_equiv φ
  obtain ⟨h1, h2⟩ := hNN Γ(S, U) Q
  letI := π.normalization.presheaf.algebra_section_stalk (⟨x, hx⟩ : π.fromNormalization ⁻¹ᵁ U)
  haveI := hV.isLocalization_stalk ⟨x, hx⟩
  have H : P.primeCompl.map φ.toMonoidHom = Q.primeCompl := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ hzQ
      apply hz
      exact (Ideal.comap_map_of_bijective φ φ.bijective).le hzQ
    · intro hy
      exact Submonoid.mem_map.mpr
        ⟨φ.symm y, fun h => hy (by simpa using Ideal.mem_map_of_mem φ h), by simp⟩
  let e1 : π.normalization.presheaf.stalk
      ((⟨x, hx⟩ : π.fromNormalization ⁻¹ᵁ U) : π.normalization) ≃+* Localization.AtPrime P :=
    (IsLocalization.algEquiv P.primeCompl _ (Localization.AtPrime P)).toRingEquiv
  let e2 : Localization.AtPrime P ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime Q) φ H
  let e := e1.trans e2
  exact ⟨MulEquiv.isDomain (Localization.AtPrime Q) e.toMulEquiv, IsIntegrallyClosed.of_equiv e.symm⟩

theorem idealSheafData_ideal_pow {X : Scheme.{u}} (I : X.IdealSheafData) (k : ℕ) (U : X.affineOpens) :
    (I ^ k).ideal U = I.ideal U ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ih]

theorem integralClosurePow_mul_eq {N : Scheme.{u}} (hN : IsNormalScheme N) {L KK K' J : N.IdealSheafData} (d : ℕ)
    (hL : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L) (hK' : K' = L * KK)
    (hJ : ∀ V : N.affineOpens, (J.ideal V : Set Γ(N, V)) = integralClosureSet (K'.ideal V ^ d)) :
    J = L ^ d * integralClosurePow KK d := by
  subst hK'
  have key : ∀ V : N.affineOpens,
      J.ideal V = integralClosureIdeal ((L.ideal V * KK.ideal V) ^ d) := fun V => by
    apply SetLike.coe_injective
    rw [hJ V, coe_integralClosureIdeal, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  choose U f hxU hf hLU using hL
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U ?_ fun x => ?_
  · rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩
  · have hloc := isNormal_localization_maximal_sections hN (U x).2
    rw [key, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, idealSheafData_ideal_pow,
      integralClosurePow_ideal, hLU, mul_pow, Ideal.span_singleton_pow]
    exact integralClosureIdeal_span_mul hloc (pow_mem (hf x) d) _

end Desingularization.FunctorialResolution.NormalizedBlowupIdeals
