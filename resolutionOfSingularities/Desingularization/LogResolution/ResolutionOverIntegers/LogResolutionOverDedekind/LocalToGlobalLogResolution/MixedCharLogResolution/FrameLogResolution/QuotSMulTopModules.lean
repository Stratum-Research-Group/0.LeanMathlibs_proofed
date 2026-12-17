import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FreenessViaSocle
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.SerreRegularityCriterion

universe u

open CategoryTheory IsLocalRing Pointwise

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem exists_isSMulRegular_mem_maximalIdeal_notMem_sq (hsq : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2)
    (hdepth : ∀ s : R, (∀ y ∈ maximalIdeal R, s * y = 0) → s = 0) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ IsSMulRegular R x := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := (associatedPrimes.finite R R).exists_finset_coe
  have hsub : (maximalIdeal R : Set R) ⊆
      ⋃ i ∈ ((insert (maximalIdeal R ^ 2) t : Finset (Ideal R)) : Set (Ideal R)), (i : Set R) := by
    intro y hy
    by_cases hm2 : y ∈ maximalIdeal R ^ 2
    · exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hm2
    · have hnr := hcon y hy hm2
      have : y ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
        rw [biUnion_associatedPrimes_eq_compl_regular]; exact hnr
      obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp this
      have hpt : p ∈ insert (maximalIdeal R ^ 2) t := by
        apply Finset.mem_insert_of_mem
        rw [← Finset.mem_coe, ht]
        exact hp
      exact Set.mem_biUnion (Finset.mem_coe.mpr hpt) hyp
  have hp : ∀ i ∈ (insert (maximalIdeal R ^ 2) t : Finset (Ideal R)),
      i ≠ maximalIdeal R ^ 2 → i ≠ maximalIdeal R ^ 2 → i.IsPrime := by
    intro i hi h1 _
    rcases Finset.mem_insert.mp hi with hh | hh
    · exact absurd hh h1
    · have : i ∈ associatedPrimes R R := by rw [← ht]; exact Finset.mem_coe.mpr hh
      exact IsAssociatedPrime.isPrime this
  obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime _ _ hp).mp hsub
  rcases Finset.mem_insert.mp hi with hh | hh
  · exact hsq (hh ▸ hle)
  · have hass : i ∈ associatedPrimes R R := by rw [← ht]; exact Finset.mem_coe.mpr hh
    obtain ⟨hpr, z, hz⟩ := (isAssociatedPrime_iff).mp hass
    have hieq : i = maximalIdeal R := le_antisymm (le_maximalIdeal hpr.ne_top) hle
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply hpr.ne_top
      rw [eq_top_iff, hz]
      intro r _
      rw [Submodule.mem_colon_singleton, smul_zero]
      exact Submodule.zero_mem _
    refine hz0 (hdepth z fun y hy => ?_)
    have : y ∈ i := hieq ▸ hy
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul] at this
    rw [mul_comm]; exact this

end

section

variable {R : Type u} [CommRing R]

def linearMapOfSurjectiveAlgebraMap {S : Type u} [CommRing S] [Algebra R S] (hS : Function.Surjective (algebraMap R S))
    {P Q : Type u} [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower R S Q] (f : P →ₗ[R] Q) :
    P →ₗ[S] Q where
  toFun := f
  map_add' := f.map_add
  map_smul' s y := by
    obtain ⟨r, rfl⟩ := hS s
    simp only [algebraMap_smul, map_smul, RingHom.id_apply]

@[simp] lemma linearMapOfSurjectiveAlgebraMap_apply {S : Type u} [CommRing S] [Algebra R S]
    (hS : Function.Surjective (algebraMap R S))
    {P Q : Type u} [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower R S Q] (f : P →ₗ[R] Q) (y : P) :
    linearMapOfSurjectiveAlgebraMap hS f y = f y := rfl

variable (x : R)

lemma isTorsionBySet_quotSMulTop (M : Type u) [AddCommGroup M] [Module R M] :
    Module.IsTorsionBySet R (QuotSMulTop x M) (Ideal.span {x} : Set R) := by
  intro m ⟨a, ha⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  show (c * x) • m = 0
  rw [mul_smul]
  have : x • m = 0 := by
    have := QuotSMulTop.mem_annihilator (M := M) x
    exact Module.mem_annihilator.mp this m
  rw [this, smul_zero]

noncomputable scoped instance instModuleQuotientSpanQuotSMulTop (M : Type u) [AddCommGroup M] [Module R M] :
    Module (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
  (isTorsionBySet_quotSMulTop x M).module

scoped instance instIsScalarTowerQuotientSpanQuotSMulTop (M : Type u) [AddCommGroup M] [Module R M] :
    IsScalarTower R (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
  (isTorsionBySet_quotSMulTop x M).isScalarTower

lemma algebraMap_quotient_span_surjective : Function.Surjective (algebraMap R (R ⧸ Ideal.span {x})) :=
  Ideal.Quotient.mk_surjective

noncomputable def quotSMulTopPiEquiv (k : ℕ) :
    QuotSMulTop x (Fin k → R) ≃ₗ[R] (Fin k → R ⧸ Ideal.span {x}) := by
  let g : (Fin k → R) →ₗ[R] (Fin k → R ⧸ Ideal.span {x}) :=
    LinearMap.pi fun i => (Ideal.span {x}).mkQ ∘ₗ LinearMap.proj i
  have hg : Function.Surjective g := by
    intro w
    refine ⟨fun i => (Ideal.Quotient.mk_surjective (w i)).choose, ?_⟩
    funext i
    exact (Ideal.Quotient.mk_surjective (w i)).choose_spec
  have hker : LinearMap.ker g = x • (⊤ : Submodule R (Fin k → R)) := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · intro hv
      have hi : ∀ i, ∃ c : R, x * c = v i := by
        intro i
        have := congrFun hv i
        simp only [g, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.coe_proj, Function.eval, Submodule.mkQ_apply, Pi.zero_apply] at this
        have hm : v i ∈ Ideal.span {x} := (Submodule.Quotient.mk_eq_zero _).mp this
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
        exact ⟨c, by rw [mul_comm]; exact hc⟩
      exact ⟨fun i => (hi i).choose, Submodule.mem_top, funext fun i => (hi i).choose_spec⟩
    · rintro ⟨w, -, rfl⟩
      funext i
      simp only [g, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_proj, Function.eval, Submodule.mkQ_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x))
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg)

lemma projective_quotSMulTop_pi (k : ℕ) :
    Projective (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x (Fin k → R))) := by
  let e : QuotSMulTop x (Fin k → R) ≃ₗ[R ⧸ Ideal.span {x}] (Fin k → R ⧸ Ideal.span {x}) :=
    { linearMapOfSurjectiveAlgebraMap (algebraMap_quotient_span_surjective x) (quotSMulTopPiEquiv x k).toLinearMap with
      invFun := (quotSMulTopPiEquiv x k).symm
      left_inv := (quotSMulTopPiEquiv x k).left_inv
      right_inv := (quotSMulTopPiEquiv x k).right_inv }
  have : Module.Projective (R ⧸ Ideal.span {x}) (QuotSMulTop x (Fin k → R)) :=
    Module.Projective.of_equiv e.symm
  exact ProjectiveDimensionOfRegular.projective_moduleCat_of_projective _

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.SerreRegularityCriterion
