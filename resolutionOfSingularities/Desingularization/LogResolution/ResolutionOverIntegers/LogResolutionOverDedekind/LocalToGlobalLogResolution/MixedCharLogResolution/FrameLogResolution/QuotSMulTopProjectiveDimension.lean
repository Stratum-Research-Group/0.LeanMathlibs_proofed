import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.QuotSMulTopModules
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.SerreRegularityCriterion

universe u

open CategoryTheory IsLocalRing Pointwise

variable {R : Type u} [CommRing R] (x : R)

noncomputable def quotSMulTopMap {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : QuotSMulTop x M →ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x N :=
  linearMapOfSurjectiveAlgebraMap (algebraMap_quotient_span_surjective x) (QuotSMulTop.map x f)

lemma quotSMulTop_map_injective_of_isSMulRegular {K F M : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F]
    [Module R F] [AddCommGroup M] [Module R M] (ι : K →ₗ[R] F) (f : F →ₗ[R] M)
    (hι : Function.Injective ι) (hex : Function.Exact ι f) (hM : IsSMulRegular M x) :
    Function.Injective (QuotSMulTop.map x ι) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists] at hq
  obtain ⟨w, -, hw⟩ := hq
  have h1 : f (ι k) = 0 := hex.apply_apply_eq_zero k
  rw [← hw, map_smul] at h1
  have h2 : f w = 0 := hM (show x • f w = x • 0 by rw [h1, smul_zero])
  obtain ⟨k', rfl⟩ := (hex w).mp h2
  have h3 : k = x • k' := hι (by rw [map_smul, hw])
  rw [Submodule.Quotient.mk_eq_zero, h3]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

variable [IsNoetherianRing R]

theorem hasProjectiveDimensionLT_quotSMulTop (hxR : IsSMulRegular R x) :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], IsSMulRegular M x →
      HasProjectiveDimensionLT (ModuleCat.of R M) n →
        HasProjectiveDimensionLT (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ hM h
  match n, ih, h with
  | 0, _, h =>
    have hz : Limits.IsZero (ModuleCat.of R M) :=
      (hasProjectiveDimensionLT_zero_iff_isZero (X := ModuleCat.of R M)).mp h
    have : Subsingleton M := (ModuleCat.isZero_iff_subsingleton).mp hz
    have : Subsingleton (QuotSMulTop x M) := (Submodule.mkQ_surjective _).subsingleton
    exact ProjectiveDimensionOfRegular.hasProjectiveDimensionLT_of_subsingleton _ 0
  | 1, _, h =>
    have hP : Projective (ModuleCat.of R M) := projective_iff_hasProjectiveDimensionLT_one.mpr h
    have : Module.Projective R M := (IsProjective.iff_projective M).mpr hP
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hfg : ∀ y, quotSMulTopMap x f (quotSMulTopMap x g y) = y := fun y => by
      show QuotSMulTop.map x f (QuotSMulTop.map x g y) = y
      rw [← LinearMap.comp_apply, ← QuotSMulTop.map_comp, hg, QuotSMulTop.map_id]
      rfl
    let ret : Retract (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
        (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x (Fin k → R))) :=
      { i := ModuleCat.ofHom (quotSMulTopMap x g)
        r := ModuleCat.ofHom (quotSMulTopMap x f)
        retract := ModuleCat.hom_ext (LinearMap.ext hfg) }
    have := projective_quotSMulTop_pi x k
    exact ret.hasProjectiveDimensionLT 1
  | m + 2, ih, h =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    have hShortExact := LinearMap.shortExact_shortComplexKer hf
    have hP : Projective (ModuleCat.of R (Fin k → R)) := ProjectiveDimensionOfRegular.projective_moduleCat_of_projective _
    have hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) (m + 1) :=
      (hShortExact.hasProjectiveDimensionLT_X₃_iff m hP).mp h
    have hKreg : IsSMulRegular (LinearMap.ker f) x := by
      intro a b hab
      apply Subtype.ext
      funext i
      have := congrArg (fun z : LinearMap.ker f => (z : Fin k → R) i) hab
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
      exact hxR this
    have hKerStatement := ih (m + 1) (by omega) (LinearMap.ker f) hKreg hK
    have hex := LinearMap.exact_subtype_ker_map f
    have hSE' := ProjectiveDimensionOfRegular.shortExact_of_exact (quotSMulTopMap x (LinearMap.ker f).subtype) (quotSMulTopMap x f)
      (quotSMulTop_map_injective_of_isSMulRegular x _ f (LinearMap.ker f).injective_subtype hex hM)
      (QuotSMulTop.map_surjective x hf) (QuotSMulTop.map_exact x hex hf)
    have := projective_quotSMulTop_pi x k
    have h2 : HasProjectiveDimensionLT
        (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x (Fin k → R))) (m + 1 + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (m + 1 + 1) (by omega)
    exact hSE'.hasProjectiveDimensionLT_X₃ (m + 1) hKerStatement h2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.SerreRegularityCriterion
