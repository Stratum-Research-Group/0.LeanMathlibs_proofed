import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ProjectiveDimensionOfRegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.SerreRegularityCriterion

universe u

open CategoryTheory IsLocalRing TensorProduct

variable {R : Type u} [CommRing R] [IsLocalRing R]

lemma one_tmul_eq_zero_iff_mem_maximalIdeal_smul_top {M : Type u} [AddCommGroup M] [Module R M] (y : M) :
    (1 : ResidueField R) ⊗ₜ[R] y = 0 ↔ y ∈ maximalIdeal R • (⊤ : Submodule R M) := by
  have h := quotTensorEquivQuotSMul_mk_one_tmul (M := M) (maximalIdeal R) y
  rw [← Submodule.Quotient.mk_eq_zero, ← h]
  exact (LinearEquiv.map_eq_zero_iff _).symm

lemma exists_one_tmul_eq {M : Type u} [AddCommGroup M] [Module R M] (t : ResidueField R ⊗[R] M) :
    ∃ y : M, (1 : ResidueField R) ⊗ₜ[R] y = t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a y =>
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
    refine ⟨r • y, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rfl
  | add a b ha hb =>
    obtain ⟨y, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := hb
    exact ⟨y + z, by rw [TensorProduct.tmul_add]⟩

lemma lTensor_residueField_injective_of_socle (s : R) (hs0 : s ≠ 0) (hsm : ∀ y ∈ maximalIdeal R, s * y = 0)
    {K F : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [Module.Free R K]
    (ι : K →ₗ[R] F) (hι : Function.Injective ι) :
    Function.Injective (ι.lTensor (ResidueField R)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro t ht
  rw [LinearMap.mem_ker] at ht
  obtain ⟨κ, rfl⟩ := exists_one_tmul_eq t
  rw [LinearMap.lTensor_tmul, one_tmul_eq_zero_iff_mem_maximalIdeal_smul_top] at ht
  rw [one_tmul_eq_zero_iff_mem_maximalIdeal_smul_top]
  have hs : s • ι κ = 0 := by
    refine Submodule.smul_induction_on ht ?_ ?_
    · intro r hr n _
      rw [smul_smul, hsm r hr, zero_smul]
    · intro a b ha hb
      rw [smul_add, ha, hb, add_zero]
  have hsκ : s • κ = 0 := hι (by rw [map_smul, hs, map_zero])
  let b := Module.Free.chooseBasis R K
  have hc : ∀ i, b.repr κ i ∈ maximalIdeal R := by
    intro i
    by_contra hi
    have hu : IsUnit (b.repr κ i) := (IsLocalRing.notMem_maximalIdeal).mp hi
    have : s * b.repr κ i = 0 := by
      have := congrArg (fun z => b.repr z i) hsκ
      simpa using this
    exact hs0 ((hu.mul_left_eq_zero).mp this)
  rw [← b.linearCombination_repr κ, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hc i) Submodule.mem_top

variable [IsNoetherianRing R]

theorem free_of_hasProjectiveDimensionLT_of_socle (s : R) (hs0 : s ≠ 0) (hsm : ∀ y ∈ maximalIdeal R, s * y = 0) :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLT (ModuleCat.of R M) n → Module.Free R M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ h
  match n, ih, h with
  | 0, _, h =>
    have hz : Limits.IsZero (ModuleCat.of R M) :=
      (hasProjectiveDimensionLT_zero_iff_isZero (X := ModuleCat.of R M)).mp h
    have : Subsingleton M := (ModuleCat.isZero_iff_subsingleton).mp hz
    exact Module.Free.of_subsingleton R M
  | 1, _, h =>
    have hP : Projective (ModuleCat.of R M) := projective_iff_hasProjectiveDimensionLT_one.mpr h
    have : Module.Projective R M := (IsProjective.iff_projective M).mpr hP
    exact Module.free_of_flat_of_isLocalRing
  | m + 2, ih, h =>
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
    have hShortExact := LinearMap.shortExact_shortComplexKer hf
    have hP : Projective (ModuleCat.of R (Fin k → R)) := ProjectiveDimensionOfRegular.projective_moduleCat_of_projective _
    have hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) (m + 1) :=
      (hShortExact.hasProjectiveDimensionLT_X₃_iff m hP).mp h
    have : Module.Free R (LinearMap.ker f) := ih (m + 1) (by omega) (LinearMap.ker f) hK
    exact Module.free_of_lTensor_residueField_injective (LinearMap.ker f).subtype f hf
      (LinearMap.exact_subtype_ker_map f)
      (lTensor_residueField_injective_of_socle s hs0 hsm _ (LinearMap.ker f).injective_subtype)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum.SerreRegularityCriterion
