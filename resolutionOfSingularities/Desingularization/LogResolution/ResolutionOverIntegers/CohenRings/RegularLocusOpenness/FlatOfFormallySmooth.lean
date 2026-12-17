import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.MaximalIdealPowersOfKernel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalFlatnessCriterionProof
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
open IsLocalRing MvPolynomial TensorProduct
universe u v

namespace FormallySmoothFlat

theorem sum_tmul_eq_zero_of_sum_smul_eq_zero {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Algebra.FormallySmooth A B] {r : ℕ}
    (b : Fin r → B) (a : Fin r → maximalIdeal A) (h : ∑ i, (a i : A) • b i = 0) :
    (∑ i, b i ⊗ₜ[A] a i : B ⊗[A] maximalIdeal A) = 0 := by
  classical
  have := LocalFlatnessCriterion.moduleFinite_tensor_ideal A B B (maximalIdeal A)
  rw [← Submodule.mem_bot B, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top,
    Submodule.mem_iInf]
  intro s
  let ev : MvPolynomial B A →ₐ[A] B := aeval id
  have hev : Function.Surjective ev := fun x => ⟨X x, by simp [ev]⟩
  let N := (maximalIdeal B).comap ev
  have hle : N ^ (s + 1) ≤ (maximalIdeal B ^ (s + 1)).comap ev := Ideal.le_comap_pow _ _
  let g := Ideal.quotientMapₐ (maximalIdeal B ^ (s + 1)) ev hle
  have hg : Function.Surjective g := Ideal.quotientMap_surjective (H := hle) hev
  have hnil : IsNilpotent (RingHom.ker (g : MvPolynomial B A ⧸ N ^ (s + 1) →+* B ⧸ maximalIdeal B ^ (s + 1))) := by
    refine ⟨s + 1, eq_bot_iff.2 ((Ideal.pow_right_mono (J := N.map (Ideal.Quotient.mk _)) (fun z hz => ?_) _).trans ?_)⟩
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (Ideal.pow_le_self (Nat.succ_ne_zero s)
        ((Ideal.Quotient.eq_zero_iff_mem (a := ev z)).1 hz)))
    · rw [← Ideal.map_pow, Ideal.map_quotient_self]
  let σ := Algebra.FormallySmooth.liftOfSurjective (Ideal.Quotient.mkₐ A _) g hg hnil
  choose P hP using fun i => Ideal.Quotient.mk_surjective (σ (b i))
  have hPb : ∀ i, b i - ev (P i) ∈ maximalIdeal B ^ (s + 1) := fun i => by
    rw [← Ideal.Quotient.eq]
    exact (Algebra.FormallySmooth.liftOfSurjective_apply _ g hg hnil (b i)).symm.trans (congrArg g (hP i).symm)
  have hf : ∑ i, (a i : A) • P i ∈ N ^ (s + 1) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk A, map_sum]
    simp only [map_smul, Ideal.Quotient.mkₐ_eq_mk, hP]
    simpa only [map_sum, map_smul, map_zero] using congrArg σ h
  obtain ⟨F₀, hF₀⟩ := exists_finset_rename_mem_pow_comap N _ hf
  let F : Finset B := F₀ ∪ Finset.univ.biUnion fun i => (P i).vars
  obtain ⟨f, hfN, hfe⟩ := hF₀ F Finset.subset_union_left
  choose Q hQ using fun i => exists_rename_eq_of_vars_subset_range (P i) (Subtype.val : F → B) Subtype.val_injective
    fun x hx => ⟨⟨x, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)⟩, rfl⟩
  obtain rfl : f = ∑ i, (a i : A) • Q i := rename_injective _ Subtype.val_injective (by
    rw [hfe, map_sum]; simp only [map_smul, hQ])
  set N' := N.comap (rename (Subtype.val : F → B))
  let R := Localization.AtPrime N'
  let ι := IsScalarTower.toAlgHom A (MvPolynomial F A) R
  let ψ : R →ₐ[A] B := IsLocalization.liftAlgHom (M := N'.primeCompl) (f := ev.comp (rename Subtype.val)) fun y => by
    by_contra hn; exact y.2 hn
  have hψ : ∀ q, ψ (ι q) = ev (rename Subtype.val q) := fun q => IsLocalization.lift_eq _ q
  have hψm : (maximalIdeal R).map ψ ≤ maximalIdeal B := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    exact fun q hq => show ψ (ι q) ∈ maximalIdeal B by rw [hψ]; exact hq
  have hN : (maximalIdeal A).map C ≤ N' := Ideal.map_le_iff_le_comap.2 fun c hc => by
    show ev (rename _ (C c)) ∈ maximalIdeal B
    rw [rename_C, ← algebraMap_eq, AlgHom.commutes]; exact map_nonunit _ c hc
  let μ : R ⊗[A] maximalIdeal A →ₗ[R] R :=
    (AlgebraTensorModule.rid A R R).toLinearMap ∘ₗ AlgebraTensorModule.lTensor R R (maximalIdeal A).subtype
  have hμ : Function.Injective μ := (AlgebraTensorModule.rid A R R).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := R) _ Subtype.val_injective)
  have hμt : ∀ (q : R) (c : maximalIdeal A), μ (q ⊗ₜ c) = (c : A) • q := fun q c => by simp [μ]
  have hz : μ (∑ i, ι (Q i) ⊗ₜ a i) = ι (∑ i, (a i : A) • Q i) := by simp only [map_sum, hμt, map_smul]
  have hK := mem_pow_mul_map_maximalIdeal_of_mem_pow_succ N' hN s (f := ι (∑ i, (a i : A) • Q i))
    (by rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hfN)
    (by
      rw [map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul, Algebra.smul_def]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (a i).2))
  have hr : (maximalIdeal A).map (algebraMap A R) ≤ LinearMap.range μ :=
    Ideal.map_le_iff_le_comap.2 fun c hc => ⟨1 ⊗ₜ ⟨c, hc⟩, by rw [hμt, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨w, hw, hwe⟩ : ι (∑ i, (a i : A) • Q i) ∈ (maximalIdeal R ^ s • ⊤ : Submodule R _).map μ := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact Ideal.mul_mono_right hr hK
  obtain rfl := hμ (hwe.trans hz.symm)
  have hpush : ∀ w ∈ (maximalIdeal R ^ s • ⊤ : Submodule R (R ⊗[A] maximalIdeal A)),
      ψ.toLinearMap.rTensor _ w ∈ (maximalIdeal B ^ s • ⊤ : Submodule B (B ⊗[A] maximalIdeal A)) := fun w hw => by
    refine Submodule.smul_induction_on hw (fun q hq z _ => ?_) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
    have e : ψ.toLinearMap.rTensor _ (q • z) = ψ q • ψ.toLinearMap.rTensor _ z := by
      induction z with
      | tmul x c => simp [smul_tmul']
      | add x y hx hy => simp only [smul_add, map_add, hx trivial, hy trivial]
    rw [e]
    refine Submodule.smul_mem_smul (Ideal.pow_right_mono hψm s ?_) Submodule.mem_top
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hq
  have h1 := hpush _ hw
  have e : (∑ i, b i ⊗ₜ[A] a i : B ⊗[A] maximalIdeal A) = ψ.toLinearMap.rTensor _ (∑ i, ι (Q i) ⊗ₜ a i) +
      ∑ i, (b i - ev (P i)) • ((1 : B) ⊗ₜ[A] a i) := by
    simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hψ, hQ, ← Finset.sum_add_distrib, smul_tmul',
      smul_eq_mul, mul_one, ← add_tmul, add_sub_cancel]
  rw [e]
  exact add_mem h1 (sum_mem fun i _ =>
    Submodule.smul_mem_smul (Ideal.pow_le_pow_right (Nat.le_succ s) (hPb i)) Submodule.mem_top)

theorem flat_of_formallySmooth (A : Type u) (B : Type v) [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Algebra.FormallySmooth A B] :
    Module.Flat A B := by
  refine localFlatnessCriterion A B B (maximalIdeal A) (Ideal.map_le_iff_le_comap.2 fun c hc => map_nonunit _ c hc) ?_ ?_
  · let _ := Ideal.Quotient.field (maximalIdeal A)
    infer_instance
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨r, a, b, rfl⟩ := exists_sum_tmul_eq x
    have := sum_tmul_eq_zero_of_sum_smul_eq_zero b a (by simpa using hx)
    simpa using congrArg (TensorProduct.comm A B (maximalIdeal A)) this

end FormallySmoothFlat

theorem flatOfFormallySmoothNoetherian : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFormallySmoothNoetherian.{u, v} := by
  intro A B _ _ _ _ _ h
  refine Module.flat_of_isLocalized_maximal B B (fun P _ => Localization.AtPrime P)
    (fun P _ => Algebra.linearMap B (Localization.AtPrime P)) fun P _ => ?_
  let q := P.comap (algebraMap A B)
  let _ : Algebra (Localization.AtPrime q) (Localization.AtPrime P) :=
    (Localization.localRingHom q P (algebraMap A B) rfl).toAlgebra
  have : IsScalarTower A (Localization.AtPrime q) (Localization.AtPrime P) :=
    .of_algebraMap_eq fun c => (Localization.localRingHom_to_map q P (algebraMap A B) rfl c).symm
  have : IsLocalHom (algebraMap (Localization.AtPrime q) (Localization.AtPrime P)) :=
    Localization.isLocalHom_localRingHom q P (algebraMap A B) rfl
  have : Algebra.FormallySmooth (Localization.AtPrime q) (Localization.AtPrime P) :=
    Algebra.FormallySmooth.localization_base q.primeCompl
  have := FormallySmoothFlat.flat_of_formallySmooth (Localization.AtPrime q) (Localization.AtPrime P)
  exact Module.Flat.trans A (Localization.AtPrime q) _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
