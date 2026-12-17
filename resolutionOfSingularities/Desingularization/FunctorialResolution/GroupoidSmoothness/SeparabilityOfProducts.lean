import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

variable (R : Type u) [CommRing R] [IsDomain R]

lemma isScalarTower_fractionRing_finiteExtension (K' : Type u) [Field K'] [Algebra (FractionRing R) K'] :
    letI : Algebra R K' :=
      ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
    IsScalarTower R (FractionRing R) K' := by
  letI : Algebra R K' :=
    ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
  exact IsScalarTower.of_algebraMap_eq' rfl

theorem isSeparableOver_of_injective {D D' : Type u} [CommRing D] [CommRing D'] [Algebra R D] [Algebra R D']
    (g : D' →ₐ[R] D) (hg : Function.Injective g) (hR : Function.Injective (algebraMap R D'))
    (h : IsSeparableOver R D) : IsSeparableOver R D' := by
  refine ⟨hR, fun K' _ _ _ => ?_⟩
  letI : Algebra R K' :=
    ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
  haveI : IsScalarTower R (FractionRing R) K' := isScalarTower_fractionRing_finiteExtension R K'
  haveI : Module.Flat R K' := Module.Flat.trans R (FractionRing R) K'
  haveI : IsReduced (D ⊗[R] K') := h.2 K'
  have hinj : Function.Injective (Algebra.TensorProduct.map g (AlgHom.id R K')) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := K') g.toLinearMap hg
  exact isReduced_of_injective (Algebra.TensorProduct.map g (AlgHom.id R K')) hinj

lemma pi_tensor_eq_zero {F K' : Type u} [Field F] [AddCommGroup K'] [Module F K'] [Module.Free F K']
    {ι : Type u} (L : ι → Type u) [∀ i, AddCommGroup (L i)] [∀ i, Module F (L i)]
    (z : (∀ i, L i) ⊗[F] K')
    (hz : ∀ i, (LinearMap.proj i : (∀ i, L i) →ₗ[F] L i).rTensor K' z = 0) : z = 0 := by
  classical
  let b := Module.Free.chooseBasis F K'
  let e := TensorProduct.equivFinsuppOfBasisRight (M := ∀ i, L i) b
  let e' := fun i => TensorProduct.equivFinsuppOfBasisRight (M := L i) b
  have key : ∀ (w : (∀ i, L i) ⊗[F] K') i j,
      (e' i ((LinearMap.proj i : (∀ i, L i) →ₗ[F] L i).rTensor K' w)) j = (e w j) i := by
    intro z i j
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x k => simp [e, e']
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, Pi.add_apply, hx, hy]
  apply e.injective
  ext j i
  have := key z i j
  rw [hz i, map_zero] at this
  simpa using this.symm

lemma isReduced_pi' {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, IsReduced (A i)] :
    IsReduced (∀ i, A i) where
  eq_zero x hx := by
    obtain ⟨n, hn⟩ := hx
    funext i
    exact IsReduced.eq_zero _ ⟨n, by simpa using congrFun hn i⟩

theorem isSeparableOver_pi {ι : Type u} [Nonempty ι] (L : ι → Type u) [∀ i, Field (L i)]
    [∀ i, Algebra R (L i)] (h : ∀ i, IsSeparableOver R (L i)) : IsSeparableOver R (∀ i, L i) := by
  refine ⟨?_, fun K' _ _ _ => ?_⟩
  · intro a b hab
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (h i).1 (by simpa using congrFun hab i)
  letI : Algebra R K' :=
    ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
  haveI : IsScalarTower R (FractionRing R) K' := isScalarTower_fractionRing_finiteExtension R K'
  letI : ∀ i, Algebra (FractionRing R) (L i) := fun i => (IsFractionRing.lift (h i).1).toAlgebra
  haveI : ∀ i, IsScalarTower R (FractionRing R) (L i) := fun i =>
    IsScalarTower.of_algebraMap_eq (fun r => (IsFractionRing.lift_algebraMap (h i).1 r).symm)
  haveI : ∀ i, IsReduced (L i ⊗[R] K') := fun i => (h i).2 K'
  haveI := isReduced_pi' (fun i => L i ⊗[R] K')
  let Φ : (∀ i, L i) ⊗[R] K' →ₐ[R] ∀ i, (L i ⊗[R] K') :=
    AlgHom.pi (fun i => Algebra.TensorProduct.map (Pi.evalAlgHom R L i) (AlgHom.id R K'))
  refine isReduced_of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun z hz => ?_)
  let E := IsLocalization.moduleTensorEquiv (nonZeroDivisors R) (FractionRing R) (∀ i, L i) K'
  let E' := fun i => IsLocalization.moduleTensorEquiv (nonZeroDivisors R) (FractionRing R) (L i) K'
  have comm : ∀ (w : (∀ i, L i) ⊗[FractionRing R] K') i,
      Φ (E w) i = E' i ((LinearMap.proj i : (∀ i, L i) →ₗ[FractionRing R] L i).rTensor K' w) := by
    intro w i
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x k => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  obtain ⟨w, rfl⟩ := E.surjective z
  suffices w = 0 by simp [this]
  refine pi_tensor_eq_zero L w fun i => (E' i).injective ?_
  rw [← comm, hz, map_zero, Pi.zero_apply]

theorem isSeparableOver_localization {D : Type u} [CommRing D] [Algebra R D] (M : Submonoid D)
    (hR : Function.Injective (algebraMap R (Localization M))) (h : IsSeparableOver R D) :
    IsSeparableOver R (Localization M) := by
  refine ⟨hR, fun K' _ _ _ => ?_⟩
  letI : Algebra R K' :=
    ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
  haveI : IsReduced (D ⊗[R] K') := h.2 K'
  letI : Algebra (D ⊗[R] K') (Localization M ⊗[R] K') :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R D (Localization M))
      (AlgHom.id R K')).toRingHom.toAlgebra
  haveI : IsScalarTower D (D ⊗[R] K') (Localization M ⊗[R] K') :=
    IsScalarTower.of_algebraMap_eq (fun d => by
      simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply])
  haveI := IsLocalization.tensorProduct_tensorProduct R K' M (Localization M)
    (RingHom.ext fun k => by simp [RingHom.algebraMap_toAlgebra])
  exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid (D ⊗[R] K') M)
    (Localization M ⊗[R] K') inferInstance

lemma algebraMap_atPrime_eq_zero {D : Type u} [CommRing D] [IsReduced D] {Q : Ideal D} [Q.IsPrime]
    (hQ : Q ∈ minimalPrimes D) {x : D} (hx : x ∈ Q) :
    algebraMap D (Localization.AtPrime Q) x = 0 := by
  haveI : IsReduced (Localization.AtPrime Q) :=
    isReduced_localizationPreserves Q.primeCompl _ inferInstance
  refine IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 fun J hJ => ?_)
  have hle : J.comap (algebraMap D (Localization.AtPrime Q)) ≤ Q := by
    intro y hy
    by_contra hyQ
    exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 hy)
      (IsLocalization.map_units (Localization.AtPrime Q) (⟨y, hyQ⟩ : Q.primeCompl)))
  have heq : J.comap (algebraMap D (Localization.AtPrime Q)) = Q :=
    le_antisymm hle (hQ.2 ⟨Ideal.comap_isPrime _ J, bot_le⟩ hle)
  rw [← Ideal.mem_comap, heq]
  exact hx

theorem isSeparableOver_quotient_of_mem_minimalPrimes {D : Type u} [CommRing D] [IsReduced D] [Algebra R D]
    {Q : Ideal D} (hQ : Q ∈ minimalPrimes D) (hinj : Function.Injective (algebraMap R (D ⧸ Q)))
    (h : IsSeparableOver R D) : IsSeparableOver R (D ⧸ Q) := by
  haveI : Q.IsPrime := hQ.1.1
  let g : D ⧸ Q →ₐ[R] Localization.AtPrime Q :=
    Ideal.Quotient.liftₐ Q (IsScalarTower.toAlgHom R D (Localization.AtPrime Q))
      (fun x hx => algebraMap_atPrime_eq_zero hQ hx)
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h0 : algebraMap D (Localization.AtPrime Q) a = 0 := hx
    obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ a).1 h0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ((‹Q.IsPrime›.mem_or_mem (hsa ▸ Q.zero_mem)).resolve_left hs)
  have hRL : Function.Injective (algebraMap R (Localization.AtPrime Q)) := by
    have : algebraMap R (Localization.AtPrime Q) = g.toRingHom.comp (algebraMap R (D ⧸ Q)) := by
      ext r; simp [g]
    rw [this]
    exact hg.comp hinj
  exact isSeparableOver_of_injective R g hg hinj (isSeparableOver_localization R Q.primeCompl hRL h)

theorem isSeparableOver_quotient_minimalPrimes {D : Type u} [CommRing D] [IsReduced D] [IsNoetherianRing D]
    [Algebra R D] (hnzd : ∀ a : R, a ≠ 0 → algebraMap R D a ∈ nonZeroDivisors D)
    (h : IsSeparableOver R D) : ∀ Q ∈ minimalPrimes D, IsSeparableOver R (D ⧸ Q) := by
  intro Q hQ
  refine isSeparableOver_quotient_of_mem_minimalPrimes R hQ ?_ h
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  by_contra ha0
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem] at ha
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ) ha
    (hnzd a ha0)

lemma isReduced_of_etale_of_isDomain {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] : IsReduced B := by
  haveI : Module.Flat A B := inferInstance
  haveI : IsReduced (FractionRing A ⊗[A] B) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing A) (FractionRing A ⊗[A] B)
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : B →ₐ[A] FractionRing A ⊗[A] B) := by
    have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := B)
      (Algebra.linearMap A (FractionRing A)) (IsFractionRing.injective A (FractionRing A))
    have : ⇑(Algebra.TensorProduct.includeRight : B →ₐ[A] FractionRing A ⊗[A] B) =
        (LinearMap.rTensor B (Algebra.linearMap A (FractionRing A))) ∘ (TensorProduct.lid A B).symm := by
      ext x; simp
    rw [this]
    exact h1.comp (TensorProduct.lid A B).symm.injective
  exact isReduced_of_injective _ hinj

theorem isSeparableOver_of_etale_mvPolynomial {l : ℕ} {T : Type u} [CommRing T] [Nontrivial T]
    [IsNoetherianRing T] [Algebra R T] [Algebra (MvPolynomial (Fin l) R) T]
    [IsScalarTower R (MvPolynomial (Fin l) R) T] [Algebra.Etale (MvPolynomial (Fin l) R) T] :
    IsSeparableOver R T ∧ (IsReduced T → ∀ Q ∈ minimalPrimes T,
      Function.Injective (algebraMap R (T ⧸ Q)) → IsSeparableOver R (T ⧸ Q)) := by
  have hsep : IsSeparableOver R T := by
    haveI : Module.Flat (MvPolynomial (Fin l) R) T := inferInstance
    haveI : Module.Flat R T := Module.Flat.trans R (MvPolynomial (Fin l) R) T
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun K' _ _ _ => ?_⟩
    · by_contra ha0
      have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T)
        (mem_nonZeroDivisors_of_ne_zero ha0)
      apply one_ne_zero (α := T)
      apply hreg
      simp [Algebra.smul_def, ha]
    · letI : Algebra R K' :=
        ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
      haveI : IsDomain (MvPolynomial (Fin l) R ⊗[R] K') := by
        let e : MvPolynomial (Fin l) R ⊗[R] K' ≃+* MvPolynomial (Fin l) K' :=
          (Algebra.TensorProduct.comm R (MvPolynomial (Fin l) R) K').toRingEquiv.trans
            (MvPolynomial.algebraTensorAlgEquiv R K').toRingEquiv
        exact e.toMulEquiv.isDomain
      haveI : IsReduced ((MvPolynomial (Fin l) R ⊗[R] K') ⊗[MvPolynomial (Fin l) R] T) :=
        isReduced_of_etale_of_isDomain (A := MvPolynomial (Fin l) R ⊗[R] K')
      let e2 : (MvPolynomial (Fin l) R ⊗[R] K') ⊗[MvPolynomial (Fin l) R] T ≃ₐ[MvPolynomial (Fin l) R]
          T ⊗[R] K' :=
        (Algebra.TensorProduct.comm (MvPolynomial (Fin l) R) _ T).trans
          (Algebra.TensorProduct.cancelBaseChange R (MvPolynomial (Fin l) R) (MvPolynomial (Fin l) R) T K')
      exact isReduced_of_injective e2.symm e2.symm.injective
  exact ⟨hsep, fun _ Q hQ hinj => isSeparableOver_quotient_of_mem_minimalPrimes R hQ hinj hsep⟩

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
