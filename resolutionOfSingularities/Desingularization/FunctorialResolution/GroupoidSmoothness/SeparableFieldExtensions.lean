import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.KaehlerDifferentialRank
universe u

open scoped TensorProduct

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

theorem isReduced_tensor_finite_of_isSeparableOver {K L K' : Type u} [Field K] [CommRing L]
    [Algebra K L] [Field K'] [Algebra K K'] [FiniteDimensional K K'] (h : IsSeparableOver K L) :
    IsReduced (L ⊗[K] K') := by
  let e : FractionRing K ≃ₐ[K] K := FractionRing.algEquiv K K
  letI i2 : Algebra (FractionRing K) K' := ((algebraMap K K').comp e.toRingHom).toAlgebra
  haveI : IsScalarTower K (FractionRing K) K' := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, e]
  haveI : FiniteDimensional (FractionRing K) K' := Module.Finite.of_restrictScalars_finite K _ _
  have H := h.2 K'
  have heq : ((algebraMap (FractionRing K) K').comp (algebraMap K (FractionRing K))).toAlgebra =
      (inferInstance : Algebra K K') := Algebra.algebra_ext _ _ fun x => by
    simp [RingHom.algebraMap_toAlgebra, e]
  rw [heq] at H
  exact H

theorem linearIndepOn_pow_of_isSeparableOver {K L : Type u} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (h : IsSeparableOver K L) (s : Finset L)
    (hs : LinearIndepOn K id (s : Set L)) : LinearIndepOn K (· ^ p) (s : Set L) := by
  classical
  rw [LinearIndepOn, Fintype.linearIndependent_iff]
  intro g hg i
  have hr : ∀ j : ↥(s : Set L), ∃ r : AlgebraicClosure K, r ^ p = algebraMap K _ (g j) := fun j =>
    IsAlgClosed.exists_pow_nat_eq _ hp.out.pos
  choose r hr using hr
  let K' := IntermediateField.adjoin K (Set.range r)
  haveI : FiniteDimensional K K' :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let ρ : ↥(s : Set L) → K' := fun j => ⟨r j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
  have hli : LinearIndependent K' (fun j : ↥(s : Set L) => (1 : K') ⊗ₜ[K] (j : L)) :=
    Module.Flat.linearIndependent_one_tmul hs
  haveI : IsReduced (L ⊗[K] K') := isReduced_tensor_finite_of_isSeparableOver h
  haveI : IsReduced (K' ⊗[K] L) :=
    isReduced_of_injective (Algebra.TensorProduct.comm K K' L).toRingHom
      (Algebra.TensorProduct.comm K K' L).injective
  haveI : Nontrivial (K' ⊗[K] L) := ⟨⟨_, 0, hli.ne_zero i⟩⟩
  haveI : CharP (K' ⊗[K] L) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have hρ : ∀ j, ρ j ^ p = algebraMap K K' (g j) := fun j => Subtype.ext (by simp [ρ, hr])
  have hz : (∑ j, ρ j ⊗ₜ[K] (j : L)) ^ p = 0 := by
    rw [sum_pow_char]
    simp_rw [Algebra.TensorProduct.tmul_pow, hρ, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hg, TensorProduct.tmul_zero]
  have hz0 : ∑ j, ρ j • ((1 : K') ⊗ₜ[K] (j : L)) = 0 := by
    have := IsReduced.eq_zero _ ⟨p, hz⟩
    simpa [TensorProduct.smul_tmul'] using this
  have hi := Fintype.linearIndependent_iff.mp hli ρ hz0 i
  have hri : r i = 0 := congrArg Subtype.val hi
  have : algebraMap K (AlgebraicClosure K) (g i) = 0 := by
    rw [← hr i, hri, zero_pow hp.out.ne_zero]
  exact (map_eq_zero_iff _ (algebraMap K _).injective).mp this

theorem exists_separatingTranscendenceBasis_of_isSeparableOver {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra.EssFiniteType K L] (h : IsSeparableOver K L) :
    ∃ s : Finset L, IsTranscendenceBasis K ((↑) : s → L) ∧
      Algebra.IsSeparable (IntermediateField.adjoin K (s : Set L)) L := by
  obtain ⟨p, hchar⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · haveI : Fact p.Prime := ⟨hp⟩
    haveI : ExpChar K p := ExpChar.prime hp
    exact exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp
      (fun s hs => linearIndepOn_pow_of_isSeparableOver p h s hs)
  · haveI : CharZero K := CharP.charP_to_charZero K
    exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L

theorem formallySmooth_of_isSeparableOver {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra.EssFiniteType K L] (h : IsSeparableOver K L) : Algebra.FormallySmooth K L := by
  obtain ⟨s, hs, H⟩ := exists_separatingTranscendenceBasis_of_isSeparableOver h
  have : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L := by
    convert! H <;> simp
  exact .of_algebraicIndependent_of_isSeparable hs.1

theorem isReduced_tensor_of_isSeparable_of_isDomain {E L D : Type*} [Field E] [Field L]
    [Algebra E L] [Algebra.IsSeparable E L] [Algebra.EssFiniteType E L] [CommRing D] [IsDomain D]
    [Algebra E D] : IsReduced (D ⊗[E] L) := by
  haveI : Algebra.FormallyUnramified E L := Algebra.FormallyUnramified.of_isSeparable E L
  haveI : Algebra.FormallyUnramified (FractionRing D) (FractionRing D ⊗[E] L) := inferInstance
  haveI : Algebra.EssFiniteType (FractionRing D) (FractionRing D ⊗[E] L) := inferInstance
  haveI : IsReduced (FractionRing D ⊗[E] L) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing D) _
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := L)
    (IsScalarTower.toAlgHom E D (FractionRing D)).toLinearMap (IsFractionRing.injective D _)
  exact isReduced_of_injective
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom E D (FractionRing D)) (AlgHom.id E L)).toRingHom
    hinj

theorem isDomain_tensor_of_isFractionRing {K R E F : Type*} [Field K] [CommRing R] [IsDomain R]
    [Algebra K R] [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [CommRing F] [Nontrivial F] [Algebra K F] [hRF : IsDomain (R ⊗[K] F)] :
    IsDomain (E ⊗[K] F) := by
  letI : Algebra (R ⊗[K] F) (E ⊗[R] (R ⊗[K] F)) := Algebra.TensorProduct.rightAlgebra
  haveI hloc : IsLocalization (Algebra.algebraMapSubmonoid (R ⊗[K] F) (nonZeroDivisors R))
      (E ⊗[R] (R ⊗[K] F)) := IsLocalization.tensorRight _ _
  have hinjR : Function.Injective (algebraMap R (R ⊗[K] F)) :=
    Algebra.TensorProduct.includeLeft_injective (S := R) (algebraMap K F).injective
  have hle : Algebra.algebraMapSubmonoid (R ⊗[K] F) (nonZeroDivisors R) ≤
      nonZeroDivisors (R ⊗[K] F) := by
    rintro _ ⟨r, hr, rfl⟩
    apply mem_nonZeroDivisors_of_ne_zero
    rw [ne_eq, map_eq_zero_iff _ hinjR]
    exact nonZeroDivisors.ne_zero hr
  haveI : IsDomain (E ⊗[R] (R ⊗[K] F)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  let e := Algebra.TensorProduct.cancelBaseChange K R E E F
  exact Function.Injective.isDomain e.symm.toRingEquiv.toRingHom e.symm.injective

theorem isDomain_adjoin_tensor {K L F ι : Type*} [Field K] [Field L] [Algebra K L] {v : ι → L}
    (hv : AlgebraicIndependent K v) [CommRing F] [IsDomain F] [Algebra K F] :
    IsDomain (Algebra.adjoin K (Set.range v) ⊗[K] F) := by
  let e : Algebra.adjoin K (Set.range v) ⊗[K] F ≃+* MvPolynomial ι F :=
    ((Algebra.TensorProduct.congr hv.aevalEquiv.symm AlgEquiv.refl).trans
      (Algebra.TensorProduct.comm K _ F)).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv K F).toRingEquiv
  exact Function.Injective.isDomain e.toRingHom e.injective

theorem isReduced_tensor_of_isSeparableOver_of_isDomain {K L D : Type u} [Field K] [Field L]
    [Algebra K L] [Algebra.EssFiniteType K L] [CommRing D] [IsDomain D] [Algebra K D]
    (h : IsSeparableOver K L) : IsReduced (L ⊗[K] D) := by
  obtain ⟨s, hs, H⟩ := exists_separatingTranscendenceBasis_of_isSeparableOver h
  haveI : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L := by
    convert! H <;> simp
  haveI : IsDomain (Algebra.adjoin K (Set.range ((↑) : s → L)) ⊗[K] D) := isDomain_adjoin_tensor hs.1
  haveI : IsDomain (IntermediateField.adjoin K (Set.range ((↑) : s → L)) ⊗[K] D) := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    exact isDomain_tensor_of_isFractionRing (R := Algebra.adjoin K (Set.range ((↑) : s → L)))
  haveI : Algebra.EssFiniteType (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L :=
    Algebra.EssFiniteType.of_comp K _ L
  haveI : IsReduced ((IntermediateField.adjoin K (Set.range ((↑) : s → L)) ⊗[K] D) ⊗[
      IntermediateField.adjoin K (Set.range ((↑) : s → L))] L) := isReduced_tensor_of_isSeparable_of_isDomain
  let e := (Algebra.TensorProduct.cancelBaseChange K
      (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L L D).symm.toRingEquiv.trans
    (Algebra.TensorProduct.comm _ L _).toRingEquiv
  exact isReduced_of_injective e.toRingHom e.injective

theorem isReduced_tensor_of_isSeparableOver {K L F : Type u} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra K F] [Algebra.EssFiniteType K L] (h : IsSeparableOver K L) :
    IsReduced (L ⊗[K] F) := by
  exact isReduced_tensor_of_isSeparableOver_of_isDomain h

theorem isReduced_tensor_trans_finite {K L M K' : Type u} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] [Algebra.EssFiniteType L M]
    [Field K'] [Algebra K K'] [FiniteDimensional K K'] (hKL : IsSeparableOver K L)
    (hLM : IsSeparableOver L M) : IsReduced (M ⊗[K] K') := by
  classical
  haveI : IsReduced (L ⊗[K] K') := isReduced_tensor_finite_of_isSeparableOver hKL
  haveI : IsArtinianRing (L ⊗[K] K') := IsArtinianRing.of_finite L (L ⊗[K] K')
  haveI : Fintype (MaximalSpectrum (L ⊗[K] K')) := Fintype.ofFinite _
  let φ : (L ⊗[K] K') →ₐ[L] ((m : MaximalSpectrum (L ⊗[K] K')) → (L ⊗[K] K') ⧸ m.asIdeal) :=
    AlgHom.pi fun m => Ideal.Quotient.mkₐ L m.asIdeal
  have hφ : Function.Injective φ := by
    intro x y hxy
    apply (IsArtinianRing.equivPi (L ⊗[K] K')).injective
    funext m
    exact congrFun hxy m
  have hred : ∀ m : MaximalSpectrum (L ⊗[K] K'), IsReduced (M ⊗[L] ((L ⊗[K] K') ⧸ m.asIdeal)) :=
    fun m => by
      letI := Ideal.Quotient.field m.asIdeal
      exact isReduced_tensor_of_isSeparableOver hLM
  haveI : IsReduced ((m : MaximalSpectrum (L ⊗[K] K')) → M ⊗[L] ((L ⊗[K] K') ⧸ m.asIdeal)) :=
    ⟨fun x ⟨n, hx⟩ => funext fun m => (hred m).eq_zero _ ⟨n, by simpa using congrFun hx m⟩⟩
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id L M) φ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := M) φ.toLinearMap hφ
  let ψ := (Algebra.TensorProduct.piRight L L M
    (fun m : MaximalSpectrum (L ⊗[K] K') => (L ⊗[K] K') ⧸ m.asIdeal)).toRingHom.comp
      (Algebra.TensorProduct.map (AlgHom.id L M) φ).toRingHom
  haveI : IsReduced (M ⊗[L] (L ⊗[K] K')) :=
    isReduced_of_injective ψ ((Algebra.TensorProduct.piRight L L M
      (fun m : MaximalSpectrum (L ⊗[K] K') => (L ⊗[K] K') ⧸ m.asIdeal)).injective.comp hinj)
  let e := Algebra.TensorProduct.cancelBaseChange K L M M K'
  exact isReduced_of_injective e.symm.toRingEquiv.toRingHom e.symm.injective

theorem isSeparableOver_trans {K L M : Type u} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M] [Algebra.EssFiniteType L M]
    (hKL : IsSeparableOver K L) (hLM : IsSeparableOver L M) : IsSeparableOver K M := by
  refine ⟨(algebraMap K M).injective, fun K' _ _ _ => ?_⟩
  letI : Algebra K K' :=
    ((algebraMap (FractionRing K) K').comp (algebraMap K (FractionRing K))).toAlgebra
  haveI : IsScalarTower K (FractionRing K) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite K (FractionRing K) :=
    Module.Finite.equiv (FractionRing.algEquiv K K).symm.toLinearEquiv
  haveI : FiniteDimensional K K' := Module.Finite.trans (FractionRing K) K'
  exact isReduced_tensor_trans_finite hKL hLM

end Desingularization.FunctorialResolution.GroupoidSmoothness
