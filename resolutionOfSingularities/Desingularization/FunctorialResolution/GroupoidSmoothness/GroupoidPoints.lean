import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

section

variable {R : Type u} [CommRing R] [IsDomain R]

theorem isSeparableHom_algebraMap {D : Type u} [CommRing D] [Algebra R D] (h : IsSeparableOver R D) :
    IsSeparableHom (algebraMap R D) := by
  unfold IsSeparableHom
  rwa [show (algebraMap R D).toAlgebra = ‹Algebra R D› from Algebra.algebra_ext _ _ fun _ => rfl]

private theorem isSeparableOver_of_algHom_injective {A B : Type u} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (hinj : Function.Injective (algebraMap R A))
    (h : IsSeparableOver R B) : IsSeparableOver R A := by
  refine ⟨hinj, fun K' _ _ _ => ?_⟩
  letI : Algebra R K' := ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
  haveI : IsScalarTower R (FractionRing R) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Flat R (FractionRing R) := IsLocalization.flat _ (nonZeroDivisors R)
  haveI : Module.Flat R K' := Module.Flat.trans R (FractionRing R) K'
  haveI : IsReduced (B ⊗[R] K') := h.2 K'
  have hi : Function.Injective (Algebra.TensorProduct.map f (AlgHom.id R K')) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := K') f.toLinearMap hf
  exact isReduced_of_injective _ hi

theorem isSeparableHom_of_comp {A B : Type u} [CommRing A] [CommRing B] (φ : R →+* A) (ψ : A →+* B)
    (hψ : Function.Injective ψ) (χ : R →+* B) (hχ : ψ.comp φ = χ) (h : IsSeparableHom χ) : IsSeparableHom φ := by
  letI := φ.toAlgebra
  letI := χ.toAlgebra
  let f : A →ₐ[R] B :=
    { ψ with
      commutes' := fun a => by
        simp only [RingHom.algebraMap_toAlgebra, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe,
          MonoidHom.toOneHom_coe, MonoidHom.coe_coe, ← hχ, RingHom.comp_apply] }
  unfold IsSeparableHom at h ⊢
  refine isSeparableOver_of_algHom_injective f hψ (fun a b hab => h.1 ?_) h
  change χ a = χ b
  rw [← hχ, RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg ψ hab

theorem isSeparableHom_id : IsSeparableHom (RingHom.id R) := by
  unfold IsSeparableHom
  rw [show (RingHom.id R).toAlgebra = Algebra.id R from Algebra.algebra_ext _ _ fun _ => rfl]
  refine ⟨fun a b h => h, fun K' _ _ _ => ?_⟩
  letI : Algebra R K' := ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
  exact isReduced_of_injective (Algebra.TensorProduct.lid R K') (Algebra.TensorProduct.lid R K').injective

theorem isSeparableOver_laurentPolynomial : IsSeparableOver R (LaurentPolynomial R) := by
  refine ⟨fun a b h => ?_, fun K' _ _ _ => ?_⟩
  · rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Function.comp_apply] at h
    simp only [Algebra.algebraMap_self_apply] at h
    rcases AddMonoidAlgebra.single_inj.mp h with h' | h'
    · exact h'.2
    · rw [h'.1, h'.2]
  · letI : Algebra R K' := ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
    let e : LaurentPolynomial R ⊗[R] K' ≃+* AddMonoidAlgebra K' ℤ :=
      (Algebra.TensorProduct.comm R (LaurentPolynomial R) K').toRingEquiv.trans
        (AddMonoidAlgebra.scalarTensorEquiv R K').toRingEquiv
    haveI : IsDomain (AddMonoidAlgebra K' ℤ) := inferInstance
    exact isReduced_of_injective e e.injective

end

section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ}

def mkGroupoidPoint {D : Type u} [CommRing D] (g : R →+* D) (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) :
    FrameGroupoidRing k R r →+* D :=
  IsLocalization.Away.lift (genericMatrixPolynomial k R r).det
    (g := MvPolynomial.eval₂Hom (g.comp (Algebra.TensorProduct.lmul' k : R ⊗[k] R →ₐ[k] R).toRingHom)
      (fun p => M p.1 p.2)) (by
      rw [RingHom.map_det]
      convert hM
      ext i j
      simp [genericMatrixPolynomial])

private theorem mkGroupoidPoint_algebraMap {D : Type u} [CommRing D] (g : R →+* D)
    (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) (p : MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) :
    mkGroupoidPoint (k := k) g M hM (algebraMap _ (FrameGroupoidRing k R r) p) =
      MvPolynomial.eval₂Hom (g.comp (Algebra.TensorProduct.lmul' k : R ⊗[k] R →ₐ[k] R).toRingHom)
        (fun p => M p.1 p.2) p :=
  IsLocalization.lift_eq _ _

theorem source_mkGroupoidPoint {D : Type u} [CommRing D] (g : R →+* D) (M : Matrix (Fin r) (Fin r) D)
    (hM : IsUnit M.det) : pointSource (mkGroupoidPoint (k := k) g M hM) = g := by
  ext a
  simp [pointSource, sourceMap, mkGroupoidPoint, IsLocalization.Away.lift, IsLocalization.lift_eq]

theorem target_mkGroupoidPoint {D : Type u} [CommRing D] (g : R →+* D) (M : Matrix (Fin r) (Fin r) D)
    (hM : IsUnit M.det) : pointTarget (mkGroupoidPoint (k := k) g M hM) = g := by
  ext a
  simp [pointTarget, targetMap, mkGroupoidPoint, IsLocalization.Away.lift, IsLocalization.lift_eq]

theorem frameMatrix_mkGroupoidPoint {D : Type u} [CommRing D] (g : R →+* D) (M : Matrix (Fin r) (Fin r) D)
    (hM : IsUnit M.det) : pointMatrix (mkGroupoidPoint (k := k) g M hM) = M := by
  ext i j
  simp only [pointMatrix, genericMatrix, Matrix.map_apply]
  rw [mkGroupoidPoint_algebraMap]
  simp [genericMatrixPolynomial]

theorem groupoidPoint_hom_ext {D : Type u} [CommRing D] {y z : FrameGroupoidRing k R r →+* D} (hs : pointSource y = pointSource z)
    (ht : pointTarget y = pointTarget z) (hm : pointMatrix y = pointMatrix z) : y = z := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (genericMatrixPolynomial k R r).det) ?_
  apply MvPolynomial.ringHom_ext
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h1 := RingHom.congr_fun hs a
      have h2 := RingHom.congr_fun ht b
      simp only [pointSource, pointTarget, sourceMap, targetMap, RingHom.comp_apply] at h1 h2
      have e : a ⊗ₜ[k] b = Algebra.TensorProduct.includeLeftRingHom a *
          Algebra.TensorProduct.includeRight.toRingHom b := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [RingHom.comp_apply, RingHom.comp_apply, e]
      simp only [map_mul]
      rw [h1, h2]
    | add s t hs' ht' =>
      simp only [RingHom.comp_apply, map_add] at hs' ht' ⊢
      rw [hs', ht']
  · intro p
    have := congrFun (congrFun hm p.1) p.2
    simpa [pointMatrix, genericMatrix, genericMatrixPolynomial] using this

end

variable (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] (r : ℕ)

theorem le_closureIdeal (I : Ideal (FrameGroupoidRing k R r)) : I ≤ separablePart k R r I := by
  unfold separablePart
  exact le_sInf fun P hP => by
    simp only [separableComponents, Set.mem_ofPred_eq] at hP
    exact hP.2.1

variable {k R r}

theorem ker_mem_separableGenericPoints {I : Ideal (FrameGroupoidRing k R r)} {D : Type u} [CommRing D] [IsDomain D]
    (y : FrameGroupoidRing k R r →+* D) (hI : IsPointOf I y) (hs : IsSeparableHom (pointSource y)) (ht : IsSeparableHom (pointTarget y)) :
    RingHom.ker y ∈ separableComponents k R r I := by
  simp only [separableComponents, Set.mem_ofPred_eq]
  refine ⟨RingHom.ker_isPrime y, hI, ?_, ?_⟩
  · refine isSeparableHom_of_comp _ (RingHom.kerLift y) (RingHom.kerLift_injective y) _ ?_ hs
    ext a
    simp [pointSource]
  · refine isSeparableHom_of_comp _ (RingHom.kerLift y) (RingHom.kerLift_injective y) _ ?_ ht
    ext a
    simp [pointTarget]

theorem isNilpotent_of_mem_closureIdeal (I : Ideal (FrameGroupoidRing k R r)) (D : Type u) [CommRing D]
    (x : FrameGroupoidRing k R r →+* D) (hx : IsPointOf I x)
    (hQ : ∀ Q ∈ minimalPrimes D, IsSeparableHom ((Ideal.Quotient.mk Q).comp (pointSource x)) ∧
      IsSeparableHom ((Ideal.Quotient.mk Q).comp (pointTarget x))) :
    ∀ a ∈ separablePart k R r I, IsNilpotent (x a) := by
  intro a ha
  have key : x a ∈ sInf (minimalPrimes D) := by
    refine Submodule.mem_sInf.mpr fun (Q : Ideal D) hQm => ?_
    haveI : Ideal.IsPrime Q := hQm.1.1
    have hpt : IsPointOf I ((Ideal.Quotient.mk Q).comp x) := fun b hb => by
      have : x b = 0 := (show I ≤ RingHom.ker x from hx) hb
      simp [RingHom.mem_ker, this]
    have hmem := ker_mem_separableGenericPoints ((Ideal.Quotient.mk Q).comp x) hpt (hQ Q hQm).1 (hQ Q hQm).2
    have h2 := sInf_le hmem ha
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  rw [minimalPrimes, Ideal.sInf_minimalPrimes] at key
  exact mem_nilradical.mp key

theorem closure_criterion : SeparablePointsCriterion.{u} := by
  unfold SeparablePointsCriterion
  intro k R _ _ _ _ r I D _ _ _ x hx hQ a ha
  exact (isNilpotent_of_mem_closureIdeal I D x hx hQ a ha).eq_zero

private theorem pointSource_comp_eq {D E : Type u} [CommRing D] [CommRing E] (g : D →+* E)
    (y : FrameGroupoidRing k R r →+* D) : pointSource (g.comp y) = g.comp (pointSource y) := rfl

private theorem pointTarget_comp_eq {D E : Type u} [CommRing D] [CommRing E] (g : D →+* E)
    (y : FrameGroupoidRing k R r →+* D) : pointTarget (g.comp y) = g.comp (pointTarget y) := rfl

private theorem pointMatrix_comp_eq {D E : Type u} [CommRing D] [CommRing E] (g : D →+* E)
    (y : FrameGroupoidRing k R r →+* D) : pointMatrix (g.comp y) = (pointMatrix y).map g := rfl

theorem isGroupoidPoint_closureIdeal_of_identity {I : Ideal (FrameGroupoidRing k R r)} (hG : IsSubgroupoidAway k R r 1 I) {D : Type u}
    [CommRing D]
    (x : FrameGroupoidRing k R r →+* D) (hst : pointSource x = pointTarget x) (hm : pointMatrix x = 1) : IsPointOf (separablePart k R r I) x := by
  have hM1 : IsUnit (1 : Matrix (Fin r) (Fin r) R).det := by simp
  have e0pt : IsPointOf I (mkGroupoidPoint (k := k) (RingHom.id R) 1 hM1) :=
    hG.1 R _ (by simp [source_mkGroupoidPoint])
      (by rw [source_mkGroupoidPoint, target_mkGroupoidPoint]) (frameMatrix_mkGroupoidPoint _ _ _)
  have hmem := ker_mem_separableGenericPoints _ e0pt
    (by rw [source_mkGroupoidPoint]; exact isSeparableHom_id)
    (by rw [target_mkGroupoidPoint]; exact isSeparableHom_id)
  have hx : x = (pointSource x).comp (mkGroupoidPoint (k := k) (RingHom.id R) 1 hM1) := by
    apply groupoidPoint_hom_ext
    · rw [pointSource_comp_eq, source_mkGroupoidPoint, RingHom.comp_id]
    · rw [pointTarget_comp_eq, target_mkGroupoidPoint, RingHom.comp_id, hst]
    · rw [pointMatrix_comp_eq, frameMatrix_mkGroupoidPoint, hm]
      exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  intro a ha
  rw [RingHom.mem_ker, hx, RingHom.comp_apply, RingHom.mem_ker.mp (sInf_le hmem ha), map_zero]

theorem closureIdeal_preserves_weights (e : Fin r → ℕ) {I : Ideal (FrameGroupoidRing k R r)} (hI : ContainsWeightedTorus k R r e I) :
    ContainsWeightedTorus k R r e (separablePart k R r I) := by
  unfold ContainsWeightedTorus at hI ⊢
  intro D _ u x hst hm
  let T₀ : (LaurentPolynomial R)ˣ := (LaurentPolynomial.isUnit_T (R := R) 1).unit
  let M₀ : Matrix (Fin r) (Fin r) (LaurentPolynomial R) := Matrix.diagonal fun i => (T₀ : LaurentPolynomial R) ^ e i
  have hM₀ : IsUnit M₀.det := by
    rw [Matrix.det_diagonal]
    simpa using (∏ i, T₀ ^ e i).isUnit
  have ht₀ : IsPointOf I (mkGroupoidPoint (k := k) (algebraMap R (LaurentPolynomial R)) M₀ hM₀) :=
    hI (LaurentPolynomial R) T₀ _ (by rw [source_mkGroupoidPoint, target_mkGroupoidPoint])
      (frameMatrix_mkGroupoidPoint _ _ _)
  have hsep : IsSeparableHom (algebraMap R (LaurentPolynomial R)) :=
    isSeparableHom_algebraMap isSeparableOver_laurentPolynomial
  have hmem := ker_mem_separableGenericPoints _ ht₀
    (by rw [source_mkGroupoidPoint]; exact hsep) (by rw [target_mkGroupoidPoint]; exact hsep)
  let φ : LaurentPolynomial R →+* D := AddMonoidAlgebra.liftNCRingHom (pointSource x)
    ((Units.coeHom D).comp (zpowersHom Dˣ u)) (fun _ _ => Commute.all _ _)
  have hφ : φ.comp (algebraMap R (LaurentPolynomial R)) = pointSource x := by
    ext a
    show φ (AddMonoidAlgebra.single 0 (algebraMap R R a)) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    simp
  have hx : x = φ.comp (mkGroupoidPoint (k := k) (algebraMap R (LaurentPolynomial R)) M₀ hM₀) := by
    apply groupoidPoint_hom_ext
    · rw [pointSource_comp_eq, source_mkGroupoidPoint, hφ]
    · rw [pointTarget_comp_eq, target_mkGroupoidPoint, hφ, hst]
    · rw [pointMatrix_comp_eq, frameMatrix_mkGroupoidPoint, hm, Matrix.diagonal_map (map_zero φ)]
      congr 1
      funext i
      rw [map_pow]
      congr 1
      change (u : D) = φ (AddMonoidAlgebra.single 1 1)
      rw [AddMonoidAlgebra.liftNCRingHom_single]
      simp
  intro a ha
  rw [RingHom.mem_ker, hx, RingHom.comp_apply, RingHom.mem_ker.mp (sInf_le hmem ha), map_zero]

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
