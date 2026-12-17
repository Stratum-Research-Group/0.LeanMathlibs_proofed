import Mathlib

noncomputable section

namespace Foliation.AllRanks.Global.Stages.EtaleBaseChange

open TensorProduct Polynomial

section Core

variable (N S L F : Type*) [CommRing N] [CommRing S] [Field L] [Field F]
  [Algebra N S] [Algebra N L] [Algebra S F] [Algebra N F] [Algebra L F]
  [IsScalarTower N S F] [IsScalarTower N L F]

def tensorMul : S ⊗[N] L →ₐ[S] F :=
  Algebra.TensorProduct.lift (Algebra.ofId S F) (IsScalarTower.toAlgHom N L F) (fun _ _ => Commute.all _ _)

def tensorMulSwap : L ⊗[N] S →ₐ[L] F :=
  Algebra.TensorProduct.lift (Algebra.ofId L F) (IsScalarTower.toAlgHom N S F) (fun _ _ => Commute.all _ _)

theorem tensorMul_tmul (s : S) (l : L) : tensorMul N S L F (s ⊗ₜ l) = algebraMap S F s * algebraMap L F l := by
  simp [tensorMul, Algebra.TensorProduct.lift_tmul]

theorem tensorMulSwap_tmul (l : L) (s : S) : tensorMulSwap N S L F (l ⊗ₜ s) = algebraMap L F l * algebraMap S F s := by
  simp [tensorMulSwap, Algebra.TensorProduct.lift_tmul]

theorem tensorMulSwap_comm_eq_tensorMul (x : S ⊗[N] L) : tensorMulSwap N S L F (Algebra.TensorProduct.comm N S L x) = tensorMul N S L F x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s l => rw [Algebra.TensorProduct.comm_tmul, tensorMulSwap_tmul, tensorMul_tmul, mul_comm]
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy, _root_.map_add]

theorem exists_idempotent_ker_tensorMulSwap_eq_span [Algebra.Etale N S] :
    ∃ e : L ⊗[N] S, IsIdempotentElem e ∧ RingHom.ker (tensorMulSwap N S L F) = Ideal.span {e} := by
  haveI : Module.Finite L (L ⊗[N] S) := Algebra.FormallyUnramified.finite_of_free L _
  haveI : IsArtinianRing (L ⊗[N] S) := IsArtinianRing.of_finite L _
  haveI : IsReduced (L ⊗[N] S) := Algebra.FormallyUnramified.isReduced_of_field L _
  haveI : IsSemisimpleRing (L ⊗[N] S) := IsArtinianRing.isSemisimpleRing_of_isReduced _
  exact IsSemisimpleRing.ideal_eq_span_idempotent _

theorem exists_idempotent_ker_tensorMul [Algebra.Etale N S] : ∃ e : S ⊗[N] L, IsIdempotentElem e ∧ tensorMul N S L F e = 0 ∧
    ∀ x, tensorMul N S L F x = 0 → x = x * e := by
  obtain ⟨e, he, hk⟩ := exists_idempotent_ker_tensorMulSwap_eq_span N S L F
  refine ⟨(Algebra.TensorProduct.comm N S L).symm e, ?_, ?_, ?_⟩
  · unfold IsIdempotentElem
    rw [← _root_.map_mul, he.eq]
  · rw [← tensorMulSwap_comm_eq_tensorMul, AlgEquiv.apply_symm_apply]
    have : e ∈ RingHom.ker (tensorMulSwap N S L F) := hk ▸ Ideal.subset_span rfl
    exact this
  · intro x hx
    have h1 : Algebra.TensorProduct.comm N S L x ∈ RingHom.ker (tensorMulSwap N S L F) := by
      rw [RingHom.mem_ker, tensorMulSwap_comm_eq_tensorMul]; exact hx
    rw [hk, Ideal.mem_span_singleton'] at h1
    obtain ⟨a, ha⟩ := h1
    apply (Algebra.TensorProduct.comm N S L).injective
    rw [_root_.map_mul, AlgEquiv.apply_symm_apply, ← ha, mul_assoc, he.eq]

theorem mem_range_tensorMul_iff_mem_range_tensorMulSwap (y : F) : y ∈ (tensorMul N S L F).range ↔ y ∈ (tensorMulSwap N S L F).range := by
  rw [AlgHom.mem_range, AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Algebra.TensorProduct.comm N S L x, tensorMulSwap_comm_eq_tensorMul N S L F x⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(Algebra.TensorProduct.comm N S L).symm x, ?_⟩
    rw [← tensorMulSwap_comm_eq_tensorMul, AlgEquiv.apply_symm_apply]

theorem inv_mem_range_tensorMul [Algebra.Etale N S] (y : F) (hy : y ∈ (tensorMul N S L F).range) :
    y⁻¹ ∈ (tensorMul N S L F).range := by
  rw [mem_range_tensorMul_iff_mem_range_tensorMulSwap] at hy ⊢
  haveI : Module.Finite L (L ⊗[N] S) := Algebra.FormallyUnramified.finite_of_free L _
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hy
  have hi : IsIntegral L (tensorMulSwap N S L F x) := (Algebra.IsIntegral.isIntegral x).map (tensorMulSwap N S L F)
  exact (tensorMulSwap N S L F).range.inv_mem_of_algebraic (x := ⟨tensorMulSwap N S L F x, x, rfl⟩) hi.isAlgebraic

theorem aeval_mul_idempotent_mul {R : Type*} [CommRing R] [Algebra S R] (p : S[X]) (z g : R)
    (hg : IsIdempotentElem g) : aeval (z * g) p * g = aeval z p * g := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_pow, mul_assoc, ← pow_succ, hg.pow_succ_eq]

end Core

section Sig

variable (N S L F Cc : Type*) [CommRing N] [CommRing S] [Field L] [Field F]
  [Algebra N S] [Algebra N L] [Algebra S F] [Algebra N F] [Algebra L F]
  [IsScalarTower N S F] [IsScalarTower N L F] [CommRing Cc] [Algebra N Cc]

def tensorMulOfEmbedding (j : Cc →ₐ[N] L) : Cc ⊗[N] S →ₐ[N] F :=
  Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom N L F).comp j) (IsScalarTower.toAlgHom N S F)
    (fun _ _ => Commute.all _ _)

def tensorMapOfEmbedding (j : Cc →ₐ[N] L) : Cc ⊗[N] S →ₐ[N] S ⊗[N] L :=
  (Algebra.TensorProduct.map (AlgHom.id N S) j).comp (Algebra.TensorProduct.comm N S Cc).symm.toAlgHom

theorem tensorMulOfEmbedding_tmul (j : Cc →ₐ[N] L) (c : Cc) (s : S) :
    tensorMulOfEmbedding N S L F Cc j (c ⊗ₜ s) = algebraMap L F (j c) * algebraMap S F s := by
  simp [tensorMulOfEmbedding, Algebra.TensorProduct.lift_tmul]

theorem tensorMulOfEmbedding_eq_tensorMul_tensorMapOfEmbedding (j : Cc →ₐ[N] L) (t : Cc ⊗[N] S) : tensorMulOfEmbedding N S L F Cc j t = tensorMul N S L F (tensorMapOfEmbedding N S L Cc j t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c s =>
    rw [tensorMulOfEmbedding_tmul]
    simp [tensorMapOfEmbedding, tensorMul_tmul, mul_comm]
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, _root_.map_add, hx, hy]

theorem tensorMapOfEmbedding_injective [Module.Flat N S] (j : Cc →ₐ[N] L) (hj : Function.Injective j) :
    Function.Injective (tensorMapOfEmbedding N S L Cc j) := by
  have h1 : Function.Injective (Algebra.TensorProduct.map (AlgHom.id N S) j) := by
    have heq : (Algebra.TensorProduct.map (AlgHom.id N S) j).toLinearMap = j.toLinearMap.lTensor S := by
      apply TensorProduct.ext'; intro s c; simp
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := S) j.toLinearMap hj
    rw [← heq] at this; exact this
  exact h1.comp (Algebra.TensorProduct.comm N S Cc).symm.injective

theorem tensorMapOfEmbedding_comm (j : Cc →ₐ[N] L) (w : S ⊗[N] Cc) :
    tensorMapOfEmbedding N S L Cc j (Algebra.TensorProduct.comm N S Cc w) = Algebra.TensorProduct.map (AlgHom.id N S) j w := by
  simp [tensorMapOfEmbedding]

theorem exists_preimage_tensorMapOfEmbedding_of_isIntegral [Algebra.Etale N S] (j : Cc →ₐ[N] L) (hj : Function.Injective j)
    (hjint : ∀ c, IsIntegral N (j c)) (hjr : ∀ l : L, IsIntegral N l → ∃ c, j c = l)
    (y : S ⊗[N] L) (hy : IsIntegral S y) :
    ∃ w : S ⊗[N] Cc, Algebra.TensorProduct.map (AlgHom.id N S) j w = y := by
  have heq : j.range = integralClosure N L := by
    ext l; constructor
    · rintro ⟨c, rfl⟩; exact hjint c
    · intro h; obtain ⟨c, hc⟩ := hjr l h; exact ⟨c, hc⟩
  let ψ : integralClosure N L →ₐ[N] Cc :=
    ((AlgEquiv.ofInjective j hj).symm.toAlgHom).comp (Subalgebra.equivOfEq _ _ heq.symm).toAlgHom
  have hψ : ∀ ic, j (ψ ic) = (ic : L) := fun ic => by
    have h2 := AlgEquiv.ofInjective_apply j hj ((AlgEquiv.ofInjective j hj).symm
      (Subalgebra.equivOfEq _ _ heq.symm ic))
    rw [AlgEquiv.apply_symm_apply] at h2
    show j ((AlgEquiv.ofInjective j hj).symm (Subalgebra.equivOfEq _ _ heq.symm ic)) = (ic : L)
    rw [← h2, Subalgebra.equivOfEq_apply]
  obtain ⟨t, ht⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := N) (S := S) (B := L)).2
    ⟨y, hy⟩
  have hty : Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure N L).val t = y :=
    congrArg Subtype.val ht
  have key : ∀ t' : S ⊗[N] integralClosure N L, Algebra.TensorProduct.map (AlgHom.id N S) j
      (Algebra.TensorProduct.map (AlgHom.id N S) ψ t') =
        Algebra.TensorProduct.map (AlgHom.id S S) (integralClosure N L).val t' := by
    intro t'
    induction t' using TensorProduct.induction_on with
    | zero => simp
    | tmul s ic => simp [hψ]
    | add x y' hx hy' => rw [_root_.map_add, _root_.map_add, _root_.map_add, hx, hy']
  exact ⟨Algebra.TensorProduct.map (AlgHom.id N S) ψ t, (key t).trans hty⟩

theorem mem_range_tensorMulOfEmbedding_of_isIntegral [Algebra.Etale N S] (j : Cc →ₐ[N] L) (hj : Function.Injective j)
    (hjint : ∀ c, IsIntegral N (j c)) (hjr : ∀ l : L, IsIntegral N l → ∃ c, j c = l)
    (x : F) (hx : x ∈ (tensorMul N S L F).range) (hi : IsIntegral S x) : x ∈ (tensorMulOfEmbedding N S L F Cc j).range := by
  obtain ⟨z, rfl⟩ := (AlgHom.mem_range _).1 hx
  obtain ⟨e, he, he0, hker⟩ := exists_idempotent_ker_tensorMul N S L F
  obtain ⟨p, hp, hpx⟩ := hi
  have hg : IsIdempotentElem (1 - e) := he.one_sub
  have hpz : aeval z p * (1 - e) = 0 := by
    have h0 : tensorMul N S L F (aeval z p) = 0 := by
      rw [← aeval_algHom_apply, aeval_def]; exact hpx
    have := hker _ h0
    rw [mul_sub, mul_one, ← this, sub_self]
  have hy : IsIntegral S (z * (1 - e)) := by
    refine ⟨X * p, monic_X.mul hp, ?_⟩
    rw [← aeval_def, aeval_mul, aeval_X, mul_assoc, mul_comm (1 - e), aeval_mul_idempotent_mul S p z (1 - e) hg, hpz, mul_zero]
  obtain ⟨w, hw⟩ := exists_preimage_tensorMapOfEmbedding_of_isIntegral N S L Cc j hj hjint hjr _ hy
  refine (AlgHom.mem_range _).2 ⟨Algebra.TensorProduct.comm N S Cc w, ?_⟩
  rw [tensorMulOfEmbedding_eq_tensorMul_tensorMapOfEmbedding, tensorMapOfEmbedding_comm, hw, _root_.map_mul, _root_.map_sub, _root_.map_one, he0, sub_zero, mul_one]

theorem exists_idempotent_ker_tensorMulOfEmbedding [Algebra.Etale N S] (j : Cc →ₐ[N] L) (hj : Function.Injective j)
    (hjint : ∀ c, IsIntegral N (j c)) (hjr : ∀ l : L, IsIntegral N l → ∃ c, j c = l) :
    ∃ f : Cc ⊗[N] S, IsIdempotentElem f ∧ tensorMulOfEmbedding N S L F Cc j f = 0 ∧
      ∀ t, tensorMulOfEmbedding N S L F Cc j t = 0 → t = t * f := by
  obtain ⟨e, he, he0, hker⟩ := exists_idempotent_ker_tensorMul N S L F
  have hei : IsIntegral S e := ⟨X * (X - C 1), monic_X.mul (monic_X_sub_C 1), by
    rw [← aeval_def, aeval_mul, aeval_X, _root_.map_sub, aeval_X, aeval_C, _root_.map_one, mul_sub, mul_one, he.eq, sub_self]⟩
  obtain ⟨w, hw⟩ := exists_preimage_tensorMapOfEmbedding_of_isIntegral N S L Cc j hj hjint hjr e hei
  have hinj := tensorMapOfEmbedding_injective N S L Cc j hj
  set f := Algebra.TensorProduct.comm N S Cc w with hf
  have hkf : tensorMapOfEmbedding N S L Cc j f = e := by rw [hf, tensorMapOfEmbedding_comm, hw]
  refine ⟨f, ?_, ?_, ?_⟩
  · apply hinj; rw [_root_.map_mul, hkf, he.eq]
  · rw [tensorMulOfEmbedding_eq_tensorMul_tensorMapOfEmbedding, hkf, he0]
  · intro t ht
    rw [tensorMulOfEmbedding_eq_tensorMul_tensorMapOfEmbedding] at ht
    apply hinj
    rw [_root_.map_mul, hkf]; exact hker _ ht

end Sig

theorem etale_of_surjective_of_ker_span_idempotent {R T D : Type*} [CommRing R] [CommRing T] [CommRing D] [Algebra R T]
    [Algebra T D] [Algebra R D] [IsScalarTower R T D] [Algebra.Etale R T]
    (hs : Function.Surjective (algebraMap T D)) (f : T) (hf : IsIdempotentElem f)
    (hk : RingHom.ker (algebraMap T D) = Ideal.span {f}) : Algebra.Etale R D := by
  haveI : Algebra.Etale T D :=
    { formallyEtale := by
        rw [Algebra.FormallyEtale.iff_of_surjective hs, hk]
        unfold IsIdempotentElem
        rw [Ideal.span_singleton_mul_span_singleton, hf.eq]
      finitePresentation := by
        refine Algebra.FinitePresentation.of_surjective (f := Algebra.ofId T D) hs ?_
        refine ⟨{f}, ?_⟩
        rw [Finset.coe_singleton]
        exact hk.symm }
  exact Algebra.Etale.comp (R := R) (A := T) (B := D)

end Foliation.AllRanks.Global.Stages.EtaleBaseChange
