import Mathlib

noncomputable section

namespace LargeCharacteristic

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]

private lemma completionQuotient_mem_pow_iff (f : A →+* B) (hf : Function.Surjective f)
    (I : Ideal A) (n : ℕ) (c : A) :
    f c ∈ I.map f ^ n ↔ c ∈ I ^ n ⊔ RingHom.ker f := by
  rw [← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_of_surjective f hf,
    ← RingHom.ker_eq_comap_bot]

private lemma completionQuotient_mem_smul_top_iff (I J : Ideal A) (n : ℕ) (c : A) :
    (Ideal.Quotient.mk J c : A ⧸ J) ∈ (I ^ n • ⊤ : Submodule A (A ⧸ J)) ↔ c ∈ I ^ n ⊔ J := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq,
    Ideal.mem_quotient_iff_mem_sup]

private lemma completionQuotient_smul_eq_mul (I : Ideal A) (r x : AdicCompletion I A) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (AdicCompletion.smul I)) r x = r * x := by
  refine AdicCompletion.ext fun n => ?_
  simp only [AdicCompletion.smul_eval, AdicCompletion.val_mul]
  induction r.val n using Quotient.inductionOn' with | _ a => ?_
  induction x.val n using Quotient.inductionOn' with | _ b => ?_
  rfl

theorem completionQuotient_exists_ringEquiv [IsNoetherianRing A]
    (f : A →+* B) (hf : Function.Surjective f) (I : Ideal A) (K : Ideal B)
    (hK : I.map f = K) :
    ∃ e : (AdicCompletion I A ⧸ (RingHom.ker f).map (algebraMap A (AdicCompletion I A))) ≃+*
        AdicCompletion K B,
      ∀ x : A, e (Ideal.Quotient.mk _ (algebraMap A (AdicCompletion I A) x)) =
        algebraMap B (AdicCompletion K B) (f x) := by
  classical
  subst hK
  set J := RingHom.ker f with hJ
  have hle : ∀ n, I ^ n ≤ (I.map f ^ n).comap f := fun n => by
    rw [← Ideal.map_pow]; exact Ideal.le_comap_map
  let φ : (n : ℕ) → AdicCompletion I A →+* B ⧸ I.map f ^ n := fun n =>
    (Ideal.quotientMap _ f (hle n)).comp (evalₐ I n).toRingHom
  have hφ : ∀ n (r : AdicCauchySequence I A),
      φ n (mk I A r) = Ideal.Quotient.mk _ (f (r.val n)) := by
    intro n r
    simp [φ]
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow (I.map f) hmn).comp (φ n) = φ m := by
    intro m n hmn
    ext x
    induction x using AdicCompletion.induction_on with | h r => ?_
    simp only [RingHom.comp_apply, hφ]
    rw [Ideal.Quotient.factor_mk]
    have h := congrArg (Ideal.quotientMap _ f (hle m)) (AdicCompletion.Ideal.mk_eq_mk I hmn r)
    simpa using h
  let F := AdicCompletion.liftRingHom (I.map f) φ hcompat
  have hF : ∀ n (r : AdicCauchySequence I A),
      evalₐ (I.map f) n (F (mk I A r)) = Ideal.Quotient.mk _ (f (r.val n)) := by
    intro n r
    rw [evalₐ_liftRingHom, hφ]
  have hFalg : ∀ x : A, F (algebraMap A (AdicCompletion I A) x) =
      algebraMap B (AdicCompletion (I.map f) B) (f x) := by
    intro x
    refine ext_evalₐ fun n => ?_
    rw [evalₐ_liftRingHom]
    simp [φ, AdicCompletion.algebraMap_apply, evalₐ_of]

  have hmemK : ∀ n (c : A), (Ideal.Quotient.mk (I.map f ^ n) (f c) = 0 ↔ c ∈ I ^ n ⊔ J) := by
    intro n c
    rw [Ideal.Quotient.eq_zero_iff_mem, completionQuotient_mem_pow_iff f hf]
  let g : A →ₗ[A] A ⧸ J := Submodule.mkQ J
  have hmapzero : ∀ r : AdicCauchySequence I A,
      (map I g (mk I A r) = 0 ↔ ∀ n, r.val n ∈ I ^ n ⊔ J) := by
    intro r
    constructor
    · intro h n
      have h' := congrArg (fun z => z.val n) h
      have h'' : (Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule A (A ⧸ J)))
          (g (r.val n))) = 0 := h'
      rw [Submodule.Quotient.mk_eq_zero] at h''
      exact (completionQuotient_mem_smul_top_iff I J n _).mp h''
    · intro h
      refine AdicCompletion.ext fun n => ?_
      show (Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule A (A ⧸ J)))
          (g (r.val n))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact (completionQuotient_mem_smul_top_iff I J n _).mpr (h n)
  have hFzero : ∀ r : AdicCauchySequence I A, (F (mk I A r) = 0 ↔ ∀ n, r.val n ∈ I ^ n ⊔ J) := by
    intro r
    constructor
    · intro h n
      have h' := congrArg (evalₐ (I.map f) n) h
      rw [hF, _root_.map_zero] at h'
      exact (hmemK n _).mp h'
    · intro h
      refine ext_evalₐ fun n => ?_
      rw [hF, _root_.map_zero]
      exact (hmemK n _).mpr (h n)
  have hsurj : Function.Surjective F := by
    intro y
    induction y using AdicCompletion.induction_on with | h s => ?_
    choose a ha using fun n => hf (s.val n)
    have hcauchy : ∀ n, g (a n) ≡ g (a (n + 1)) [SMOD (I ^ n • ⊤ : Submodule A (A ⧸ J))] := by
      intro n
      rw [SModEq.sub_mem, ← map_sub]
      show Ideal.Quotient.mk J (a n - a (n + 1)) ∈ _
      rw [completionQuotient_mem_smul_top_iff, ← completionQuotient_mem_pow_iff f hf, map_sub,
        ha, ha]
      have h3 := s.property (Nat.le_succ n)
      rw [SModEq.sub_mem] at h3
      simpa [smul_eq_mul, Ideal.mul_top] using h3
    let z : AdicCauchySequence I (A ⧸ J) :=
      AdicCauchySequence.mk I (A ⧸ J) (fun n => g (a n)) hcauchy
    obtain ⟨x, hx⟩ := AdicCompletion.map_surjective I (Submodule.mkQ_surjective J) (mk I (A ⧸ J) z)
    induction x using AdicCompletion.induction_on with | h r => ?_
    refine ⟨mk I A r, ext_evalₐ fun n => ?_⟩
    rw [hF, evalₐ_mk, Ideal.Quotient.eq]
    have h4 := congrArg (fun w => w.val n) hx
    have h5 : (Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule A (A ⧸ J))) (g (r.val n))) =
        Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule A (A ⧸ J))) (g (a n)) := h4
    rw [Submodule.Quotient.eq, ← map_sub] at h5
    have h6 : r.val n - a n ∈ I ^ n ⊔ J := (completionQuotient_mem_smul_top_iff I J n _).mp h5
    rw [← completionQuotient_mem_pow_iff f hf, map_sub, ha] at h6
    exact h6
  have hker : RingHom.ker F = J.map (algebraMap A (AdicCompletion I A)) := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      induction x using AdicCompletion.induction_on with | h r => ?_
      have h0 : map I g (mk I A r) = 0 := (hmapzero r).mpr ((hFzero r).mp hx)
      have hex : Function.Exact (map I J.subtype) (map I g) :=
        AdicCompletion.map_exact (I := I) (f := J.subtype) (g := g) (Submodule.injective_subtype J)
          (LinearMap.exact_subtype_mkQ J) (Submodule.mkQ_surjective J)
      obtain ⟨z, hz⟩ := (hex (mk I A r)).mp h0
      rw [← hz]
      clear hz
      obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I J z
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c j =>
        rw [ofTensorProduct_tmul, LinearMap.map_smul, map_of]
        rw [completionQuotient_smul_eq_mul]
        refine Ideal.mul_mem_left _ _ ?_
        rw [Submodule.subtype_apply, show of I A (j : A) = algebraMap A (AdicCompletion I A) j by
          simp [AdicCompletion.algebraMap_apply]]
        exact Ideal.mem_map_of_mem _ j.2
      | add t1 t2 h1 h2 =>
        rw [map_add, map_add]
        exact add_mem h1 h2
    · rw [Ideal.map_le_iff_le_comap]
      intro j hj
      rw [Ideal.mem_comap, RingHom.mem_ker, hFalg, RingHom.mem_ker.mp hj, _root_.map_zero]
  refine ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj), ?_⟩
  intro x
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact hFalg x

end LargeCharacteristic

end
