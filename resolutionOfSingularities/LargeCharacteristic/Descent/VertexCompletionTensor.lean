import LargeCharacteristic.Descent.VertexReesMap

namespace LargeCharacteristic

open IsLocalRing Descent
open scoped TensorProduct

section Transfer

variable {A B : Type*} [CommRing A] [CommRing B]

private theorem vct_evalₐ_factorPow (o : Ideal A) {p q : ℕ} (hqp : q ≤ p)
    (x : AdicCompletion o A) :
    Ideal.Quotient.factorPow o hqp (AdicCompletion.evalₐ o p x) = AdicCompletion.evalₐ o q x := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective o A x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq]
  have hc := c.property hqp
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hc
  have := (o ^ q).neg_mem hc
  rwa [neg_sub] at this

private theorem vct_exists_rep (o : Ideal A) (x : AdicCompletion o A) (p : ℕ) :
    ∃ r : A, ∀ q, q ≤ p → AdicCompletion.evalₐ o q x = Ideal.Quotient.mk (o ^ q) r := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ o p x)
  refine ⟨r, fun q hq => ?_⟩
  rw [← vct_evalₐ_factorPow o hq, ← hr]
  rfl

private theorem vct_exists_rep_comp (g : A →+* B) (K : Ideal B)
    (hc : ∀ j, Function.Surjective ((Ideal.Quotient.mk (K ^ j)).comp g))
    (y : AdicCompletion K B) (p : ℕ) :
    ∃ r : A, ∀ q, q ≤ p → AdicCompletion.evalₐ K q y = Ideal.Quotient.mk (K ^ q) (g r) := by
  obtain ⟨s, hs⟩ := vct_exists_rep K y p
  obtain ⟨r, hr⟩ := hc p (Ideal.Quotient.mk (K ^ p) s)
  refine ⟨r, fun q hq => ?_⟩
  rw [hs q hq]
  rw [RingHom.comp_apply, Ideal.Quotient.eq] at hr
  rw [Ideal.Quotient.eq]
  have := (Ideal.pow_le_pow_right hq) hr
  have := (K ^ q).neg_mem this
  rwa [neg_sub] at this

private theorem vct_transfer (g : A →+* B) (o : Ideal A) (K : Ideal B)
    (ha : ∀ j, ∃ a, o ^ a ≤ (K ^ j).comap g)
    (hb : ∀ j, ∃ b, (K ^ b).comap g ≤ o ^ j)
    (hc : ∀ j, Function.Surjective ((Ideal.Quotient.mk (K ^ j)).comp g)) :
    ∃ Φ : AdicCompletion o A ≃+* AdicCompletion K B,
      ∀ a, Φ (AdicCompletion.of o A a) = AdicCompletion.of K B (g a) := by
  choose a ha using ha
  choose b hb using hb
  have hker : ∀ j, RingHom.ker ((Ideal.Quotient.mk (K ^ b j)).comp g) ≤ o ^ j := by
    intro j r hr
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hr
    exact hb j (Ideal.mem_comap.mpr hr)
  let φ : ∀ j, AdicCompletion o A →+* B ⧸ K ^ j := fun j =>
    (Ideal.quotientMap (K ^ j) g (ha j)).comp (AdicCompletion.evalₐ o (a j)).toRingHom
  let ψ : ∀ j, AdicCompletion K B →+* A ⧸ o ^ j := fun j =>
    (Ideal.Quotient.factor (hker j)).comp
      ((RingHom.quotientKerEquivOfSurjective (hc (b j))).symm.toRingHom.comp
        (AdicCompletion.evalₐ K (b j)).toRingHom)
  have hφ : ∀ j x r, (∀ q, q ≤ a j → AdicCompletion.evalₐ o q x = Ideal.Quotient.mk (o ^ q) r) →
      φ j x = Ideal.Quotient.mk (K ^ j) (g r) := by
    intro j x r hr
    change Ideal.quotientMap (K ^ j) g (ha j) (AdicCompletion.evalₐ o (a j) x) = _
    rw [hr (a j) le_rfl, Ideal.quotientMap_mk]
  have hψ : ∀ j y r, AdicCompletion.evalₐ K (b j) y = Ideal.Quotient.mk (K ^ b j) (g r) →
      ψ j y = Ideal.Quotient.mk (o ^ j) r := by
    intro j y r hr
    change Ideal.Quotient.factor (hker j)
      ((RingHom.quotientKerEquivOfSurjective (hc (b j))).symm
        (AdicCompletion.evalₐ K (b j) y)) = _
    rw [hr]
    have : Ideal.Quotient.mk (K ^ b j) (g r) = ((Ideal.Quotient.mk (K ^ b j)).comp g) r := rfl
    rw [this, RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.Quotient.factor_mk]
  have hφc : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow K hle).comp (φ n) = φ m := by
    intro m n hle
    ext x
    obtain ⟨r, hr⟩ := vct_exists_rep o x (max (a n) (a m))
    rw [RingHom.comp_apply, hφ n x r (fun q hq => hr q (le_max_of_le_left hq)),
      hφ m x r (fun q hq => hr q (le_max_of_le_right hq))]
    rfl
  have hψc : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow o hle).comp (ψ n) = ψ m := by
    intro m n hle
    ext y
    obtain ⟨r, hr⟩ := vct_exists_rep_comp g K hc y (max (b n) (b m))
    rw [RingHom.comp_apply, hψ n y r (hr _ (le_max_left _ _)),
      hψ m y r (hr _ (le_max_right _ _))]
    rfl
  let Φ := AdicCompletion.liftRingHom K φ hφc
  let Ψ := AdicCompletion.liftRingHom o ψ hψc
  have h1 : ∀ x, Ψ (Φ x) = x := by
    intro x
    refine AdicCompletion.ext_evalₐ fun j => ?_
    obtain ⟨r, hr⟩ := vct_exists_rep o x (max j (a (b j)))
    have e1 : AdicCompletion.evalₐ K (b j) (Φ x) = Ideal.Quotient.mk (K ^ b j) (g r) := by
      rw [AdicCompletion.evalₐ_liftRingHom]
      exact hφ (b j) x r (fun q hq => hr q (le_max_of_le_right hq))
    rw [AdicCompletion.evalₐ_liftRingHom, hψ j _ r e1, hr j (le_max_left _ _)]
  have h2 : ∀ y, Φ (Ψ y) = y := by
    intro y
    refine AdicCompletion.ext_evalₐ fun j => ?_
    obtain ⟨r, hr⟩ := vct_exists_rep_comp g K hc y (max j (b (a j)))
    have e1 : ∀ q, q ≤ a j → AdicCompletion.evalₐ o q (Ψ y) = Ideal.Quotient.mk (o ^ q) r := by
      intro q hq
      rw [← vct_evalₐ_factorPow o hq, AdicCompletion.evalₐ_liftRingHom,
        hψ (a j) y r (hr _ (le_max_right _ _))]
      rfl
    rw [AdicCompletion.evalₐ_liftRingHom, hφ j _ r e1, hr j (le_max_left _ _)]
  refine ⟨{ Φ with
    invFun := Ψ
    left_inv := h1
    right_inv := h2 }, fun x => ?_⟩
  change Φ (AdicCompletion.of o A x) = _
  refine AdicCompletion.ext_evalₐ fun j => ?_
  rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_of]
  refine hφ j _ x fun q _ => ?_
  rw [AdicCompletion.evalₐ_of]

end Transfer

section Loc

variable {A : Type*} [CommRing A]

private theorem vct_localization (o : Ideal A) [o.IsPrime] (hmax : o.IsMaximal) :
    ∃ Φ : AdicCompletion o A ≃+* AdicCompletion (maximalIdeal (Localization.AtPrime o))
        (Localization.AtPrime o),
      ∀ a, Φ (AdicCompletion.of o A a) =
        AdicCompletion.of _ _ (algebraMap A (Localization.AtPrime o) a) := by
  have := hmax
  have hK : o.map (algebraMap A (Localization.AtPrime o)) =
      maximalIdeal (Localization.AtPrime o) := Localization.AtPrime.map_eq_maximalIdeal
  have hKj : ∀ j, maximalIdeal (Localization.AtPrime o) ^ j =
      (o ^ j).map (algebraMap A (Localization.AtPrime o)) := by
    intro j
    rw [Ideal.map_pow, hK]
  refine vct_transfer (algebraMap A (Localization.AtPrime o)) o _ (fun j => ⟨j, ?_⟩)
    (fun j => ⟨j, ?_⟩) (fun j => ?_)
  · rw [hKj, ← Ideal.map_le_iff_le_comap]
  · intro a ha
    rw [Ideal.mem_comap, hKj, IsLocalization.mem_map_algebraMap_iff o.primeCompl] at ha
    obtain ⟨⟨⟨z, hz⟩, ⟨s, hs⟩⟩, h⟩ := ha
    dsimp only at h
    rw [← map_mul, IsLocalization.eq_iff_exists o.primeCompl] at h
    obtain ⟨⟨c, hc⟩, h⟩ := h
    dsimp only at h
    have hcs : c * s ∉ o := fun hm => (Ideal.IsPrime.mem_or_mem inferInstance hm).elim hc hs
    obtain ⟨y, i, hi, hyi⟩ := Ideal.IsMaximal.exists_inv_pow o hcs j
    have e1 : a = y * (c * z) + i * a := by
      calc a = (y * (c * s) + i) * a := by rw [hyi, one_mul]
        _ = y * (c * (a * s)) + i * a := by ring
        _ = y * (c * z) + i * a := by rw [h]
    rw [e1]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hz))
      (Ideal.mul_mem_right _ _ hi)
  · intro w
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective o.primeCompl w
    dsimp only
    obtain ⟨y, i, hi, hyi⟩ := Ideal.IsMaximal.exists_inv_pow o hs j
    refine ⟨a * y, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, hKj]
    have e1 : algebraMap A (Localization.AtPrime o) (a * y) -
        IsLocalization.mk' (Localization.AtPrime o) a (⟨s, hs⟩ : o.primeCompl) =
        -(algebraMap A (Localization.AtPrime o) (a * i) *
          IsLocalization.mk' (Localization.AtPrime o) (1 : A) (⟨s, hs⟩ : o.primeCompl)) := by
      have hspec := IsLocalization.mk'_spec (Localization.AtPrime o) (1 : A)
        (⟨s, hs⟩ : o.primeCompl)
      rw [map_one] at hspec
      rw [IsLocalization.mk'_eq_mul_mk'_one (S := Localization.AtPrime o) a]
      have hi' : i = 1 - y * s := by rw [← hyi]; ring
      rw [hi']
      simp only [map_mul, map_sub, map_one]
      dsimp only at hspec
      linear_combination (-algebraMap A (Localization.AtPrime o) a *
        algebraMap A (Localization.AtPrime o) y) * hspec
    rw [e1]
    exact neg_mem (Ideal.mul_mem_right _ _
      (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ hi)))

end Loc

section Tensor

universe u

variable {R : Type u} [CommRing R]

private theorem vct_isAdicComplete_of_equiv {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) (f : M ≃ₗ[R] N) [IsAdicComplete I M] :
    IsAdicComplete I N := by
  rw [← AdicCompletion.of_bijective_iff]
  have hM : Function.Bijective (AdicCompletion.of I M) :=
    AdicCompletion.of_bijective_iff.mpr inferInstance
  have h : ⇑(AdicCompletion.of I N) =
      ⇑(AdicCompletion.congr I f) ∘ ⇑(AdicCompletion.of I M) ∘ ⇑f.symm := by
    funext y
    simp [AdicCompletion.map_of]
  rw [h]
  exact (AdicCompletion.congr I f).bijective.comp (hM.comp f.symm.bijective)

private theorem vct_sub_mem (I : Ideal R) (hfg : I.FG) (j : ℕ) (v : AdicCompletion I R) :
    ∃ r : R, v - algebraMap R (AdicCompletion I R) r ∈
      (I ^ j).map (algebraMap R (AdicCompletion I R)) := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I j v)
  refine ⟨r, ?_⟩
  have h0 : AdicCompletion.evalₐ I j (v - algebraMap R (AdicCompletion I R) r) = 0 := by
    rw [map_sub, ← hr, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, AdicCompletion.evalₐ_of, sub_self]
  have h1 : AdicCompletion.eval I R j (v - algebraMap R (AdicCompletion I R) r) = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval I _ (le_of_eq (Ideal.mul_top _).symm), h0, map_zero]
  have h2 : v - algebraMap R (AdicCompletion I R) r ∈
      (I ^ j • ⊤ : Submodule R (AdicCompletion I R)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker]
    exact h1
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at h2
  exact h2

variable {E : Type u} [CommRing E] [Algebra R E]

private theorem vct_tensor [IsNoetherianRing R] [Module.Finite R E] (I : Ideal R) :
    ∃ Φ : AdicCompletion I R ⊗[R] E ≃+* AdicCompletion (I.map (algebraMap R E)) E,
      ∀ e, Φ ((1 : AdicCompletion I R) ⊗ₜ[R] e) = AdicCompletion.of _ E e := by
  let ω : (AdicCompletion I R ⊗[R] E) ≃ₗ[R] AdicCompletion I E :=
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I E).restrictScalars R
  have hfg : I.FG := (isNoetherian_def.mp inferInstance) I
  have : IsAdicComplete I (AdicCompletion I E) := AdicCompletion.isAdicComplete (I := I) (M := E) hfg
  have hT1 : IsAdicComplete I (AdicCompletion I R ⊗[R] E) := vct_isAdicComplete_of_equiv I ω.symm
  have hT : IsAdicComplete (I.map (algebraMap R (AdicCompletion I R ⊗[R] E)))
      (AdicCompletion I R ⊗[R] E) := (IsAdicComplete.map_algebraMap_iff I _).mpr hT1
  let g : E →+* AdicCompletion I R ⊗[R] E :=
    (Algebra.TensorProduct.includeRight : E →ₐ[R] AdicCompletion I R ⊗[R] E).toRingHom
  have hgalg : g.comp (algebraMap R E) = algebraMap R (AdicCompletion I R ⊗[R] E) :=
    (Algebra.TensorProduct.includeRight : E →ₐ[R] AdicCompletion I R ⊗[R] E).comp_algebraMap
  have hmapj : ∀ j, ((I.map (algebraMap R E)) ^ j).map g =
      (I.map (algebraMap R (AdicCompletion I R ⊗[R] E))) ^ j := by
    intro j
    rw [Ideal.map_pow, Ideal.map_map, hgalg]
  have hKj : ∀ j, (I.map (algebraMap R (AdicCompletion I R ⊗[R] E))) ^ j =
      (I ^ j).map (algebraMap R (AdicCompletion I R ⊗[R] E)) := fun j => (Ideal.map_pow _ _ _).symm
  have ha : ∀ j, (I.map (algebraMap R E)) ^ j ≤
      ((I.map (algebraMap R (AdicCompletion I R ⊗[R] E))) ^ j).comap g := by
    intro j
    exact Ideal.map_le_iff_le_comap.mp (hmapj j).le
  have hb : ∀ j, ((I.map (algebraMap R (AdicCompletion I R ⊗[R] E))) ^ j).comap g ≤
      (I.map (algebraMap R E)) ^ j := by
    intro j e he
    rw [Ideal.mem_comap, hKj] at he
    have h1 : g e ∈ (I ^ j • ⊤ : Submodule R (AdicCompletion I R ⊗[R] E)) := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      exact he
    have h2 : ω (g e) ∈ (I ^ j • ⊤ : Submodule R (AdicCompletion I E)) := by
      have := Submodule.mem_map_of_mem (f := ω.toLinearMap) h1
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono (le_refl _) le_top this
    have h3 : ω (g e) = AdicCompletion.of I E e := by
      change AdicCompletion.ofTensorProduct I E ((1 : AdicCompletion I R) ⊗ₜ[R] e) = _
      rw [AdicCompletion.ofTensorProduct_tmul, one_smul]
    rw [h3, AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, AdicCompletion.eval_of,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map,
      Submodule.restrictScalars_mem, Ideal.map_pow] at h2
    exact h2
  have hc : ∀ j, Function.Surjective ((Ideal.Quotient.mk
      ((I.map (algebraMap R (AdicCompletion I R ⊗[R] E))) ^ j)).comp g) := by
    intro j t
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul v e =>
      obtain ⟨r, hr⟩ := vct_sub_mem I hfg j v
      refine ⟨r • e, ?_⟩
      rw [RingHom.comp_apply, Ideal.Quotient.eq]
      have e1 : g (r • e) - v ⊗ₜ[R] e = -(Algebra.TensorProduct.includeLeft (S := R)
          (v - algebraMap R (AdicCompletion I R) r) * ((1 : AdicCompletion I R) ⊗ₜ[R] e)) := by
        change (1 : AdicCompletion I R) ⊗ₜ[R] (r • e) - v ⊗ₜ[R] e = _
        rw [show (1 : AdicCompletion I R) ⊗ₜ[R] (r • e) =
            (algebraMap R (AdicCompletion I R) r) ⊗ₜ[R] e by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul],
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, TensorProduct.sub_tmul]
        abel
      rw [e1, hKj]
      refine neg_mem (Ideal.mul_mem_right _ _ ?_)
      have := Ideal.mem_map_of_mem (Algebra.TensorProduct.includeLeft (S := R) :
        AdicCompletion I R →ₐ[R] AdicCompletion I R ⊗[R] E).toRingHom hr
      have hcomp : (Algebra.TensorProduct.includeLeft (S := R) :
          AdicCompletion I R →ₐ[R] AdicCompletion I R ⊗[R] E).toRingHom.comp
            (algebraMap R (AdicCompletion I R)) = algebraMap R (AdicCompletion I R ⊗[R] E) :=
        RingHom.ext fun x => (Algebra.TensorProduct.includeLeft (S := R) :
          AdicCompletion I R →ₐ[R] AdicCompletion I R ⊗[R] E).commutes x
      rw [Ideal.map_map, hcomp] at this
      exact this
    | add a b ha hb =>
      obtain ⟨e1, h1⟩ := ha
      obtain ⟨e2, h2⟩ := hb
      exact ⟨e1 + e2, by rw [map_add, h1, h2, map_add]⟩
  obtain ⟨Φ, hΦ⟩ := vct_transfer g (I.map (algebraMap R E))
    (I.map (algebraMap R (AdicCompletion I R ⊗[R] E))) (fun j => ⟨j, ha j⟩) (fun j => ⟨j, hb j⟩) hc
  refine ⟨(AdicCompletion.ofAlgEquiv
    (I.map (algebraMap R (AdicCompletion I R ⊗[R] E)))).toRingEquiv.trans Φ.symm, fun e => ?_⟩
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hΦ]
  exact AdicCompletion.ofAlgEquiv_apply _ _

end Tensor

section Vertex

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

private theorem vct_tau_pow_mul (a : O) (k : ℕ) :
    (Laurent.tau 0 : Laurent O 1) ^ k * Laurent.monomial (fun _ => -(k : ℤ)) a =
      algebraMap O (Laurent O 1) a := by
  simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  funext i
  fin_cases i
  simp

private theorem vct_algebraMap_x (i : Fin m) :
    algebraMap O (vertexAlgebra x Y N n) (x i) = vertexT x Y N n ^ N * vertexX x Y N n i := by
  apply Subtype.ext
  exact (vct_tau_pow_mul (x i) N).symm

private theorem vct_algebraMap_Y (j : Fin e) :
    algebraMap O (vertexAlgebra x Y N n) (Y j) = vertexT x Y N n ^ n j * vertexY x Y N n j := by
  apply Subtype.ext
  exact (vct_tau_pow_mul (Y j) (n j)).symm

private theorem vct_exists_const (z : vertexAlgebra x Y N n) :
    ∃ c : O, z - algebraMap O (vertexAlgebra x Y N n) c ∈ vertexIdealO x Y u N n := by
  obtain ⟨z, hz⟩ := z
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    apply Ideal.subset_span
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
  | algebraMap r =>
    refine ⟨r, ?_⟩
    change algebraMap O (vertexAlgebra x Y N n) r - algebraMap O (vertexAlgebra x Y N n) r ∈ _
    rw [sub_self]
    exact zero_mem _
  | add a b ha hb iha ihb =>
    obtain ⟨c, hc⟩ := iha
    obtain ⟨d, hd⟩ := ihb
    refine ⟨c + d, ?_⟩
    change (⟨a, ha⟩ + ⟨b, hb⟩ : vertexAlgebra x Y N n) - _ ∈ _
    have h : (⟨a, ha⟩ + ⟨b, hb⟩ : vertexAlgebra x Y N n) -
        algebraMap O (vertexAlgebra x Y N n) (c + d) =
        (⟨a, ha⟩ - algebraMap O (vertexAlgebra x Y N n) c) +
          (⟨b, hb⟩ - algebraMap O (vertexAlgebra x Y N n) d) := by
      rw [map_add]; ring
    rw [h]
    exact add_mem hc hd
  | mul a b ha hb iha ihb =>
    obtain ⟨c, hc⟩ := iha
    obtain ⟨d, hd⟩ := ihb
    refine ⟨c * d, ?_⟩
    change (⟨a, ha⟩ * ⟨b, hb⟩ : vertexAlgebra x Y N n) - _ ∈ _
    have h : (⟨a, ha⟩ * ⟨b, hb⟩ : vertexAlgebra x Y N n) -
        algebraMap O (vertexAlgebra x Y N n) (c * d) =
        (⟨a, ha⟩ - algebraMap O (vertexAlgebra x Y N n) c) * ⟨b, hb⟩ +
          algebraMap O (vertexAlgebra x Y N n) c *
            (⟨b, hb⟩ - algebraMap O (vertexAlgebra x Y N n) d) := by
      rw [map_mul]; ring
    rw [h]
    exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hd)

private theorem vct_algebraMap_mem
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (c : O) (hc : c ∈ maximalIdeal O) :
    algebraMap O (vertexAlgebra x Y N n) c ∈ vertexIdealO x Y u N n := by
  rw [← hm] at hc
  induction hc using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨t, rfl⟩
    · rw [vct_algebraMap_x]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
    · rw [vct_algebraMap_Y]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
    · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨t, rfl⟩)))
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb

private theorem vct_isMaximal
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (hne : vertexIdealO x Y u N n ≠ ⊤) : (vertexIdealO x Y u N n).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => hne ((Ideal.eq_top_iff_one _).mpr h1), fun J z hoJ hz hzJ => ?_⟩
  obtain ⟨c, hc⟩ := vct_exists_const x Y u N n z
  have hcu : IsUnit c := by
    by_contra hcu
    refine hz ?_
    have := vct_algebraMap_mem x Y u N n hm c ((mem_maximalIdeal c).mpr hcu)
    have h2 := add_mem hc this
    rwa [sub_add_cancel] at h2
  obtain ⟨c', hc'⟩ := hcu.exists_right_inv
  have h1 : (1 : vertexAlgebra x Y N n) =
      algebraMap O (vertexAlgebra x Y N n) c' * z -
        algebraMap O (vertexAlgebra x Y N n) c' *
          (z - algebraMap O (vertexAlgebra x Y N n) c) := by
    rw [mul_sub, sub_sub_cancel, ← map_mul, mul_comm, hc', map_one]
  rw [h1]
  exact sub_mem (J.mul_mem_left _ hzJ) (J.mul_mem_left _ (hoJ hc))

namespace Descent

set_option maxHeartbeats 1000000 in

theorem vertexCompletionTensor_of
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (o : Ideal (vertexAlgebra x Y N n)) [o.IsPrime] (ho : o = vertexIdealO x Y u N n)
    [IsNoetherianRing (vertexAlgebra x Y N n)] :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    Module.Finite (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (vertexAlgebraE x Y N n) →
    (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n).map
        (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (vertexAlgebraE x Y N n)) ≤ vertexIdealE x Y u N n →
    (∃ k : ℕ, vertexIdealE x Y u N n ^ k ≤
      (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n).map
        (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (vertexAlgebraE x Y N n))) →
    ∃ Ψ : TensorProduct (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (AdicCompletion (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
          (weightedReesRing (ResidueField (Completion O)) (Fin f) n))
        (vertexAlgebraE x Y N n) ≃+* Completion (Localization.AtPrime o),
      ∀ z : vertexAlgebra x Y N n, Ψ (1 ⊗ₜ vertexToE x Y N n z) = vertexMap o z := by
  letI := (vertexRToE x Y N n φ hY).toAlgebra
  intro hfin hle hpow
  subst ho
  have : IsNoetherianRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n) :=
    weightedReesRing_isNoetherianRing (Fin f)
  obtain ⟨k, hk⟩ := hpow
  obtain ⟨Φ1, hΦ1⟩ := vct_tensor (R := weightedReesRing (ResidueField (Completion O)) (Fin f) n)
    (E := vertexAlgebraE x Y N n) (weightedReesIdeal (ResidueField (Completion O)) (Fin f) n)
  have h2a : ∀ j, ((weightedReesIdeal (ResidueField (Completion O)) (Fin f) n).map
      (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (vertexAlgebraE x Y N n))) ^ j ≤
      (vertexIdealE x Y u N n ^ j).comap (RingHom.id (vertexAlgebraE x Y N n)) := by
    intro j
    rw [Ideal.comap_id]
    exact Ideal.pow_right_mono hle j
  have h2b : ∀ j, (vertexIdealE x Y u N n ^ (k * j)).comap (RingHom.id (vertexAlgebraE x Y N n)) ≤
      ((weightedReesIdeal (ResidueField (Completion O)) (Fin f) n).map
        (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (vertexAlgebraE x Y N n))) ^ j := by
    intro j
    rw [Ideal.comap_id, pow_mul]
    exact Ideal.pow_right_mono hk j
  obtain ⟨Φ2, hΦ2⟩ := vct_transfer (RingHom.id (vertexAlgebraE x Y N n))
    ((weightedReesIdeal (ResidueField (Completion O)) (Fin f) n).map
      (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (vertexAlgebraE x Y N n))) (vertexIdealE x Y u N n) (fun j => ⟨j, h2a j⟩)
    (fun j => ⟨k * j, h2b j⟩) (fun j => Ideal.Quotient.mk_surjective)
  obtain ⟨Φ3, hΦ3⟩ := vct_transfer (vertexToE x Y N n) (vertexIdealO x Y u N n)
    (vertexIdealE x Y u N n) (fun j => ⟨j, (vertexToE_comap_pow x Y u N n hm j).ge⟩)
    (fun j => ⟨j, (vertexToE_comap_pow x Y u N n hm j).le⟩)
    (vertexToE_surjective_mod_pow x Y u N n hm)
  obtain ⟨Φ4, hΦ4⟩ := vct_localization (vertexIdealO x Y u N n)
    (vct_isMaximal x Y u N n hm Ideal.IsPrime.ne_top')
  refine ⟨((Φ1.trans Φ2).trans Φ3.symm).trans Φ4, fun z => ?_⟩
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply, hΦ1, hΦ2,
    RingHom.id_apply, ← hΦ3, RingEquiv.symm_apply_apply, hΦ4]
  rfl

end Descent

end Vertex

end LargeCharacteristic
