import LargeCharacteristic.Mixed.LogGerm.Graded

noncomputable section

universe u

open scoped TensorProduct

namespace LargeCharacteristic.Mixed

section BaseChange

variable {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [Algebra D₁ D₂] {s m a : ℕ}
  (x : Fin m → D₁) (Y : Fin a → D₁) (e : Fin s → D₁) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

private def genericLogBaseChange_laurent : Laurent D₁ 1 →ₐ[D₁] Laurent D₂ 1 :=
  AddMonoidAlgebra.mapAlgHom _ (Algebra.ofId D₁ D₂)

private theorem genericLogBaseChange_laurent_monomial (l : Fin 1 → ℤ) (c : D₁) :
    genericLogBaseChange_laurent (D₂ := D₂) (Laurent.monomial l c) =
      Laurent.monomial l (algebraMap D₁ D₂ c) := by
  simp [genericLogBaseChange_laurent, Laurent.monomial]

private theorem genericLogBaseChange_laurent_tau :
    genericLogBaseChange_laurent (D₁ := D₁) (D₂ := D₂) (Laurent.tau 0) = Laurent.tau 0 := by
  rw [Laurent.tau, genericLogBaseChange_laurent_monomial, map_one]
  rfl

private theorem genericLogBaseChange_mem {b : Laurent D₁ 1} (hb : b ∈ logVertexAlgebra x Y e N nY nE) :
    genericLogBaseChange_laurent (D₂ := D₂) b ∈ logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE := by
  induction hb using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · rw [genericLogBaseChange_laurent_tau]
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
    · rw [genericLogBaseChange_laurent_monomial]
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    · rw [genericLogBaseChange_laurent_monomial]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · rw [genericLogBaseChange_laurent_monomial]
      exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  | algebraMap c =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply D₁ D₂ (Laurent D₂ 1)]
    exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | mul y z _ _ hy hz =>
    rw [map_mul]
    exact mul_mem hy hz

private def genericLogBaseChange_vertex :
    logVertexAlgebra x Y e N nY nE →ₐ[D₁] logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE where
  toFun b := ⟨genericLogBaseChange_laurent b, genericLogBaseChange_mem x Y e N nY nE b.2⟩
  map_one' := Subtype.ext (by exact map_one genericLogBaseChange_laurent)
  map_mul' b c := Subtype.ext (by exact map_mul genericLogBaseChange_laurent (b : Laurent D₁ 1) c)
  map_zero' := Subtype.ext (by exact map_zero genericLogBaseChange_laurent)
  map_add' b c := Subtype.ext (by exact map_add genericLogBaseChange_laurent (b : Laurent D₁ 1) c)
  commutes' c := Subtype.ext (by exact genericLogBaseChange_laurent.commutes c)

private theorem genericLogBaseChange_vertex_coe (b : logVertexAlgebra x Y e N nY nE) :
    ((genericLogBaseChange_vertex (D₂ := D₂) x Y e N nY nE b : logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE) :
      Laurent D₂ 1) = genericLogBaseChange_laurent (b : Laurent D₁ 1) := rfl

private theorem genericLogBaseChange_vertex_T :
    genericLogBaseChange_vertex (D₂ := D₂) x Y e N nY nE (logVertexT x Y e N nY nE) =
      logVertexT (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE :=
  Subtype.ext genericLogBaseChange_laurent_tau

private theorem genericLogBaseChange_vertex_X (i : Fin m) :
    genericLogBaseChange_vertex (D₂ := D₂) x Y e N nY nE (logVertexX x Y e N nY nE i) =
      logVertexX (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE i :=
  Subtype.ext (genericLogBaseChange_laurent_monomial _ _)

private theorem genericLogBaseChange_vertex_Y (j : Fin a) :
    genericLogBaseChange_vertex (D₂ := D₂) x Y e N nY nE (logVertexY x Y e N nY nE j) =
      logVertexY (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE j :=
  Subtype.ext (genericLogBaseChange_laurent_monomial _ _)

private theorem genericLogBaseChange_vertex_E (j : Fin s) :
    genericLogBaseChange_vertex (D₂ := D₂) x Y e N nY nE (logVertexE x Y e N nY nE j) =
      logVertexE (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE j :=
  Subtype.ext (genericLogBaseChange_laurent_monomial _ _)

private def genericLogBaseChange_tensor :
    D₂ ⊗[D₁] logVertexAlgebra x Y e N nY nE →ₐ[D₂] logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE :=
  Algebra.TensorProduct.lift (Algebra.ofId D₂ _) (genericLogBaseChange_vertex x Y e N nY nE)
    (fun _ _ => Commute.all _ _)

private theorem genericLogBaseChange_tensor_tmul (d : D₂) (b : logVertexAlgebra x Y e N nY nE) :
    genericLogBaseChange_tensor x Y e N nY nE (d ⊗ₜ b) =
      algebraMap D₂ _ d * genericLogBaseChange_vertex x Y e N nY nE b := by
  simp [genericLogBaseChange_tensor]

private theorem genericLogBaseChange_tensor_coe (z : D₂ ⊗[D₁] logVertexAlgebra x Y e N nY nE) :
    ((genericLogBaseChange_tensor x Y e N nY nE z : logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE) : Laurent D₂ 1) =
      AddMonoidAlgebra.scalarTensorEquiv D₁ D₂
        (LinearMap.lTensor D₂ (logVertexAlgebra x Y e N nY nE).val.toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d b =>
    rw [genericLogBaseChange_tensor_tmul, LinearMap.lTensor_tmul,
      AddMonoidAlgebra.scalarTensorEquiv_tmul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      ← Algebra.smul_def]
    rfl
  | add z w hz hw =>
    rw [map_add, Subalgebra.coe_add, hz, hw, map_add, map_add]

private theorem genericLogBaseChange_tensor_injective [Module.Flat D₁ D₂] :
    Function.Injective (genericLogBaseChange_tensor (D₂ := D₂) x Y e N nY nE) := by
  intro z w h
  have h' : ((genericLogBaseChange_tensor x Y e N nY nE z : logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE) :
      Laurent D₂ 1) = genericLogBaseChange_tensor x Y e N nY nE w := congrArg Subtype.val h
  rw [genericLogBaseChange_tensor_coe, genericLogBaseChange_tensor_coe] at h'
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (fun _ _ h => Subtype.ext h)
    ((AddMonoidAlgebra.scalarTensorEquiv D₁ D₂).injective h')

private theorem genericLogBaseChange_tensor_surjective :
    Function.Surjective (genericLogBaseChange_tensor (D₂ := D₂) x Y e N nY nE) := by
  have key : ∀ y ∈ logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE, ∃ z,
      ((genericLogBaseChange_tensor x Y e N nY nE z : logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE) : Laurent D₂ 1) =
        y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · refine ⟨1 ⊗ₜ logVertexT x Y e N nY nE, ?_⟩
        rw [genericLogBaseChange_tensor_tmul, map_one, one_mul]
        exact genericLogBaseChange_laurent_tau
      · refine ⟨1 ⊗ₜ logVertexX x Y e N nY nE i, ?_⟩
        rw [genericLogBaseChange_tensor_tmul, map_one, one_mul]
        exact genericLogBaseChange_laurent_monomial _ _
      · refine ⟨1 ⊗ₜ logVertexY x Y e N nY nE j, ?_⟩
        rw [genericLogBaseChange_tensor_tmul, map_one, one_mul]
        exact genericLogBaseChange_laurent_monomial _ _
      · refine ⟨1 ⊗ₜ logVertexE x Y e N nY nE j, ?_⟩
        rw [genericLogBaseChange_tensor_tmul, map_one, one_mul]
        exact genericLogBaseChange_laurent_monomial _ _
    | algebraMap c =>
      refine ⟨c ⊗ₜ 1, ?_⟩
      rw [genericLogBaseChange_tensor_tmul, map_one, mul_one, Subalgebra.coe_algebraMap]
    | add y z _ _ hy hz =>
      obtain ⟨z₁, h₁⟩ := hy
      obtain ⟨z₂, h₂⟩ := hz
      exact ⟨z₁ + z₂, by rw [map_add, Subalgebra.coe_add, h₁, h₂]⟩
    | mul y z _ _ hy hz =>
      obtain ⟨z₁, h₁⟩ := hy
      obtain ⟨z₂, h₂⟩ := hz
      exact ⟨z₁ * z₂, by rw [map_mul, Subalgebra.coe_mul, h₁, h₂]⟩
  intro b
  obtain ⟨z, hz⟩ := key b b.2
  exact ⟨z, Subtype.ext hz⟩

private def genericLogBaseChange_tensorEquiv [Module.Flat D₁ D₂] :
    D₂ ⊗[D₁] logVertexAlgebra x Y e N nY nE ≃ₐ[D₂] logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE :=
  AlgEquiv.ofBijective (genericLogBaseChange_tensor x Y e N nY nE)
    ⟨genericLogBaseChange_tensor_injective x Y e N nY nE,
      genericLogBaseChange_tensor_surjective x Y e N nY nE⟩

private theorem genericLogBaseChange_tensorEquiv_symm_vertex [Module.Flat D₁ D₂]
    (b : logVertexAlgebra x Y e N nY nE) :
    (genericLogBaseChange_tensorEquiv (D₂ := D₂) x Y e N nY nE).symm
      (genericLogBaseChange_vertex x Y e N nY nE b) = 1 ⊗ₜ b := by
  rw [AlgEquiv.symm_apply_eq]
  change genericLogBaseChange_vertex x Y e N nY nE b =
    genericLogBaseChange_tensor (D₂ := D₂) x Y e N nY nE ((1 : D₂) ⊗ₜ b)
  rw [genericLogBaseChange_tensor_tmul, map_one, one_mul]

private def genericLogBaseChange_gr :
    logGr x Y e N nY nE →ₐ[D₁] logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ D₁ _).comp (genericLogBaseChange_vertex x Y e N nY nE))
    (by
      intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      rw [AlgHom.comp_apply, map_mul, genericLogBaseChange_vertex_T, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

private theorem genericLogBaseChange_gr_mk (b : logVertexAlgebra x Y e N nY nE) :
    genericLogBaseChange_gr (D₂ := D₂) x Y e N nY nE (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ (genericLogBaseChange_vertex x Y e N nY nE b) := rfl

private theorem genericLogBaseChange_gr_gen (v : LogConeVar a nE) :
    genericLogBaseChange_gr (D₂ := D₂) x Y e N nY nE (logConeGen x Y e N nY nE v) =
      logConeGen (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE v := by
  rcases v with j | j
  · exact congrArg (Ideal.Quotient.mk _) (genericLogBaseChange_vertex_Y x Y e N nY nE j)
  · exact congrArg (Ideal.Quotient.mk _) (genericLogBaseChange_vertex_E x Y e N nY nE j.1)

private theorem genericLogBaseChange_gr_X (i : Fin m) :
    genericLogBaseChange_gr (D₂ := D₂) x Y e N nY nE (logConeX x Y e N nY nE i) =
      logConeX (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE i :=
  congrArg (Ideal.Quotient.mk _) (genericLogBaseChange_vertex_X x Y e N nY nE i)

attribute [local irreducible] genericLogBaseChange_gr

private def genericLogBaseChange_grTensor :
    D₂ ⊗[D₁] logGr x Y e N nY nE →ₐ[D₂] logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE :=
  Algebra.TensorProduct.lift (Algebra.ofId D₂ _) (genericLogBaseChange_gr x Y e N nY nE)
    (fun _ _ => Commute.all _ _)

private theorem genericLogBaseChange_grTensor_tmul (d : D₂) (g : logGr x Y e N nY nE) :
    genericLogBaseChange_grTensor x Y e N nY nE (d ⊗ₜ g) =
      algebraMap D₂ _ d * genericLogBaseChange_gr x Y e N nY nE g := by
  simp [genericLogBaseChange_grTensor]

private def genericLogBaseChange_grInv [Module.Flat D₁ D₂] :
    logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE →ₐ[D₂] D₂ ⊗[D₁] logGr x Y e N nY nE :=
  Ideal.Quotient.liftₐ _ ((Algebra.TensorProduct.map (AlgHom.id D₂ D₂)
      (Ideal.Quotient.mkₐ D₁ _)).comp (genericLogBaseChange_tensorEquiv x Y e N nY nE).symm.toAlgHom)
    (by
      intro b hb
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      have hT : (Ideal.Quotient.mkₐ D₁ (Ideal.span {logVertexT x Y e N nY nE}))
          (logVertexT x Y e N nY nE) = 0 := by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_mul,
        ← genericLogBaseChange_vertex_T, genericLogBaseChange_tensorEquiv_symm_vertex, map_mul,
        Algebra.TensorProduct.map_tmul, hT, TensorProduct.tmul_zero, mul_zero])

private theorem genericLogBaseChange_grInv_mk [Module.Flat D₁ D₂] (b : logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE) :
    genericLogBaseChange_grInv x Y e N nY nE (Ideal.Quotient.mk _ b) =
      Algebra.TensorProduct.map (AlgHom.id D₂ D₂) (Ideal.Quotient.mkₐ D₁ _)
        ((genericLogBaseChange_tensorEquiv x Y e N nY nE).symm b) := rfl

attribute [local irreducible] genericLogBaseChange_grInv

private theorem genericLogBaseChange_grInv_vertex [Module.Flat D₁ D₂] (b : logVertexAlgebra x Y e N nY nE) :
    genericLogBaseChange_grInv x Y e N nY nE
        (Ideal.Quotient.mk _ (genericLogBaseChange_vertex (D₂ := D₂) x Y e N nY nE b)) =
      (1 : D₂) ⊗ₜ Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) b := by
  rw [genericLogBaseChange_grInv_mk, genericLogBaseChange_tensorEquiv_symm_vertex,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]

private theorem genericLogBaseChange_grTensor_one_tmul (g : logGr x Y e N nY nE) :
    genericLogBaseChange_grTensor x Y e N nY nE ((1 : D₂) ⊗ₜ g) =
      genericLogBaseChange_gr (D₂ := D₂) x Y e N nY nE g := by
  rw [genericLogBaseChange_grTensor_tmul, map_one, one_mul]

private theorem genericLogBaseChange_tensorEquiv_one_tmul [Module.Flat D₁ D₂]
    (b : logVertexAlgebra x Y e N nY nE) :
    genericLogBaseChange_tensorEquiv x Y e N nY nE ((1 : D₂) ⊗ₜ b) =
      genericLogBaseChange_vertex (D₂ := D₂) x Y e N nY nE b := by
  change genericLogBaseChange_tensor (D₂ := D₂) x Y e N nY nE ((1 : D₂) ⊗ₜ b) = _
  rw [genericLogBaseChange_tensor_tmul, map_one, one_mul]

private theorem genericLogBaseChange_tensorEquiv_apply [Module.Flat D₁ D₂]
    (z : D₂ ⊗[D₁] logVertexAlgebra x Y e N nY nE) :
    genericLogBaseChange_tensorEquiv x Y e N nY nE z = genericLogBaseChange_tensor (D₂ := D₂) x Y e N nY nE z :=
  rfl

private theorem genericLogBaseChange_grInv_comp [Module.Flat D₁ D₂] :
    (genericLogBaseChange_grInv x Y e N nY nE).comp (genericLogBaseChange_grTensor x Y e N nY nE) =
      AlgHom.id D₂ _ := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro b
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
      AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [genericLogBaseChange_grTensor_one_tmul, genericLogBaseChange_gr_mk,
      genericLogBaseChange_grInv_vertex]

private theorem genericLogBaseChange_grTensor_map_tmul (d : D₂) (b : logVertexAlgebra x Y e N nY nE) :
    genericLogBaseChange_grTensor x Y e N nY nE (Algebra.TensorProduct.map (AlgHom.id D₂ D₂)
      (Ideal.Quotient.mkₐ D₁ (Ideal.span {logVertexT x Y e N nY nE})) (d ⊗ₜ b)) =
      Ideal.Quotient.mk _ (genericLogBaseChange_tensor x Y e N nY nE (d ⊗ₜ b)) := by
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, genericLogBaseChange_grTensor_tmul,
    Ideal.Quotient.mkₐ_eq_mk, genericLogBaseChange_gr_mk, genericLogBaseChange_tensor_tmul, map_mul,
    Ideal.Quotient.mk_algebraMap]

private theorem genericLogBaseChange_grTensor_map_zero :
    genericLogBaseChange_grTensor (D₂ := D₂) x Y e N nY nE (Algebra.TensorProduct.map (AlgHom.id D₂ D₂)
      (Ideal.Quotient.mkₐ D₁ (Ideal.span {logVertexT x Y e N nY nE})) 0) =
      Ideal.Quotient.mk _ (genericLogBaseChange_tensor x Y e N nY nE 0) := by
  simp only [map_zero]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
private theorem genericLogBaseChange_grTensor_map (z : D₂ ⊗[D₁] logVertexAlgebra x Y e N nY nE) :
    genericLogBaseChange_grTensor x Y e N nY nE (Algebra.TensorProduct.map (AlgHom.id D₂ D₂)
      (Ideal.Quotient.mkₐ D₁ (Ideal.span {logVertexT x Y e N nY nE})) z) =
      Ideal.Quotient.mk _ (genericLogBaseChange_tensor x Y e N nY nE z) := by
  induction z using TensorProduct.induction_on with
  | zero => exact genericLogBaseChange_grTensor_map_zero x Y e N nY nE
  | tmul d b => exact genericLogBaseChange_grTensor_map_tmul x Y e N nY nE d b
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]

set_option maxHeartbeats 1000000 in
private theorem genericLogBaseChange_grTensor_grInv [Module.Flat D₁ D₂] (g : logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE) :
    genericLogBaseChange_grTensor x Y e N nY nE (genericLogBaseChange_grInv x Y e N nY nE g) = g := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective g
  obtain ⟨z, rfl⟩ := (genericLogBaseChange_tensorEquiv x Y e N nY nE).surjective b
  rw [genericLogBaseChange_grInv_mk, AlgEquiv.symm_apply_apply, genericLogBaseChange_tensorEquiv_apply]
  exact genericLogBaseChange_grTensor_map x Y e N nY nE z

private theorem genericLogBaseChange_grTensor_comp [Module.Flat D₁ D₂] :
    (genericLogBaseChange_grTensor x Y e N nY nE).comp (genericLogBaseChange_grInv x Y e N nY nE) =
      AlgHom.id D₂ _ :=
  AlgHom.ext (genericLogBaseChange_grTensor_grInv x Y e N nY nE)

private def genericLogBaseChange_grEquiv [Module.Flat D₁ D₂] :
    D₂ ⊗[D₁] logGr x Y e N nY nE ≃ₐ[D₂] logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE :=
  AlgEquiv.ofAlgHom (genericLogBaseChange_grTensor x Y e N nY nE)
    (genericLogBaseChange_grInv x Y e N nY nE)
    (genericLogBaseChange_grTensor_comp x Y e N nY nE)
    (genericLogBaseChange_grInv_comp x Y e N nY nE)

private theorem genericLogBaseChange_grEquiv_apply [Module.Flat D₁ D₂]
    (z : D₂ ⊗[D₁] logGr x Y e N nY nE) :
    genericLogBaseChange_grEquiv x Y e N nY nE z = genericLogBaseChange_grTensor x Y e N nY nE z := rfl

theorem logGr_baseChange [Module.Flat D₁ D₂] :
    ∃ Φ : D₂ ⊗[D₁] logGr x Y e N nY nE ≃ₐ[D₂]
        logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
          (fun j => algebraMap D₁ D₂ (e j)) N nY nE,
      (∀ i, Φ (1 ⊗ₜ logConeX x Y e N nY nE i) =
          logConeX (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
            (fun j => algebraMap D₁ D₂ (e j)) N nY nE i) ∧
      ∀ v, Φ (1 ⊗ₜ logConeGen x Y e N nY nE v) =
          logConeGen (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
            (fun j => algebraMap D₁ D₂ (e j)) N nY nE v := by
  refine ⟨genericLogBaseChange_grEquiv x Y e N nY nE, fun i => ?_, fun v => ?_⟩
  · rw [genericLogBaseChange_grEquiv_apply, genericLogBaseChange_grTensor_one_tmul]
    exact genericLogBaseChange_gr_X x Y e N nY nE i
  · rw [genericLogBaseChange_grEquiv_apply, genericLogBaseChange_grTensor_one_tmul]
    exact genericLogBaseChange_gr_gen x Y e N nY nE v

private theorem genericLogBaseChange_finrank {D₁ D₂ R₁ R₂ E₁ E₂ : Type u} [CommRing D₁] [CommRing D₂]
    [Algebra D₁ D₂] [CommRing R₁] [CommRing R₂] [IsDomain R₁] [IsDomain R₂] [CommRing E₁] [CommRing E₂]
    [Algebra D₁ E₁] (r : R₁ →+* R₂) (hr : Function.Injective r) (s₁ : D₁ →+* R₁) (s₂ : D₂ →+* R₂)
    (hs : ∀ d, r (s₁ d) = s₂ (algebraMap D₁ D₂ d))
    (hgen : ∀ P : R₂ → Prop, (∀ d, P (s₂ d)) → (∀ p q, P p → P q → P (p + q)) →
      (∀ p q, P p → P (p * r q)) → ∀ p, P p)
    (c₁ : R₁ →+* E₁) (c₂ : R₂ →+* E₂) (hc₁ : ∀ d, c₁ (s₁ d) = algebraMap D₁ E₁ d)
    (ψ : E₁ →+* E₂) (hψ : ∀ p, ψ (c₁ p) = c₂ (r p)) (Φ : D₂ ⊗[D₁] E₁ ≃+ E₂)
    (hΦ : ∀ d g, Φ (d ⊗ₜ g) = c₂ (s₂ d) * ψ g) :
    @Module.finrank R₂ E₂ _ _ c₂.toModule = @Module.finrank R₁ E₁ _ _ c₁.toModule := by
  let _ : Algebra R₁ R₂ := r.toAlgebra
  let _ : Module R₁ E₁ := c₁.toModule
  let _ : Module R₂ E₂ := c₂.toModule
  let _ : Module R₁ E₂ := (c₂.comp r).toModule
  have _ : IsScalarTower R₁ R₂ E₂ := ⟨fun p q g => by
    change c₂ (r p * q) * g = c₂ (r p) * (c₂ q * g)
    rw [map_mul, mul_assoc]⟩
  have _ : FaithfulSMul R₁ R₂ := (faithfulSMul_iff_algebraMap_injective R₁ R₂).mpr hr
  let ψ' : E₁ →ₗ[R₁] E₂ :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun p g => by
        change ψ (c₁ p * g) = c₂ (r p) * ψ g
        rw [map_mul, hψ] }
  let L : R₂ ⊗[R₁] E₁ →ₗ[R₂] E₂ := ψ'.liftBaseChange R₂
  have hL : ∀ p g, L (p ⊗ₜ g) = c₂ p * ψ g := fun p g => by
    rw [LinearMap.liftBaseChange_tmul]
    rfl
  let J : D₂ ⊗[D₁] E₁ →+ R₂ ⊗[R₁] E₁ := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun d => (TensorProduct.mk R₁ R₂ E₁ (s₂ d)).toAddMonoidHom)
      (fun d d' => by
        ext g
        simp))
    (fun c d g => by
      change s₂ (c • d) ⊗ₜ[R₁] g = s₂ d ⊗ₜ[R₁] (c • g)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hc₁, ← hs]
      have h1 : c₁ (s₁ c) * g = s₁ c • g := rfl
      rw [h1, ← TensorProduct.smul_tmul]
      rfl)
  have hJ : ∀ d g, J (d ⊗ₜ g) = s₂ d ⊗ₜ g := fun d g => rfl
  have hLJ : ∀ z, L (J z) = Φ z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul d g => rw [hJ, hL, hΦ]
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add]
  have hJs : ∀ t, ∃ z, J z = t := by
    have key : ∀ p : R₂, ∀ g : E₁, ∃ z, J z = p ⊗ₜ g := by
      refine hgen _ (fun d g => ⟨d ⊗ₜ g, hJ d g⟩) ?_ ?_
      · intro p q hp hq g
        obtain ⟨z, hz⟩ := hp g
        obtain ⟨w, hw⟩ := hq g
        exact ⟨z + w, by rw [map_add, hz, hw, TensorProduct.add_tmul]⟩
      · intro p q hp g
        obtain ⟨z, hz⟩ := hp (q • g)
        refine ⟨z, ?_⟩
        rw [hz, ← TensorProduct.smul_tmul]
        congr 1
        change r q * p = p * r q
        exact mul_comm _ _
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero J⟩
    | tmul p g => exact key p g
    | add t t' ht ht' =>
      obtain ⟨z, hz⟩ := ht
      obtain ⟨w, hw⟩ := ht'
      exact ⟨z + w, by rw [map_add, hz, hw]⟩
  have hbij : Function.Bijective L := by
    constructor
    · intro t t' h
      obtain ⟨z, rfl⟩ := hJs t
      obtain ⟨w, rfl⟩ := hJs t'
      rw [hLJ, hLJ] at h
      rw [Φ.injective h]
    · intro g
      obtain ⟨z, rfl⟩ := Φ.surjective g
      exact ⟨J z, hLJ z⟩
  have bc : IsBaseChange R₂ ψ' := IsBaseChange.of_equiv (LinearEquiv.ofBijective L hbij) (fun g => by
    change L (1 ⊗ₜ g) = ψ g
    rw [hL, map_one, one_mul])
  exact bc.finrank_eq

private theorem genericLogBaseChange_genericRank_eq (R : Type u) [CommRing R] [IsDomain R] (E : Type u)
    [AddCommGroup E] [Module R E] : genericRank R E = Module.finrank R E := by
  have : FaithfulSMul R (FractionRing R) :=
    (faithfulSMul_iff_algebraMap_injective R _).mpr (IsFractionRing.injective R _)
  exact (TensorProduct.isBaseChange R E (FractionRing R)).finrank_eq

private theorem genericLogBaseChange_coneMap_C {D : Type u} [CommRing D] (xx : Fin m → D) (yy : Fin a → D)
    (ee : Fin s → D) (d : D) :
    logConeMap xx yy ee N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ d)) =
      algebraMap D (logGr xx yy ee N nY nE) d := by
  rw [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]

private theorem genericLogBaseChange_coneMap_X {D : Type u} [CommRing D] (xx : Fin m → D) (yy : Fin a → D)
    (ee : Fin s → D) (v : LogConeVar a nE) :
    logConeMap xx yy ee N nY nE (MvPolynomial.X v) = logConeGen xx yy ee N nY nE v := by
  rw [logConeMap, MvPolynomial.eval₂Hom_X']

private theorem genericLogBaseChange_gr_algebraMap (d : D₁) :
    genericLogBaseChange_gr (D₂ := D₂) x Y e N nY nE (algebraMap D₁ _ d) =
      algebraMap D₂ (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE) (algebraMap D₁ D₂ d) :=
  ((genericLogBaseChange_gr x Y e N nY nE).commutes d).trans (IsScalarTower.algebraMap_apply D₁ D₂ _ d)

private theorem genericLogBaseChange_gr_coneMap
    (hle : RingHom.ker (algebraMap D₁ (logGr x Y e N nY nE)) ≤
      (RingHom.ker (algebraMap D₂ (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE))).comap (algebraMap D₁ D₂))
    (p : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :
    genericLogBaseChange_gr x Y e N nY nE (logConeMap x Y e N nY nE p) =
      logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE (MvPolynomial.map (Ideal.quotientMap _ (algebraMap D₁ D₂) hle) p) := by
  induction p using MvPolynomial.induction_on with
  | C t =>
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [MvPolynomial.map_C, Ideal.quotientMap_mk, genericLogBaseChange_coneMap_C,
      genericLogBaseChange_coneMap_C, genericLogBaseChange_gr_algebraMap]
  | add p q hp hq =>
    let f := genericLogBaseChange_gr (D₂ := D₂) x Y e N nY nE
    have hadd (a b : logGr x Y e N nY nE) : f (a + b) = f a + f b :=
      f.toRingHom.map_add a b
    change f (logConeMap x Y e N nY nE (p + q)) = _
    simp only [RingHom.map_add, hadd]
    dsimp only [f]
    rw [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, genericLogBaseChange_coneMap_X, genericLogBaseChange_gr_gen]

private theorem genericLogBaseChange_grEquiv_tmul [Module.Flat D₁ D₂] (d : D₂) (g : logGr x Y e N nY nE) :
    genericLogBaseChange_grEquiv x Y e N nY nE (d ⊗ₜ g) =
      algebraMap D₂ _ d * genericLogBaseChange_gr x Y e N nY nE g := by
  rw [genericLogBaseChange_grEquiv_apply, genericLogBaseChange_grTensor_tmul]

set_option maxHeartbeats 1000000 in

theorem logGr_genericRank_baseChange [Module.Flat D₁ D₂]
    (hker : (logConeKer (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE).comap (algebraMap D₁ D₂) = logConeKer x Y e N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    [IsDomain (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE)] :
    (letI := (logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
        (fun j => algebraMap D₁ D₂ (e j)) N nY nE).toModule;
      genericRank (MvPolynomial (LogConeVar a nE) (logConeBase (fun i => algebraMap D₁ D₂ (x i))
        (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE))
        (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
          (fun j => algebraMap D₁ D₂ (e j)) N nY nE)) =
      (letI := (logConeMap x Y e N nY nE).toModule;
        genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
          (logGr x Y e N nY nE)) := by
  have hle : RingHom.ker (algebraMap D₁ (logGr x Y e N nY nE)) ≤
      (RingHom.ker (algebraMap D₂ (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE))).comap (algebraMap D₁ D₂) := hker.symm.le
  have ha : Function.Injective (Ideal.quotientMap _ (algebraMap D₁ D₂) hle) :=
    Ideal.quotientMap_injective' hker.le
  rw [genericLogBaseChange_genericRank_eq, genericLogBaseChange_genericRank_eq]
  exact genericLogBaseChange_finrank
    (MvPolynomial.map (Ideal.quotientMap _ (algebraMap D₁ D₂) hle)) (MvPolynomial.map_injective _ ha)
    (MvPolynomial.C.comp (Ideal.Quotient.mk _)) (MvPolynomial.C.comp (Ideal.Quotient.mk _))
    (fun d => by simp only [RingHom.comp_apply, MvPolynomial.map_C, Ideal.quotientMap_mk])
    (fun P hC hadd hmul p => MvPolynomial.induction_on p
      (fun t => by
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective t
        exact hC d)
      hadd
      (fun p v hp => by
        have h := hmul p (MvPolynomial.X v) hp
        rwa [MvPolynomial.map_X] at h))
    (logConeMap x Y e N nY nE) (logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE)
    (fun d => genericLogBaseChange_coneMap_C N nY nE x Y e d)
    (genericLogBaseChange_gr x Y e N nY nE).toRingHom
    (genericLogBaseChange_gr_coneMap x Y e N nY nE hle)
    (genericLogBaseChange_grEquiv x Y e N nY nE).toRingEquiv.toAddEquiv
    (fun d g => by
      rw [RingHom.comp_apply, genericLogBaseChange_coneMap_C]
      exact genericLogBaseChange_grEquiv_tmul x Y e N nY nE d g)

end BaseChange

end LargeCharacteristic.Mixed

end
