import LargeCharacteristic.Mixed.LogGerm.SpecialBase

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section SpecialCone

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

def logExtendByZeroNat (e : Fin s → D) (y : Ideal D) (n : Fin (logSupportIn e y).card → ℕ) :
    Fin s → ℕ :=
  fun j => if h : j ∈ logSupportIn e y then
    n (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, h⟩) else 0

private theorem logSpecialConeNm_monomial_zero {O : Type u} [CommRing O] (c : O) :
    Laurent.monomial (fun _ => -((0 : ℕ) : ℤ)) c = algebraMap O (Laurent O 1) c := by
  have h0 : (fun _ : Fin 1 => -((0 : ℕ) : ℤ)) = 0 := by
    funext
    simp
  rw [h0, Laurent.monomial, AddMonoidAlgebra.coe_algebraMap]
  rfl

private theorem logSpecialConeNm_vertex_le {O : Type u} [CommRing O] {m a : ℕ} {ι ι' : Type}
    (x : Fin m → O) (Y : Fin a → O) (e : ι → O) (e' : ι' → O) (N : ℕ) (nY : Fin a → ℕ)
    (nE : ι → ℕ) (nE' : ι' → ℕ) (h : ∀ j, nE j = 0 ∨ ∃ k, nE' k = nE j ∧ e' k = e j) :
    logVertexAlgebra x Y e N nY nE ≤ logVertexAlgebra x Y e' N nY nE' := by
  unfold logVertexAlgebra
  rw [Algebra.adjoin_le_iff]
  rintro z (((rfl | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
  · dsimp only
    rcases h j with h0 | ⟨k, hk, hke⟩
    · rw [h0, logSpecialConeNm_monomial_zero]
      exact Subalgebra.algebraMap_mem _ _
    · refine Algebra.subset_adjoin (Or.inr ⟨k, ?_⟩)
      dsimp only
      rw [hk, hke]

private theorem logSpecialConeNm_key (e : Fin s → D) (y : Ideal D) (k : Fin (logSupportIn e y).card) :
    ((logSupportIn e y).orderIsoOfFin rfl).symm
      ⟨(logSupportIn e y).orderEmbOfFin rfl k, (logSupportIn e y).orderEmbOfFin_mem rfl k⟩ = k := by
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (Finset.coe_orderIsoOfFin_apply _ _ _).symm

private theorem logSpecialConeNm_emb_symm (e : Fin s → D) (y : Ideal D) (j : Fin s)
    (h : j ∈ logSupportIn e y) :
    (logSupportIn e y).orderEmbOfFin rfl (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, h⟩) = j := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private theorem logSpecialConeNm_ext_emb (y : Ideal D) (n : Fin (logSupportIn e y).card → ℕ)
    (k : Fin (logSupportIn e y).card) :
    logExtendByZeroNat e y n ((logSupportIn e y).orderEmbOfFin rfl k) = n k := by
  unfold logExtendByZeroNat
  rw [dif_pos ((logSupportIn e y).orderEmbOfFin_mem rfl k), logSpecialConeNm_key]

private theorem logSpecialConeNm_ext_pos_mem {y : Ideal D} {n : Fin (logSupportIn e y).card → ℕ}
    {j : Fin s} (h : 0 < logExtendByZeroNat e y n j) : j ∈ logSupportIn e y := by
  by_contra hj
  unfold logExtendByZeroNat at h
  rw [dif_neg hj] at h
  exact lt_irrefl 0 h

private theorem logSpecialConeNm_ext_mem (y : Ideal D) (n : Fin (logSupportIn e y).card → ℕ)
    (j : Fin s) (h : j ∈ logSupportIn e y) :
    logExtendByZeroNat e y n j = n (((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, h⟩) := by
  unfold logExtendByZeroNat
  rw [dif_pos h]

private def logSpecialConeNm_sigma (e : Fin s → D) (y : Ideal D) (n : Fin (logSupportIn e y).card → ℕ)
    (hn : ∀ k, 0 < n k) :
    {j : Fin s // 0 < logExtendByZeroNat e y n j} ≃ {k : Fin (logSupportIn e y).card // 0 < n k} where
  toFun j := ⟨((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j.1, logSpecialConeNm_ext_pos_mem j.2⟩,
    hn _⟩
  invFun k := ⟨(logSupportIn e y).orderEmbOfFin rfl k.1, by
    rw [logSpecialConeNm_ext_emb]
    exact k.2⟩
  left_inv j := Subtype.ext (logSpecialConeNm_emb_symm e y j.1 _)
  right_inv k := Subtype.ext (logSpecialConeNm_key e y k.1)

private theorem logSpecialConeNm_vertex_eq (y : Ideal D) [y.IsPrime] {m a : ℕ}
    (x : Fin m → D) (Y : Fin a → D) (N : ℕ) (nY : Fin a → ℕ) (n : Fin (logSupportIn e y).card → ℕ) :
    logVertexAlgebra (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (e j)) N nY (logExtendByZeroNat e y n) =
      logVertexAlgebra (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n := by
  apply le_antisymm
  · apply logSpecialConeNm_vertex_le
    intro j
    by_cases hj : j ∈ logSupportIn e y
    · right
      refine ⟨((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, hj⟩, ?_, ?_⟩
      · rw [logSpecialConeNm_ext_mem y n j hj]
      · simp only [logSubFamily]
        rw [logSpecialConeNm_emb_symm]
    · left
      unfold logExtendByZeroNat
      rw [dif_neg hj]
  · apply logSpecialConeNm_vertex_le
    intro k
    right
    exact ⟨(logSupportIn e y).orderEmbOfFin rfl k, logSpecialConeNm_ext_emb y n k, rfl⟩

private theorem logSpecialConeNm_reindex {O : Type u} [CommRing O] {m a s t : ℕ}
    (x : Fin m → O) (Y : Fin a → O) (e : Fin s → O) (e' : Fin t → O) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) (nE' : Fin t → ℕ)
    (hV : logVertexAlgebra x Y e N nY nE = logVertexAlgebra x Y e' N nY nE') :
    ∃ Ψ : logGr x Y e N nY nE ≃ₐ[O] logGr x Y e' N nY nE',
      (∀ i, Ψ (logConeX x Y e N nY nE i) = logConeX x Y e' N nY nE' i) ∧
      (∀ j, Ψ (logConeGen x Y e N nY nE (Sum.inl j)) = logConeGen x Y e' N nY nE' (Sum.inl j)) ∧
      (∀ (j : {j // 0 < nE j}) (k : {k // 0 < nE' k}), nE j.1 = nE' k.1 → e j.1 = e' k.1 →
        Ψ (logConeGen x Y e N nY nE (Sum.inr j)) = logConeGen x Y e' N nY nE' (Sum.inr k)) := by
  let Θ := Subalgebra.equivOfEq _ _ hV
  have hT : Ideal.span {logVertexT x Y e' N nY nE'} =
      (Ideal.span {logVertexT x Y e N nY nE}).map Θ := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hmk : ∀ z, Ideal.quotientEquivAlg _ _ Θ hT (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (Θ z) := fun _ => rfl
  refine ⟨Ideal.quotientEquivAlg _ _ Θ hT, fun i => ?_, fun j => ?_, fun j k h1 h2 => ?_⟩
  · exact (hmk _).trans (congrArg _ (Subtype.ext rfl))
  · exact (hmk _).trans (congrArg _ (Subtype.ext rfl))
  · refine (hmk _).trans (congrArg _ (Subtype.ext ?_))
    change Laurent.monomial (fun _ => -(nE j.1 : ℤ)) (e j.1) =
      Laurent.monomial (fun _ => -(nE' k.1 : ℤ)) (e' k.1)
    rw [h1, h2]

private theorem logSpecialConeNm_ker_eq {O G G' : Type*} [CommRing O] [CommRing G] [CommRing G']
    [Algebra O G] [Algebra O G'] (Ψ : G ≃ₐ[O] G') :
    RingHom.ker (algebraMap O G') = RingHom.ker (algebraMap O G) := by
  ext d
  simp only [RingHom.mem_ker]
  rw [← Ψ.commutes d, map_eq_zero_iff _ Ψ.injective]

private theorem logSpecialConeNm_map_C {O : Type u} [CommRing O] {m a s : ℕ} (x : Fin m → O)
    (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (d : O) :
    logConeMap x Y e N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ d)) =
      algebraMap O (logGr x Y e N nY nE) d := by
  simp only [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]

private theorem logSpecialConeNm_map_X {O : Type u} [CommRing O] {m a s : ℕ} (x : Fin m → O)
    (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (v : LogConeVar a nE) :
    logConeMap x Y e N nY nE (MvPolynomial.X v) = logConeGen x Y e N nY nE v := by
  simp only [logConeMap, MvPolynomial.eval₂Hom_X']

private theorem logSpecialConeNm_rank {O : Type u} [CommRing O] {m a s t : ℕ}
    (x : Fin m → O) (Y : Fin a → O) (e : Fin s → O) (e' : Fin t → O) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) (nE' : Fin t → ℕ)
    (Ψ : logGr x Y e N nY nE ≃ₐ[O] logGr x Y e' N nY nE')
    (ρ : LogConeVar a nE ≃ LogConeVar a nE')
    (hρ : ∀ v, Ψ (logConeGen x Y e N nY nE v) = logConeGen x Y e' N nY nE' (ρ v))
    [IsDomain (logConeBase x Y e N nY nE)] [IsDomain (logConeBase x Y e' N nY nE')] :
    (letI := (logConeMap x Y e' N nY nE').toModule;
      genericRank (MvPolynomial (LogConeVar a nE') (logConeBase x Y e' N nY nE'))
        (logGr x Y e' N nY nE')) =
    (letI := (logConeMap x Y e N nY nE).toModule;
      genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE)) := by
  have hk := logSpecialConeNm_ker_eq Ψ
  let q : logConeBase x Y e N nY nE ≃+* logConeBase x Y e' N nY nE' := Ideal.quotEquivOfEq hk.symm
  let i : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) ≃+*
      MvPolynomial (LogConeVar a nE') (logConeBase x Y e' N nY nE') :=
    (MvPolynomial.mapEquiv (LogConeVar a nE) q).trans
      (MvPolynomial.renameEquiv (logConeBase x Y e' N nY nE') ρ).toRingEquiv
  have hi : (Ψ.toAlgHom.toRingHom).comp (logConeMap x Y e N nY nE) =
      (logConeMap x Y e' N nY nE').comp i.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
      simp only [RingHom.comp_apply, logSpecialConeNm_map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom, AlgEquiv.commutes, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom]
      simp only [i, q, RingEquiv.trans_apply, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C,
        RingHom.coe_coe, Ideal.quotEquivOfEq_mk, AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
        logSpecialConeNm_map_C]
    · intro v
      simp only [RingHom.comp_apply, logSpecialConeNm_map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom, hρ, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom]
      simp only [i, RingEquiv.trans_apply, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X, AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X, logSpecialConeNm_map_X]
  rw [finiteAlgebraRank_genericRank_eq_finrank, finiteAlgebraRank_genericRank_eq_finrank]
  unfold Module.finrank
  rw [@rank_eq_of_equiv_equiv _ _ _ _ _ _ (logConeMap x Y e N nY nE).toModule _ _
    (logConeMap x Y e' N nY nE').toModule i Ψ.toAddEquiv i.bijective (fun r z => by
      change Ψ (logConeMap x Y e N nY nE r * z) = logConeMap x Y e' N nY nE' (i r) * Ψ z
      rw [map_mul]
      congr 1
      exact RingHom.congr_fun hi r)]

private theorem logSpecialConeNm_monic_ext {V : Type*} [CommRing V] {ι : Type*}
    {F G : MonicSystem V ι} (hd : F.deg = G.deg) (hf : ∀ i, F.f i = G.f i) : F = G := by
  obtain ⟨d, f, _, _, _⟩ := F
  obtain ⟨d', f', _, _, _⟩ := G
  simp only at hd hf
  subst hd
  have : f = f' := funext hf
  subst this
  rfl

private theorem logSpecialConeNm_charpoly {O : Type u} [CommRing O] {m a s : ℕ} (x : Fin m → O)
    (Y : Fin a → O) (e : Fin s → O) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    [IsDomain (logConeBase x Y e N nY nE)] (hfin : (logConeMap x Y e N nY nE).Finite)
    (z : logGr x Y e N nY nE) :
    logConeCharpoly x Y e N nY nE z =
      (letI := (logConeMap x Y e N nY nE).toAlgebra
       haveI : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
         (logGr x Y e N nY nE) := hfin
       genericCharpoly (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
         (logGr x Y e N nY nE) z) := by
  rw [logConeCharpoly]
  exact dif_pos hfin

open scoped TensorProduct in
private theorem logSpecialConeNm_flat {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [Algebra D₁ D₂]
    [Module.Flat D₁ D₂] {m a s : ℕ} (x : Fin m → D₁) (Y : Fin a → D₁) (e : Fin s → D₁) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    ∃ θ : logGr x Y e N nY nE →+* logGr (fun i => algebraMap D₁ D₂ (x i))
        (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE,
      (∀ i, θ (logConeX x Y e N nY nE i) = logConeX (fun i => algebraMap D₁ D₂ (x i))
        (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE i) ∧
      (∀ v, θ (logConeGen x Y e N nY nE v) = logConeGen (fun i => algebraMap D₁ D₂ (x i))
        (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE v) ∧
      (∀ d : D₁, θ (algebraMap D₁ (logGr x Y e N nY nE) d) =
        algebraMap D₂ (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
          (fun j => algebraMap D₁ D₂ (e j)) N nY nE) (algebraMap D₁ D₂ d)) ∧
      ∀ z, z ∈ Submodule.span D₂ (Set.range θ) := by
  obtain ⟨Φ, hΦX, hΦgen⟩ := logGr_baseChange (D₂ := D₂) x Y e N nY nE
  refine ⟨Φ.toAlgHom.toRingHom.comp (Algebra.TensorProduct.includeRight :
      logGr x Y e N nY nE →ₐ[D₁] D₂ ⊗[D₁] logGr x Y e N nY nE).toRingHom,
    fun i => hΦX i, fun v => hΦgen v, fun d => ?_, fun z => ?_⟩
  · change Φ ((1 : D₂) ⊗ₜ[D₁] algebraMap D₁ (logGr x Y e N nY nE) d) = _
    rw [← Algebra.TensorProduct.algebraMap_apply',
      IsScalarTower.algebraMap_apply D₁ D₂ (D₂ ⊗[D₁] logGr x Y e N nY nE), AlgEquiv.commutes]
  · obtain ⟨t, rfl⟩ := Φ.surjective z
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [show Φ 0 = 0 from Φ.toLinearEquiv.map_zero]
      exact Submodule.zero_mem _
    | tmul d g =>
      rw [show d ⊗ₜ[D₁] g = d • ((1 : D₂) ⊗ₜ[D₁] g) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        show Φ (d • ((1 : D₂) ⊗ₜ[D₁] g)) = d • Φ ((1 : D₂) ⊗ₜ[D₁] g) from
          Φ.toLinearEquiv.map_smul d _]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    | add t₁ t₂ h₁ h₂ =>
      rw [show Φ (t₁ + t₂) = Φ t₁ + Φ t₂ from Φ.toLinearEquiv.map_add t₁ t₂]
      exact Submodule.add_mem _ h₁ h₂

set_option maxHeartbeats 1000000 in
private theorem logSpecialConeNm_core {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [Algebra D₁ D₂]
    [Module.Flat D₁ D₂] {m a s t : ℕ} (x : Fin m → D₁) (Y : Fin a → D₁) (e : Fin s → D₁)
    (e' : Fin t → D₂) (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (nE' : Fin t → ℕ)
    (hV : logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE = logVertexAlgebra (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE')
    (σ : {j // 0 < nE j} ≃ {k // 0 < nE' k})
    (hσ : ∀ j, nE j.1 = nE' (σ j).1 ∧ algebraMap D₁ D₂ (e j.1) = e' (σ j).1)
    (hker : (RingHom.ker (algebraMap D₂ (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE'))).comap (algebraMap D₁ D₂) =
      RingHom.ker (algebraMap D₁ (logGr x Y e N nY nE)))
    (hfin₁ : (logConeMap x Y e N nY nE).Finite) (hfin₂ : (logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE').Finite)
    [IsDomain (logConeBase x Y e N nY nE)] [IsDomain (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE')]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)) (Fy : MonicSystem (MvPolynomial (LogConeVar a nE') (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE')) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) (hFy : IsLogConeSystem (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE' Fy) :
    Fy = F.map ((MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin a)) σ)).toRingHom.comp
        (MvPolynomial.map (Ideal.quotientMap _ (algebraMap D₁ D₂) hker.ge))) ∧
      ∀ i, (F.f i = Polynomial.X ^ F.deg ↔ Fy.f i = Polynomial.X ^ Fy.deg) := by
  have hR := logSpecialConeNm_reindex _ _ _ e' N nY _ nE' hV
  obtain ⟨Ψ, hΨX, hΨinl, hΨinr⟩ := hR
  have hkΨ := logSpecialConeNm_ker_eq Ψ
  have hker₀ : (logConeKer (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE).comap (algebraMap D₁ D₂) =
      logConeKer x Y e N nY nE := by
    change (RingHom.ker _).comap _ = RingHom.ker _
    rw [← hkΨ]
    exact hker
  have hkpr : (RingHom.ker (algebraMap D₂ (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE))).IsPrime := by
    rw [← hkΨ]
    exact (Ideal.Quotient.isDomain_iff_prime _).1 ‹_›
  haveI : IsDomain (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE) :=
    (Ideal.Quotient.isDomain_iff_prime _).2 hkpr
  let ρ : LogConeVar a nE ≃ LogConeVar a nE' := Equiv.sumCongr (Equiv.refl (Fin a)) σ
  have hρ : ∀ v, Ψ (logConeGen (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE v) = logConeGen (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE' (ρ v) := by
    rintro (j | j)
    · exact hΨinl j
    · exact hΨinr j (σ j) (hσ j).1 (hσ j).2
  have hr₁ := logGr_genericRank_baseChange x Y e N nY nE hker₀
  have hr₂ := logSpecialConeNm_rank _ _ _ e' N nY _ nE' Ψ ρ hρ
  have hdeg : Fy.deg = F.deg := by
    rw [hFy.deg_eq, hF.deg_eq]
    exact hr₂.trans hr₁
  let β := Ideal.quotientMap _ (algebraMap D₁ D₂) hker.ge
  have hβ : Function.Injective β := Ideal.quotientMap_injective' hker.le
  let φ := (MvPolynomial.rename ρ).toRingHom.comp (MvPolynomial.map β)
  have hφ : Function.Injective φ :=
    (MvPolynomial.rename_injective ρ ρ.injective).comp (MvPolynomial.map_injective β hβ)
  have h0 := logSpecialConeNm_flat (D₂ := D₂) x Y e N nY nE
  obtain ⟨θ₀, h0X, h0gen, h0C, h0span⟩ := h0
  let θ : logGr x Y e N nY nE →+* logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE' := Ψ.toAlgHom.toRingHom.comp θ₀
  have hθt : ∀ g, θ g = Ψ (θ₀ g) := fun _ => rfl
  have hθX : ∀ i, θ (logConeX x Y e N nY nE i) = logConeX (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE' i := by
    intro i
    rw [hθt, h0X, hΨX]
  have hθC : ∀ d : D₁, θ (algebraMap D₁ (logGr x Y e N nY nE) d) = algebraMap D₂ (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE') (algebraMap D₁ D₂ d) := by
    intro d
    rw [hθt, h0C, AlgEquiv.commutes]
  have hθmap : θ.comp (logConeMap x Y e N nY nE) = (logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE').comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
      show θ (logConeMap x Y e N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ d))) =
        logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE' (φ (MvPolynomial.C (Ideal.Quotient.mk _ d)))
      rw [logSpecialConeNm_map_C, hθC]
      simp only [φ, β, RingHom.comp_apply, MvPolynomial.map_C, Ideal.quotientMap_mk,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_C, logSpecialConeNm_map_C]
    · intro v
      show θ (logConeMap x Y e N nY nE (MvPolynomial.X v)) =
        logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE' (φ (MvPolynomial.X v))
      rw [logSpecialConeNm_map_X, hθt, h0gen, hρ]
      simp only [φ, RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.rename_X, logSpecialConeNm_map_X]
  letI : Algebra (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) := (logConeMap x Y e N nY nE).toAlgebra
  letI : Algebra (MvPolynomial (LogConeVar a nE') (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE')) (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE') := (logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE').toAlgebra
  haveI : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) := hfin₁
  haveI : Module.Finite (MvPolynomial (LogConeVar a nE') (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE')) (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE') := hfin₂
  have hθ : ∀ (r : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (g : logGr x Y e N nY nE),
      θ (algebraMap (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (logGr x Y e N nY nE) r * g) = algebraMap (MvPolynomial (LogConeVar a nE') (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE')) (logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE') (φ r) * θ g := by
    intro r g
    change θ (logConeMap x Y e N nY nE r * g) = logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE' (φ r) * θ g
    rw [map_mul, show θ (logConeMap x Y e N nY nE r) = logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE' (φ r) from
      RingHom.congr_fun hθmap r]
  have hspan : ∀ z : logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE', z ∈ Submodule.span (MvPolynomial (LogConeVar a nE') (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE')) (Set.range θ) := by
    intro z
    obtain ⟨w, rfl⟩ := Ψ.surjective z
    have hw := h0span w
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨g, rfl⟩ := hw
      exact Submodule.subset_span ⟨g, rfl⟩
    | zero =>
      rw [show Ψ 0 = 0 from Ψ.toLinearEquiv.map_zero]
      exact Submodule.zero_mem _
    | add w₁ w₂ _ _ h₁ h₂ =>
      rw [show Ψ (w₁ + w₂) = Ψ w₁ + Ψ w₂ from Ψ.toLinearEquiv.map_add w₁ w₂]
      exact Submodule.add_mem _ h₁ h₂
    | smul d w _ h =>
      have hdw : Ψ (d • w) = (MvPolynomial.C (Ideal.Quotient.mk _ d) : MvPolynomial (LogConeVar a nE') (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE')) • Ψ w := by
        rw [show Ψ (d • w) = d • Ψ w from Ψ.toLinearEquiv.map_smul d w, Algebra.smul_def d]
        change _ = logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE' (MvPolynomial.C (Ideal.Quotient.mk _ d)) * Ψ w
        rw [logSpecialConeNm_map_C]
      rw [hdw]
      exact Submodule.smul_mem _ _ h
  have hrank := hr₂.trans hr₁
  have hchar := genericRankCharpoly_eq φ hφ θ hθ hspan hrank
  have hf : ∀ i, Fy.f i = (F.f i).map φ := by
    intro i
    apply Polynomial.map_injective _ (IsFractionRing.injective (MvPolynomial (LogConeVar a nE') (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE')) (FractionRing (MvPolynomial (LogConeVar a nE') (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) e' N nY nE'))))
    rw [hFy.map_eq i, logSpecialConeNm_charpoly _ _ _ _ _ _ hfin₂, ← hθX i, hchar,
      ← logSpecialConeNm_charpoly _ _ _ _ _ _ hfin₁, ← hF.map_eq i, Polynomial.map_map,
      Polynomial.map_map]
    congr 1
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, IsFractionRing.lift_algebraMap]
  have hFy' : Fy = F.map φ := logSpecialConeNm_monic_ext hdeg hf
  refine ⟨hFy', fun i => ?_⟩
  rw [hFy', MonicSystem.map_f, MonicSystem.map_deg]
  constructor
  · intro h
    rw [h, Polynomial.map_pow, Polynomial.map_X]
  · intro h
    apply Polynomial.map_injective φ hφ
    rw [h, Polynomial.map_pow, Polynomial.map_X]

set_option maxHeartbeats 1000000 in

theorem logSpecialCone_map [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y) {m a f f' N : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    (u' : Fin f' → logCompletion (Localization.AtPrime y)) (nY : Fin a → ℕ) (n : Fin (logSupportIn e y).card → ℕ)
    (hn : ∀ k, 0 < n k)
    (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY (logExtendByZeroNat e y n))
    (hSy : IsLogConeData (e := logSubFamily e y) p₀ N₀ (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' N nY n) :
    ∃ (β : logConeBase x Y e N nY (logExtendByZeroNat e y n) →+* logConeBase (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n)
      (ρ : LogConeVar a (logExtendByZeroNat e y n) ≃ LogConeVar a n),
      Function.Injective β ∧
      (∀ d : D, β (Ideal.Quotient.mk _ d) =
        Ideal.Quotient.mk _ (algebraMap D (logCompletion (Localization.AtPrime y)) d)) ∧
      (∀ j, ρ (Sum.inl j) = Sum.inl j) ∧
      (∀ (j : {j : Fin s // 0 < logExtendByZeroNat e y n j}) (k : {k // 0 < n k}),
        ρ (Sum.inr j) = Sum.inr k ↔ (logSupportIn e y).orderEmbOfFin rfl k.1 = j.1) ∧
      ∀ [IsDomain (logConeBase x Y e N nY (logExtendByZeroNat e y n))] [IsDomain (logConeBase (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n)]
        (F : MonicSystem (MvPolynomial (LogConeVar a (logExtendByZeroNat e y n)) (logConeBase x Y e N nY (logExtendByZeroNat e y n))) (Fin m))
        (Fy : MonicSystem (MvPolynomial (LogConeVar a n) (logConeBase (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n)) (Fin m)),
        IsLogConeSystem x Y e N nY (logExtendByZeroNat e y n) F →
        IsLogConeSystem (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n Fy →
        Fy = F.map ((MvPolynomial.rename ρ).toRingHom.comp (MvPolynomial.map β)) ∧
          ∀ i, (F.f i = Polynomial.X ^ F.deg ↔ Fy.f i = Polynomial.X ^ Fy.deg) := by
  classical
  have hflat : Module.Flat D (logCompletion (Localization.AtPrime y)) :=
    Module.Flat.trans D (Localization.AtPrime y) (logCompletion (Localization.AtPrime y))
  have hV := logSpecialConeNm_vertex_eq (e := e) y x Y N nY n
  have hR := logSpecialConeNm_reindex _ _ _ _ N nY _ n hV
  obtain ⟨Ψ, hΨX, hΨinl, hΨinr⟩ := hR

  have hPprime := (logConeBase_equiv hS).1
  have hmax : ∀ d : D, algebraMap D (logCompletion (Localization.AtPrime y)) d ∈ maximalIdeal (logCompletion (Localization.AtPrime y)) → d ∈ y := by
    intro d hd
    by_contra hdy
    have hu : IsUnit (algebraMap D (Localization.AtPrime y) d) :=
      IsLocalization.map_units (Localization.AtPrime y) (⟨d, hdy⟩ : y.primeCompl)
    have hu' := hu.map (algebraMap (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)))
    rw [← IsScalarTower.algebraMap_apply] at hu'
    exact (IsLocalRing.mem_maximalIdeal _).1 hd hu'
  have hK₁ := logConeNc_ker_eq x Y e N nY (logExtendByZeroNat e y n) hS.N_pos hS.nY_pos
  have hK₂ := logConeNc_ker_eq (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (e j)) N nY (logExtendByZeroNat e y n) hS.N_pos hS.nY_pos
  have hPy : logConeKer x Y e N nY (logExtendByZeroNat e y n) ≤ y := by
    rw [hK₁, Ideal.span_le]
    rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · refine hmax _ ?_
      rw [← hSy.preLift.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    · refine hmax _ ?_
      rw [← hSy.preLift.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact (Finset.mem_filter.1 (logSpecialConeNm_ext_pos_mem hj)).2
  have hspanmap : Ideal.span (Set.range (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) ∪ Set.range (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) ∪
      {z | ∃ j, 0 < logExtendByZeroNat e y n j ∧ z = algebraMap D (logCompletion (Localization.AtPrime y)) (e j)}) =
      (Ideal.span (Set.range x ∪ Set.range Y ∪
        {z | ∃ j, 0 < logExtendByZeroNat e y n j ∧ z = e j})).map (algebraMap D (logCompletion (Localization.AtPrime y))) := by
    rw [Ideal.map_span]
    congr 1
    ext z
    simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, Set.image_union, Set.mem_image]
    constructor
    · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl ⟨x i, ⟨i, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨Y j, ⟨j, rfl⟩, rfl⟩)
      · exact Or.inr ⟨e j, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ((⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩) | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨i, rfl⟩)
      · exact Or.inl (Or.inr ⟨j, rfl⟩)
      · exact Or.inr ⟨j, hj, rfl⟩
  have hker₀ : (logConeKer (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (e j)) N nY (logExtendByZeroNat e y n)).comap (algebraMap D (logCompletion (Localization.AtPrime y))) =
      logConeKer x Y e N nY (logExtendByZeroNat e y n) := by
    have hloc : ((logConeKer x Y e N nY (logExtendByZeroNat e y n)).map
        (algebraMap D (Localization.AtPrime y))).comap (algebraMap D (Localization.AtPrime y)) =
        logConeKer x Y e N nY (logExtendByZeroNat e y n) :=
      IsLocalization.under_map_of_isPrime_disjoint y.primeCompl (Localization.AtPrime y) hPprime
        (by
          rw [Set.disjoint_left]
          intro d hd hdP
          exact hd (hPy hdP))
    haveI : Module.FaithfullyFlat (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    rw [hK₂, hspanmap, ← hK₁, IsScalarTower.algebraMap_eq D (Localization.AtPrime y) (logCompletion (Localization.AtPrime y)),
      ← Ideal.map_map, ← Ideal.comap_comap, Ideal.comap_map_eq_self_of_faithfullyFlat, hloc]
  have hkΨ := logSpecialConeNm_ker_eq Ψ
  have hker_y : (RingHom.ker (algebraMap (logCompletion (Localization.AtPrime y))
      (logGr (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n))).comap (algebraMap D (logCompletion (Localization.AtPrime y))) =
      RingHom.ker (algebraMap D (logGr x Y e N nY (logExtendByZeroNat e y n))) := by
    rw [hkΨ]
    exact hker₀
  let β : logConeBase x Y e N nY (logExtendByZeroNat e y n) →+* logConeBase (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n :=
    Ideal.quotientMap _ (algebraMap D (logCompletion (Localization.AtPrime y))) hker_y.ge
  have hβ : Function.Injective β := Ideal.quotientMap_injective' hker_y.le
  let ρ : LogConeVar a (logExtendByZeroNat e y n) ≃ LogConeVar a n :=
    Equiv.sumCongr (Equiv.refl _) (logSpecialConeNm_sigma e y n hn)
  have hσ : ∀ j : {j // 0 < logExtendByZeroNat e y n j},
      logExtendByZeroNat e y n j.1 = n (logSpecialConeNm_sigma e y n hn j).1 ∧
        algebraMap D (logCompletion (Localization.AtPrime y)) (e j.1) = logSubFamily e y (logSpecialConeNm_sigma e y n hn j).1 := by
    intro j
    refine ⟨logSpecialConeNm_ext_mem y n j.1 _, ?_⟩
    simp only [logSubFamily, logSpecialConeNm_sigma, Equiv.coe_fn_mk]
    rw [logSpecialConeNm_emb_symm]
  refine ⟨β, ρ, hβ, fun d => Ideal.quotientMap_mk, fun j => rfl, fun j k => ?_, ?_⟩
  · simp only [ρ, Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq, logSpecialConeNm_sigma,
      Equiv.coe_fn_mk, Subtype.ext_iff]
    constructor
    · intro h
      rw [← h, logSpecialConeNm_emb_symm]
    · intro h
      rw [OrderIso.symm_apply_eq]
      exact Subtype.ext (by rw [Finset.coe_orderIsoOfFin_apply, h])
  intro _ _ F Fy hF hFy
  exact logSpecialConeNm_core x Y e (logSubFamily e y) N nY (logExtendByZeroNat e y n) n hV (logSpecialConeNm_sigma e y n hn)
    hσ hker_y (logConeMap_finite hS) (logConeMap_finite hSy) F Fy hF hFy

end SpecialCone

section SpecialConeSeries

open MvPowerSeries

variable {R : Type*} [CommRing R] {σ : Type*}

private def logSpecialConeLevel (I : Ideal R) (n : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ α : σ →₀ ℕ, coeff α f ∈ I ^ (n - α.degree)}
  add_mem' := fun {f g} hf hg α => by
    rw [map_add]
    exact Ideal.add_mem _ (hf α) (hg α)
  zero_mem' := fun α => by simp
  smul_mem' := fun c f hf α => by
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
    refine Ideal.pow_le_pow_right ?_ (hf p.2)
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hd : α.degree = p.1.degree + p.2.degree := by rw [← h, map_add]
    omega

private theorem logSpecialConeLevel_mem {I : Ideal R} {n : ℕ} {f : MvPowerSeries σ R} :
    f ∈ (logSpecialConeLevel I n : Ideal (MvPowerSeries σ R)) ↔
      ∀ α : σ →₀ ℕ, coeff α f ∈ I ^ (n - α.degree) :=
  Iff.rfl

private theorem logSpecialConeLevel_mul (I : Ideal R) (a b : ℕ) :
    (logSpecialConeLevel I a : Ideal (MvPowerSeries σ R)) * logSpecialConeLevel I b ≤
      logSpecialConeLevel I (a + b) := by
  refine Ideal.mul_le.2 fun f hf g hg α => ?_
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun p hp => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hd : α.degree = p.1.degree + p.2.degree := by rw [← h, map_add]
  have hm := Ideal.mul_mem_mul (hf p.1) (hg p.2)
  rw [← pow_add] at hm
  exact Ideal.pow_le_pow_right (by omega) hm

private theorem logSpecialCone_decomp [Fintype σ] (f : MvPowerSeries σ R) :
    ∃ g : σ → MvPowerSeries σ R, f = C (constantCoeff f) + ∑ i, X i * g i ∧
      ∀ i (β : σ →₀ ℕ), coeff β (g i) = 0 ∨ coeff β (g i) = coeff (β + Finsupp.single i 1) f := by
  let _ : LinearOrder σ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  let G : σ → MvPowerSeries σ R := fun i β =>
    if (β + Finsupp.single i 1).support.min = ((i : σ) : WithTop σ) then
      coeff (β + Finsupp.single i 1) f else 0
  have hG : ∀ (i : σ) (β : σ →₀ ℕ), coeff β (G i) =
      if (β + Finsupp.single i 1).support.min = ((i : σ) : WithTop σ) then
        coeff (β + Finsupp.single i 1) f else 0 := fun i β => rfl
  refine ⟨G, ?_, fun i β => ?_⟩
  · ext α
    rw [map_add, map_sum, coeff_C]
    have hterm : ∀ i : σ, coeff α (X i * G i) =
        if Finsupp.single i 1 ≤ α ∧ α.support.min = ((i : σ) : WithTop σ) then coeff α f else 0 := by
      intro i
      rw [X_def, coeff_monomial_mul, one_mul]
      by_cases hle : Finsupp.single i 1 ≤ α
      · rw [if_pos hle, hG, tsub_add_cancel_of_le hle]
        by_cases hmin : α.support.min = ((i : σ) : WithTop σ)
        · rw [if_pos hmin, if_pos ⟨hle, hmin⟩]
        · rw [if_neg hmin, if_neg fun h => hmin h.2]
      · rw [if_neg hle, if_neg fun h => hle h.1]
    simp_rw [hterm]
    by_cases hα : α = 0
    · subst hα
      simp [coeff_zero_eq_constantCoeff_apply]
    · rw [if_neg hα, zero_add]
      have hne : α.support.Nonempty := Finsupp.support_nonempty_iff.2 hα
      rw [Finset.sum_eq_single (α.support.min' hne)]
      · have hmem : α.support.min' hne ∈ α.support := Finset.min'_mem _ _
        have hle : Finsupp.single (α.support.min' hne) 1 ≤ α := by
          intro j
          by_cases hj : j = α.support.min' hne
          · subst hj
            simp only [Finsupp.single_eq_same]
            exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hmem)
          · simp [Ne.symm hj]
        rw [if_pos ⟨hle, (Finset.coe_min' hne).symm⟩]
      · intro i _ hi
        rw [if_neg]
        rintro ⟨-, h⟩
        rw [← Finset.coe_min' hne] at h
        exact hi (WithTop.coe_injective h).symm
      · intro h
        exact absurd (Finset.mem_univ _) h
  · rw [hG]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem logSpecialConeLevel_le [Fintype σ] (I : Ideal R) (n : ℕ) :
    (logSpecialConeLevel I n : Ideal (MvPowerSeries σ R)) ≤
      (Ideal.map (C (σ := σ)) I ⊔ Ideal.span (Set.range (X : σ → MvPowerSeries σ R))) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf
    obtain ⟨g, hfg, hg⟩ := logSpecialCone_decomp f
    rw [hfg]
    refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun i _ => ?_)
    · have hc : constantCoeff f ∈ I ^ (n + 1) := by
        have := hf 0
        simpa [coeff_zero_eq_constantCoeff_apply] using this
      have h1 : C (σ := σ) (constantCoeff f) ∈ (Ideal.map (C (σ := σ)) I) ^ (n + 1) := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hc
      exact Ideal.pow_right_mono le_sup_left (n + 1) h1
    · rw [pow_succ']
      refine Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)) (ih fun β => ?_)
      rcases hg i β with h | h
      · rw [h]; exact Ideal.zero_mem _
      · rw [h]
        have := hf (β + Finsupp.single i 1)
        rwa [map_add, Finsupp.degree_single,
          show n + 1 - (β.degree + 1) = n - β.degree by omega] at this

private theorem logSpecialCone_pow_le_level (J : Ideal (MvPowerSeries σ R)) (m : Ideal R)
    (hJ : ∀ f ∈ J, constantCoeff f ∈ m) (n : ℕ) :
    J ^ n ≤ logSpecialConeLevel m n := by
  have h1 : J ≤ logSpecialConeLevel m 1 := by
    intro f hf α
    by_cases hα : α = 0
    · subst hα
      simpa [coeff_zero_eq_constantCoeff_apply] using hJ f hf
    · have : α.degree ≠ 0 := fun h => hα ((Finsupp.degree_eq_zero_iff α).1 h)
      rw [show 1 - α.degree = 0 by omega]
      simp
  induction n with
  | zero => intro f _ α; simp
  | succ n ih =>
    rw [pow_succ', add_comm]
    exact (Ideal.mul_mono h1 ih).trans (logSpecialConeLevel_mul m 1 n)

private theorem logSpecialCone_mem_max {B : Type*} [CommRing B] [IsLocalRing B]
    (f : MvPowerSeries σ B) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ B) ↔
      constantCoeff f ∈ IsLocalRing.maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, isUnit_iff_constantCoeff]

private theorem logSpecialCone_mem_prime [Fintype σ] (p : Ideal R) (f : MvPowerSeries σ R) :
    f ∈ Ideal.map (C (σ := σ)) p ⊔ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ↔
      constantCoeff f ∈ p := by
  constructor
  · intro hf
    have hle : Ideal.map (C (σ := σ)) p ⊔ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ≤
        p.comap (constantCoeff (σ := σ) (R := R)) := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun c hc => ?_) (Ideal.span_le.2 ?_)
      · simpa using hc
      · rintro _ ⟨i, rfl⟩
        simp
    exact hle hf
  · intro hc
    obtain ⟨g, hfg, -⟩ := logSpecialCone_decomp f
    rw [hfg]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hc))
      (Ideal.sum_mem _ fun i _ => Ideal.mem_sup_right ?_)
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem logSpecialCone_le_const [Fintype σ] {n : ℕ} {α : σ →₀ ℕ} (hα : α.degree < n) :
    α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => n) := by
  rw [Finset.mem_Iic]
  intro i
  rw [Finsupp.coe_equivFunOnFinite_symm]
  exact ((Finsupp.le_degree i α).trans hα.le)

private theorem logSpecialCone_series_completion {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing B] [Fintype σ] (β : A →+* B) (p : Ideal A)
    (hβ : MonicSystem.IsCompletionAtPrime (IsLocalRing.maximalIdeal B) p β) :
    MonicSystem.IsCompletionAtPrime (IsLocalRing.maximalIdeal (MvPowerSeries σ B))
      (Ideal.map (C (σ := σ)) p ⊔ Ideal.span (Set.range (X : σ → MvPowerSeries σ A)))
      (MvPowerSeries.map β) := by
  have hp : p.IsPrime := by
    rw [← hβ.1]
    exact Ideal.comap_isPrime _ _
  have hmaxle : ∀ k : ℕ, (logSpecialConeLevel (IsLocalRing.maximalIdeal B) k :
      Ideal (MvPowerSeries σ B)) ≤ IsLocalRing.maximalIdeal (MvPowerSeries σ B) ^ k := by
    intro k
    refine (logSpecialConeLevel_le _ k).trans (Ideal.pow_right_mono (sup_le ?_ ?_) k)
    · refine Ideal.map_le_iff_le_comap.2 fun c hc => ?_
      rw [Ideal.mem_comap, logSpecialCone_mem_max]
      simpa using hc
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, logSpecialCone_mem_max]
      simp
  have hθc : ∀ f : MvPowerSeries σ A,
      MvPowerSeries.map β f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ B) ↔
        f ∈ Ideal.map (C (σ := σ)) p ⊔ Ideal.span (Set.range (X : σ → MvPowerSeries σ A)) := by
    intro f
    rw [logSpecialCone_mem_max, constantCoeff_map, logSpecialCone_mem_prime, ← hβ.1,
      Ideal.mem_comap]
  refine ⟨Ideal.ext hθc, fun n => ⟨fun Y => ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩⟩
  ·
    choose a s hs using fun α : σ →₀ ℕ => (hβ.2 n).1 (coeff α Y)
    set F := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => n) with hF
    refine ⟨∑ α ∈ F, monomial α ((∏ γ ∈ F.erase α, s γ) * a α), C (∏ α ∈ F, s α), ?_, ?_⟩
    · rw [logSpecialCone_mem_prime, constantCoeff_C]
      exact fun h => by
        obtain ⟨α, -, hα⟩ := hp.prod_mem_iff.1 h
        exact (hs α).1 hα
    · refine hmaxle n fun α => ?_
      rw [map_sub, map_C, coeff_C_mul, map_sum, map_sum]
      simp only [map_monomial, coeff_monomial]
      by_cases hα : α ∈ F
      · rw [Finset.sum_eq_single α (fun γ _ hγ => if_neg (Ne.symm hγ)) (fun h => absurd hα h),
          if_pos rfl, ← Finset.mul_prod_erase F s hα, map_mul β, map_mul β, mul_comm (β (s α)),
          mul_assoc, ← mul_sub]
        exact Ideal.pow_le_pow_right (Nat.sub_le _ _) (Ideal.mul_mem_left _ _ (hs α).2)
      · have hdeg : n ≤ α.degree := by
          by_contra h
          exact hα (logSpecialCone_le_const (not_le.1 h))
        rw [show n - α.degree = 0 by omega]
        simp
  ·
    have hlev := logSpecialCone_pow_le_level (IsLocalRing.maximalIdeal (MvPowerSeries σ B))
      (IsLocalRing.maximalIdeal B) (fun g hg => (logSpecialCone_mem_max g).1 hg) n hf
    choose t ht using fun α : σ →₀ ℕ =>
      ((hβ.2 (n - α.degree)).2 (coeff α f)).1 (by simpa [coeff_map] using hlev α)
    set F := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => n) with hF
    refine ⟨C (∏ α ∈ F, t α), ?_, ?_⟩
    · rw [logSpecialCone_mem_prime, constantCoeff_C]
      exact fun h => by
        obtain ⟨α, -, hα⟩ := hp.prod_mem_iff.1 h
        exact (ht α).1 hα
    · refine logSpecialConeLevel_le p n fun α => ?_
      rw [coeff_C_mul]
      by_cases hα : α ∈ F
      · rw [← Finset.mul_prod_erase F t hα, mul_comm (t α), mul_assoc]
        exact Ideal.mul_mem_left _ _ (ht α).2
      · have hdeg : n ≤ α.degree := by
          by_contra h
          exact hα (logSpecialCone_le_const (not_le.1 h))
        rw [show n - α.degree = 0 by omega]
        simp
  ·
    rintro ⟨s, hs, hsf⟩
    have hu : IsUnit (MvPowerSeries.map β s) := by
      by_contra hnu
      exact hs ((hθc s).1 ((IsLocalRing.mem_maximalIdeal _).2 hnu))
    have hle : (Ideal.map (C (σ := σ)) p ⊔ Ideal.span (Set.range (X : σ → MvPowerSeries σ A))) ^ n ≤
        (IsLocalRing.maximalIdeal (MvPowerSeries σ B) ^ n).comap (MvPowerSeries.map β) :=
      (Ideal.pow_right_mono (fun g hg => (hθc g).2 hg) n).trans (Ideal.le_comap_pow _ n)
    have h2 := hle hsf
    rw [Ideal.mem_comap, map_mul] at h2
    exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h2

private theorem logSpecialCone_mem_map_equiv {V V' : Type*} [CommRing V] [CommRing V'] (α : V ≃+* V')
    (I : Ideal V) (z : V') : z ∈ I.map (α : V →+* V') ↔ α.symm z ∈ I := by
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap]

private theorem logSpecialCone_map_maximalIdeal {V V' : Type*} [CommRing V] [CommRing V']
    [IsLocalRing V] [IsLocalRing V'] (α : V ≃+* V') :
    (IsLocalRing.maximalIdeal V).map (α : V →+* V') = IsLocalRing.maximalIdeal V' := by
  ext z
  rw [logSpecialCone_mem_map_equiv, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, mem_nonunits_iff, ← isUnit_map_iff α, RingEquiv.apply_symm_apply]

private theorem logSpecialCone_completion_transport {V V' W W' : Type*} [CommRing V] [CommRing V']
    [CommRing W] [CommRing W'] {m : Ideal W} {q : Ideal V} {θ : V →+* W}
    (h : MonicSystem.IsCompletionAtPrime m q θ) (α : V ≃+* V') (γ : W ≃+* W') :
    MonicSystem.IsCompletionAtPrime (m.map (γ : W →+* W')) (q.map (α : V →+* V'))
      ((γ : W →+* W').comp (θ.comp (α.symm : V' →+* V))) := by
  have hpow : ∀ (I : Ideal W) (k : ℕ) (z : W'), z ∈ (I.map (γ : W →+* W')) ^ k ↔ γ.symm z ∈ I ^ k := by
    intro I k z
    rw [← Ideal.map_pow, logSpecialCone_mem_map_equiv]
  have hpowq : ∀ (I : Ideal V) (k : ℕ) (z : V'), z ∈ (I.map (α : V →+* V')) ^ k ↔ α.symm z ∈ I ^ k := by
    intro I k z
    rw [← Ideal.map_pow, logSpecialCone_mem_map_equiv]
  refine ⟨?_, fun n => ⟨fun z => ?_, fun z => ?_⟩⟩
  · ext v
    rw [Ideal.mem_comap, logSpecialCone_mem_map_equiv, logSpecialCone_mem_map_equiv]
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
    rw [← Ideal.mem_comap, h.1]
  · obtain ⟨a, s, hs, hm⟩ := (h.2 n).1 (γ.symm z)
    refine ⟨α a, α s, ?_, ?_⟩
    · rwa [logSpecialCone_mem_map_equiv, RingEquiv.symm_apply_apply]
    · rw [hpow]
      simpa [map_sub, map_mul] using hm
  · have key := (h.2 n).2 (α.symm z)
    rw [hpow]
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
    rw [key]
    constructor
    · rintro ⟨s, hs, hsz⟩
      refine ⟨α s, ?_, ?_⟩
      · rwa [logSpecialCone_mem_map_equiv, RingEquiv.symm_apply_apply]
      · rw [hpowq, map_mul, RingEquiv.symm_apply_apply]
        exact hsz
    · rintro ⟨s, hs, hsz⟩
      refine ⟨α.symm s, ?_, ?_⟩
      · rwa [logSpecialCone_mem_map_equiv] at hs
      · rw [hpowq, map_mul] at hsz
        exact hsz

private theorem logSpecialCone_completion_transport_series {V V' W : Type*} [CommRing V] [CommRing V']
    [CommRing W] [IsLocalRing W] {τ' κ' : Type*} [Field κ'] {q : Ideal V} {θ : V →+* W}
    (h : MonicSystem.IsCompletionAtPrime (IsLocalRing.maximalIdeal W) q θ) (α : V ≃+* V')
    (γ : W ≃+* MvPowerSeries τ' κ') :
    MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ' κ') (q.map (α : V →+* V'))
      ((γ : W →+* MvPowerSeries τ' κ').comp (θ.comp (α.symm : V' →+* V))) := by
  have h' := logSpecialCone_completion_transport h α γ
  rwa [logSpecialCone_map_maximalIdeal γ, ← seriesMaximalIdeal_eq] at h'

private theorem logSpecialCone_quot_mem_max {E : Type*} [CommRing E] [IsLocalRing E] {Q : Ideal E}
    (hQ : Q ≤ IsLocalRing.maximalIdeal E) [IsLocalRing (E ⧸ Q)] (w : E) :
    Ideal.Quotient.mk Q w ∈ IsLocalRing.maximalIdeal (E ⧸ Q) ↔ w ∈ IsLocalRing.maximalIdeal E := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, not_iff_not]
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨v', rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk Q), Ideal.Quotient.eq] at hv
    have h1 : w * v' ∉ IsLocalRing.maximalIdeal E := fun h => by
      have := Ideal.sub_mem _ h (hQ hv)
      rw [sub_sub_cancel] at this
      exact (IsLocalRing.maximalIdeal.isMaximal E).ne_top ((Ideal.eq_top_iff_one _).2 this)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at h1
    exact isUnit_of_mul_isUnit_left h1
  · intro hu
    exact hu.map _

private theorem logSpecialCone_quot_max_pow {E : Type*} [CommRing E] [IsLocalRing E] {Q : Ideal E}
    (hQ : Q ≤ IsLocalRing.maximalIdeal E) [IsLocalRing (E ⧸ Q)] (k : ℕ) :
    IsLocalRing.maximalIdeal (E ⧸ Q) ^ k = (IsLocalRing.maximalIdeal E ^ k).map (Ideal.Quotient.mk Q) := by
  rw [Ideal.map_pow]
  congr 1
  ext z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [logSpecialCone_quot_mem_max hQ, Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 hQ]

private theorem logSpecialCone_quot_completion {D E : Type*} [CommRing D] [CommRing E]
    [IsLocalRing E] {ι : D →+* E} {y : Ideal D}
    (hι : MonicSystem.IsCompletionAtPrime (IsLocalRing.maximalIdeal E) y ι) {P : Ideal D}
    (hPy : P ≤ y) {Q : Ideal E} (hQ : Q = P.map ι) [IsLocalRing (E ⧸ Q)]
    (β : D ⧸ P →+* E ⧸ Q) (hβ : ∀ d, β (Ideal.Quotient.mk P d) = Ideal.Quotient.mk Q (ι d)) :
    MonicSystem.IsCompletionAtPrime (IsLocalRing.maximalIdeal (E ⧸ Q)) (y.map (Ideal.Quotient.mk P))
      β := by
  have hy : y.IsPrime := by
    rw [← hι.1]
    exact Ideal.comap_isPrime _ _
  have hmax : ∀ d, ι d ∈ IsLocalRing.maximalIdeal E ↔ d ∈ y := fun d => by
    rw [← Ideal.mem_comap, hι.1]
  have hQmax : Q ≤ IsLocalRing.maximalIdeal E := by
    rw [hQ, Ideal.map_le_iff_le_comap]
    intro d hd
    exact (hmax d).2 (hPy hd)
  have hybar : ∀ d, Ideal.Quotient.mk P d ∈ y.map (Ideal.Quotient.mk P) ↔ d ∈ y := fun d => by
    rw [Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 hPy]
  have hunit : ∀ d, d ∉ y → IsUnit (Ideal.Quotient.mk Q (ι d)) := fun d hd => by
    by_contra hnu
    exact hd ((hmax d).1 ((logSpecialCone_quot_mem_max hQmax _).1
      ((IsLocalRing.mem_maximalIdeal _).2 hnu)))
  refine ⟨?_, fun k => ⟨fun z => ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩⟩
  · ext z
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.mem_comap, hβ, logSpecialCone_quot_mem_max hQmax, hmax, hybar]
  · obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, s, hs, hm⟩ := (hι.2 k).1 w
    refine ⟨Ideal.Quotient.mk P a, Ideal.Quotient.mk P s, (hybar s).not.2 hs, ?_⟩
    rw [hβ, hβ, ← map_mul, ← map_sub, logSpecialCone_quot_max_pow hQmax]
    exact Ideal.mem_map_of_mem _ hm
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hβ, logSpecialCone_quot_max_pow hQmax, Ideal.mem_quotient_iff_mem_sup, hQ] at hz
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hz
    obtain ⟨N', c, g, hcg⟩ := Submodule.mem_span_set'.1
      (show v ∈ Ideal.span (ι '' (P : Set D)) by rwa [← Ideal.map_span, Ideal.span_eq])
    choose p hp hpg using fun i => (g i).2
    choose a' s' hs' hm' using fun i => (hι.2 k).1 (c i)
    set S := ∏ i, s' i with hS
    have hSy : S ∉ y := fun h => by
      obtain ⟨i, -, hi⟩ := hy.prod_mem_iff.1 h
      exact hs' i hi
    have hdiff : ι (S * a - ∑ i, (∏ j ∈ Finset.univ.erase i, s' j) * a' i * p i) ∈
        IsLocalRing.maximalIdeal E ^ k := by
      have e1 : ι (S * a) = ι S * u + ∑ i, ι S * c i * ι (p i) := by
        rw [map_mul, ← huv, ← hcg, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, ← hpg i, mul_assoc]
      rw [map_sub, e1, map_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu) (Ideal.sum_mem _ fun i _ => ?_)
      rw [hS, ← Finset.mul_prod_erase _ s' (Finset.mem_univ i), map_mul, map_mul, map_mul,
        show ∀ A B C Dd F : E, A * B * C * Dd - B * F * Dd = B * Dd * (A * C - F) from
          fun _ _ _ _ _ => by ring]
      exact Ideal.mul_mem_left _ _ (hm' i)
    obtain ⟨t, ht, htm⟩ := ((hι.2 k).2 _).1 hdiff
    refine ⟨Ideal.Quotient.mk P (t * S), (hybar _).not.2 fun h => ?_, ?_⟩
    · rcases hy.mem_or_mem h with h | h
      · exact ht h
      · exact hSy h
    · rw [← map_mul, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup]
      have hsum : ∑ i, (∏ j ∈ Finset.univ.erase i, s' j) * a' i * p i ∈ P :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hp i)
      have : t * (S * a - ∑ i, (∏ j ∈ Finset.univ.erase i, s' j) * a' i * p i) +
          t * ∑ i, (∏ j ∈ Finset.univ.erase i, s' j) * a' i * p i ∈ y ^ k ⊔ P :=
        Ideal.add_mem _ (Ideal.mem_sup_left htm) (Ideal.mem_sup_right (Ideal.mul_mem_left _ t hsum))
      rwa [mul_sub, sub_add_cancel, ← mul_assoc] at this
  · rintro ⟨t, ht, htz⟩
    obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup] at htz
    obtain ⟨w, hw, p, hp, hwp⟩ := Submodule.mem_sup.1 htz
    have ht' : t' ∉ y := (hybar t').not.1 ht
    have h1 : β (Ideal.Quotient.mk P (t' * a)) ∈ IsLocalRing.maximalIdeal (E ⧸ Q) ^ k := by
      rw [hβ, ← hwp, map_add, map_add, logSpecialCone_quot_max_pow hQmax]
      have hp' : Ideal.Quotient.mk Q (ι p) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, hQ]
        exact Ideal.mem_map_of_mem _ hp
      rw [hp', add_zero]
      refine Ideal.mem_map_of_mem _ (((hι.2 k).2 w).2 ⟨1, fun h => ?_, by rwa [one_mul]⟩)
      exact (hy.ne_top) ((Ideal.eq_top_iff_one _).2 h)
    rw [map_mul (Ideal.Quotient.mk P), map_mul β, hβ] at h1
    exact (Ideal.unit_mul_mem_iff_mem _ (hunit t' ht')).1 h1

end SpecialConeSeries

section SpecialConeLocal

private theorem logSpecialCone_localCompletion {D : Type u} [CommRing D] [IsNoetherianRing D]
    (y : Ideal D) [y.IsPrime] :
    MonicSystem.IsCompletionAtPrime (maximalIdeal (logCompletion (Localization.AtPrime y))) y
      (algebraMap D (logCompletion (Localization.AtPrime y))) := by
  set O := Localization.AtPrime y
  have : IsNoetherianRing O := IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  have hloc := LocalInvariant.isLocalCompletion_adicCompletion O
  have hι : ∀ d : D, algebraMap D (logCompletion O) d =
      algebraMap O (logCompletion O) (algebraMap D O d) := fun d =>
    IsScalarTower.algebraMap_apply D O (logCompletion O) d
  have hmaxO : maximalIdeal O = y.map (algebraMap D O) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal y O).symm
  have hlocmem : ∀ (a : D) (k : ℕ), algebraMap D O a ∈ maximalIdeal O ^ k ↔
      ∃ s ∉ y, s * a ∈ y ^ k := by
    intro a k
    rw [hmaxO, ← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff y.primeCompl O]
    constructor
    · rintro ⟨⟨⟨i, hi⟩, ⟨m, hm⟩⟩, h⟩
      rw [← map_mul] at h
      obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists y.primeCompl O).1 h
      refine ⟨c * m, fun h' => ?_, ?_⟩
      · rcases Ideal.IsPrime.mem_or_mem ‹y.IsPrime› h' with h'' | h''
        · exact hc h''
        · exact hm h''
      · have : c * (a * m) = c * i := hc'
        rw [show c * m * a = c * (a * m) by ring, this]
        exact Ideal.mul_mem_left _ _ hi
    · rintro ⟨s, hs, hsa⟩
      refine ⟨⟨⟨s * a, hsa⟩, ⟨s, hs⟩⟩, ?_⟩
      simp only
      rw [← map_mul, mul_comm]
  refine ⟨?_, fun k => ⟨fun z => ?_, fun a => ?_⟩⟩
  · ext d
    rw [Ideal.mem_comap, hι, ← Ideal.mem_comap, ← pow_one (maximalIdeal (logCompletion O)),
      hloc.comap_pow 1, hlocmem]
    constructor
    · rintro ⟨s, hs, hsd⟩
      rcases Ideal.IsPrime.mem_or_mem ‹y.IsPrime› (by simpa using hsd) with h | h
      · exact absurd h hs
      · exact h
    · intro hd
      exact ⟨1, fun h => Ideal.IsPrime.ne_top ‹y.IsPrime› ((Ideal.eq_top_iff_one _).2 h),
        by simpa using hd⟩
  · obtain ⟨o, ho⟩ := hloc.surjective_mod_pow k z
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl o
    refine ⟨a, s, s.2, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq] at ho
    have hspec := IsLocalization.mk'_spec O a s
    rw [hι, hι, ← hspec, map_mul, mul_comm (algebraMap O _ (IsLocalization.mk' O a s)),
      ← mul_sub, ← neg_sub]
    exact Ideal.mul_mem_left _ _ ((Ideal.neg_mem_iff _).2 ho)
  · rw [hι, ← Ideal.mem_comap, hloc.comap_pow k, hlocmem]

end SpecialConeLocal

section SpecialConeCore

universe v

open IsLocalRing

private theorem logSpecialCone_transfer_core {A Ay : Type v} [CommRing A] [CommRing Ay] [IsLocalRing Ay]
    {Ng : ℕ} [NeZero Ng] (g : Gauge Ng) {p : ℕ} [Fact p.Prime] (hgp : g.Good p) (β : A →+* Ay)
    (ybar : Ideal A) (hB0 : MonicSystem.IsCompletionAtPrime (maximalIdeal Ay) ybar β)
    {κ : Type v} [Field κ] [CharP κ p] {r : ℕ} (αA : A ≃+* MvPowerSeries (Fin r) κ)
    (hpAy : ((p : ℕ) : Ay) = 0) {σ ι : Type} [Fintype σ] [Finite ι]
    (hcard : Fintype.card σ + r + 1 ≤ Ng) (hy : ringKrullDim (A ⧸ ybar) = 1 ∨ ybar = ⊥)
    (G : MonicSystem (MvPowerSeries σ A) ι) :
    logSystemInv g G ≤ logSystemInv g (G.map (MvPowerSeries.map β)) := by
  classical
  have hK := logSpecialCone_series_completion (σ := σ) β ybar hB0
  let Φ : MvPowerSeries σ A ≃+* MvPowerSeries (σ ⊕ Fin r) κ :=
    (RingEquiv.ofRingHom (MvPowerSeries.map αA.toRingHom) (MvPowerSeries.map αA.symm.toRingHom)
      (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp)
      (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp)).trans
      (coneStratumCurryEquiv σ (Fin r) κ)
  have hcardσ : Fintype.card (σ ⊕ Fin r) + 1 ≤ Ng := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hcard
  unfold logSystemInv
  refine le_iInf fun κ' => le_iInf fun hκ' => le_iInf fun τ' => le_iInf fun hτ' => le_iInf fun Φy => ?_
  refine iInf_le_of_le κ (iInf_le_of_le inferInstance (iInf_le_of_le (σ ⊕ Fin r)
    (iInf_le_of_le inferInstance (iInf_le_of_le Φ ?_))))
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe]
  have e1 := MonicSystem.map_map G (MvPowerSeries.map β) (Φy : MvPowerSeries σ Ay →+* MvPowerSeries τ' κ')
  have e2 := MonicSystem.map_map G (Φ : MvPowerSeries σ A →+* MvPowerSeries (σ ⊕ Fin r) κ)
    ((Φy : MvPowerSeries σ Ay →+* MvPowerSeries τ' κ').comp ((MvPowerSeries.map β).comp
      (Φ.symm : MvPowerSeries (σ ⊕ Fin r) κ →+* MvPowerSeries σ A)))
  have e3 : ((Φy : MvPowerSeries σ Ay →+* MvPowerSeries τ' κ').comp ((MvPowerSeries.map β).comp
      (Φ.symm : MvPowerSeries (σ ⊕ Fin r) κ →+* MvPowerSeries σ A))).comp
      (Φ : MvPowerSeries σ A →+* MvPowerSeries (σ ⊕ Fin r) κ) =
      (Φy : MvPowerSeries σ Ay →+* MvPowerSeries τ' κ').comp (MvPowerSeries.map β) :=
    RingHom.ext fun z => by simp
  rw [e1.trans ((congrArg G.map e3).symm.trans e2.symm)]
  have hT := logSpecialCone_completion_transport_series hK Φ Φy
  have : CharP κ' p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    have h3 : ((p : ℕ) : MvPowerSeries σ Ay) = 0 := by
      rw [← map_natCast (MvPowerSeries.C (σ := σ) (R := Ay)), hpAy, map_zero]
    have h2 := congrArg Φy h3
    rw [map_natCast, map_zero] at h2
    have h1 : (MvPowerSeries.C ((p : ℕ) : κ') : MvPowerSeries τ' κ') = MvPowerSeries.C 0 := by
      rw [map_natCast, map_zero]
      exact h2
    exact MvPowerSeries.C_injective h1
  rcases hy with h1 | h0
  · have hq0 : (Ideal.map (MvPowerSeries.C (σ := σ)) ybar ⊔
        Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ A))).IsPrime := by
      rw [← hK.1]
      exact Ideal.comap_isPrime _ _
    have : ((Ideal.map (MvPowerSeries.C (σ := σ)) ybar ⊔
        Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ A))).map
        (Φ : MvPowerSeries σ A →+* MvPowerSeries (σ ⊕ Fin r) κ)).IsPrime :=
      Ideal.map_isPrime_of_equiv _
    have hsurj : Function.Surjective ((Ideal.Quotient.mk ybar).comp
        (MvPowerSeries.constantCoeff (σ := σ) (R := A))) := by
      intro z
      obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨MvPowerSeries.C a0, by simp⟩
    have hker : RingHom.ker ((Ideal.Quotient.mk ybar).comp
        (MvPowerSeries.constantCoeff (σ := σ) (R := A))) =
        Ideal.map (MvPowerSeries.C (σ := σ)) ybar ⊔
          Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ A)) := by
      ext z
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        logSpecialCone_mem_prime]
    have hdim : ringKrullDim (MvPowerSeries (σ ⊕ Fin r) κ ⧸ (Ideal.map (MvPowerSeries.C (σ := σ)) ybar ⊔
        Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ A))).map
        (Φ : MvPowerSeries σ A →+* MvPowerSeries (σ ⊕ Fin r) κ)) = 1 := by
      rw [← ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ Φ rfl),
        ← ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hker).symm.trans
          (RingHom.quotientKerEquivOfSurjective hsurj)).symm, h1]
    exact MonicSystem.sc1_inv_le _ g hgp hcardσ _ hdim _ hT
  · have hspan : (Ideal.map (MvPowerSeries.C (σ := σ)) ybar ⊔
        Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ A))).map
        (Φ : MvPowerSeries σ A →+* MvPowerSeries (σ ⊕ Fin r) κ) =
        Ideal.span (MvPowerSeries.X '' Set.range (Sum.inl : σ → σ ⊕ Fin r)) := by
      rw [h0, Ideal.map_bot, bot_sup_eq, Ideal.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨Sum.inl i, ⟨i, rfl⟩, by simp [Φ, coneStratumCurryEquiv_X]⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨MvPowerSeries.X i, ⟨i, rfl⟩, by simp [Φ, coneStratumCurryEquiv_X]⟩
    rw [hspan] at hT
    exact logTransfer_vars g hgp hcardσ _ (Set.range Sum.inl) _ hT

end SpecialConeCore

section SpecialConeTransfer

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

private theorem logSpecialCone_extNat_pos_iff (y : Ideal D) {n : Fin (logSupportIn e y).card → ℕ}
    (hn : ∀ k, 0 < n k) (j : Fin s) : 0 < logExtendByZeroNat e y n j ↔ e j ∈ y := by
  by_cases hj : j ∈ logSupportIn e y
  · simp only [logExtendByZeroNat, dif_pos hj, hn, true_iff]
    simpa [logSupportIn] using hj
  · simp only [logExtendByZeroNat, dif_neg hj, lt_irrefl, false_iff]
    simpa [logSupportIn] using hj

theorem logSpecialCone_transfer [NeZero N₀] (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p)
    [IsNoetherianRing D] (hD : IsLogGerm D e p₀ N₀) (y : Ideal D) [y.IsPrime]
    (hJ : ∃ j, e j ∈ y) {m a f f' N : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    (u' : Fin f' → logCompletion (Localization.AtPrime y)) (nY : Fin a → ℕ) (n : Fin (logSupportIn e y).card → ℕ)
    (hn : ∀ k, 0 < n k)
    (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY (logExtendByZeroNat e y n))
    (hSy : IsLogConeData (e := logSubFamily e y) p₀ N₀ (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) u' N nY n)
    (hy : ringKrullDim (D ⧸ y) = 1 ∨
      y = Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, e j ∈ y ∧ z = e j}))
    (β : logConeBase x Y e N nY (logExtendByZeroNat e y n) →+* logConeBase (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n)
    (hβ : ∀ d : D, β (Ideal.Quotient.mk _ d) = Ideal.Quotient.mk _ (algebraMap D (logCompletion (Localization.AtPrime y)) d))
    [Nontrivial (logConeBase (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n)]
    {σ ι : Type} [Fintype σ] [Finite ι] (hσ : Fintype.card σ ≤ a + (logSupportIn e y).card)
    (G : MonicSystem (MvPowerSeries σ (logConeBase x Y e N nY (logExtendByZeroNat e y n))) ι) :
    logSystemInv g G ≤ logSystemInv g (G.map (MvPowerSeries.map β)) := by
  classical
  have hpos : ∀ j, 0 < (logExtendByZeroNat e y n) j ↔ e j ∈ y := logSpecialCone_extNat_pos_iff y hn
  obtain ⟨j₀, hj₀⟩ := hJ
  obtain ⟨p, hpdef⟩ : ∃ p, ringChar (ResidueField D) = p := ⟨_, rfl⟩
  have : Fact p.Prime := ⟨hpdef ▸ hD.prime_residueChar⟩
  have hgp : g.Good p := hpdef ▸ hg _ hD.le_residueChar
  have hloc := logSpecialCone_localCompletion (D := D) y

  have hP : RingHom.ker (algebraMap D (logGr x Y e N nY (logExtendByZeroNat e y n))) =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < (logExtendByZeroNat e y n) j ∧ z = e j}) := logConeKer_eq hS
  have hPy : RingHom.ker (algebraMap (logCompletion (Localization.AtPrime y)) (logGr (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n)) =
      Ideal.span (Set.range (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) ∪ Set.range (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) ∪
        {z | ∃ k, 0 < n k ∧ z = logSubFamily e y k}) := logConeKer_eq hSy
  have hmaxy : ∀ d : D, algebraMap D (logCompletion (Localization.AtPrime y)) d ∈ maximalIdeal (logCompletion (Localization.AtPrime y)) ↔ d ∈ y := fun d => by
    rw [← Ideal.mem_comap, hloc.1]
  have hgen : ∀ z ∈ Set.range (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) ∪ Set.range (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) ∪
      Set.range u' ∪ Set.range (logSubFamily e y), z ∈ maximalIdeal (logCompletion (Localization.AtPrime y)) := by
    intro z hz
    rw [← hSy.preLift.1]
    exact Ideal.subset_span hz
  have hPle : RingHom.ker (algebraMap D (logGr x Y e N nY (logExtendByZeroNat e y n))) ≤ y := by
    rw [hP, Ideal.span_le]
    rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact (hmaxy _).1 (hgen _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
    · exact (hmaxy _).1 (hgen _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
    · exact (hpos j).1 hj
  have hsub : ∀ k, logSubFamily e y k = algebraMap D (logCompletion (Localization.AtPrime y)) (e ((logSupportIn e y).orderEmbOfFin rfl k)) :=
    fun k => rfl
  have hQ : RingHom.ker (algebraMap (logCompletion (Localization.AtPrime y)) (logGr (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i))
      (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j)) (logSubFamily e y) N nY n)) =
      (RingHom.ker (algebraMap D (logGr x Y e N nY (logExtendByZeroNat e y n)))).map (algebraMap D (logCompletion (Localization.AtPrime y))) := by
    rw [hPy, hP, Ideal.map_span]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, -, rfl⟩)
      · exact Ideal.subset_span ⟨x i, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
      · exact Ideal.subset_span ⟨Y j, Or.inl (Or.inr ⟨j, rfl⟩), rfl⟩
      · refine Ideal.subset_span ⟨e ((logSupportIn e y).orderEmbOfFin rfl k),
          Or.inr ⟨_, (hpos _).2 ?_, rfl⟩, (hsub k).symm⟩
        have := (logSupportIn e y).orderEmbOfFin_mem rfl k
        simpa [logSupportIn] using this
    · rintro _ ⟨z, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩), rfl⟩
      · exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
      · have hjJ : j ∈ logSupportIn e y := by simpa [logSupportIn] using (hpos j).1 hj
        set k := ((logSupportIn e y).orderIsoOfFin rfl).symm ⟨j, hjJ⟩ with hk
        have hkj : (logSupportIn e y).orderEmbOfFin rfl k = j := by
          rw [← Finset.coe_orderIsoOfFin_apply, hk, OrderIso.apply_symm_apply]
        refine Ideal.subset_span (Or.inr ⟨k, hn k, ?_⟩)
        rw [hsub, hkj]
  have : IsLocalRing (logConeBase (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j))
      (logSubFamily e y) N nY n) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hB0 := logSpecialCone_quot_completion hloc hPle hQ β hβ

  obtain ⟨κ, hκ, ⟨αA⟩⟩ := (logConeBase_equiv hS).2
  set r := f + (Finset.univ.filter fun j => (logExtendByZeroNat e y n) j = 0).card with hr

  have hpP : ((p : ℕ) : D) ∈ RingHom.ker (algebraMap D (logGr x Y e N nY (logExtendByZeroNat e y n))) := by
    rcases hD.vertical with h0 | ⟨-, hsp⟩
    · rw [← hpdef, h0]; exact Ideal.zero_mem _
    · rw [hP]
      have h1 : e j₀ ∈ Set.range x ∪ Set.range Y ∪
          {z | ∃ j, 0 < logExtendByZeroNat e y n j ∧ z = e j} := Or.inr ⟨j₀, (hpos j₀).2 hj₀, rfl⟩
      have h2 := hsp j₀
      rw [hpdef] at h2
      exact Ideal.span_mono (Set.singleton_subset_iff.2 h1) h2
  have hpA : ((p : ℕ) : logConeBase x Y e N nY (logExtendByZeroNat e y n)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  have hpAy : ((p : ℕ) : logConeBase (fun i => algebraMap D (logCompletion (Localization.AtPrime y)) (x i)) (fun j => algebraMap D (logCompletion (Localization.AtPrime y)) (Y j))
      (logSubFamily e y) N nY n) = 0 := by
    have h := congrArg β hpA
    rwa [map_natCast, map_zero] at h
  have hκp : CharP κ p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    have h2 := congrArg αA hpA
    rw [map_natCast, map_zero] at h2
    have h1 : (MvPowerSeries.C ((p : ℕ) : κ) : MvPowerSeries (Fin r) κ) = MvPowerSeries.C 0 := by
      rw [map_natCast, map_zero]
      exact h2
    exact MvPowerSeries.C_injective h1

  have hcard : Fintype.card σ + r + 1 ≤ N₀ := by
    obtain ⟨n₀, hn₀, hdim, -⟩ := hD.equidimensional
    have hdim' := hS.preLift.2.1
    rw [hdim] at hdim'
    have hafs : n₀ = a + f + s := by exact_mod_cast hdim'
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (fun j => (logExtendByZeroNat e y n) j = 0)
    have hJcard : (Finset.univ.filter fun j => ¬ (logExtendByZeroNat e y n) j = 0).card = (logSupportIn e y).card := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, logSupportIn]
      rw [← hpos j]
      omega
    rw [Finset.card_univ, Fintype.card_fin, hJcard] at hsplit
    omega

  have hybar : ringKrullDim ((logConeBase x Y e N nY (logExtendByZeroNat e y n)) ⧸ y.map (Ideal.Quotient.mk
      (RingHom.ker (algebraMap D (logGr x Y e N nY (logExtendByZeroNat e y n)))))) = 1 ∨
      y.map (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY (logExtendByZeroNat e y n))))) = ⊥ := by
    refine Or.elim hy (fun h1 => Or.inl ?_) (fun hyeq => Or.inr ?_)
    · rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPle), h1]
    · have hyK : y ≤ RingHom.ker (algebraMap D (logGr x Y e N nY (logExtendByZeroNat e y n))) := by
        rw [hP]
        intro z hz
        rw [hyeq] at hz
        refine Ideal.span_mono ?_ hz
        rintro w ((hw | hw) | ⟨j, hj, rfl⟩)
        · exact Or.inl (Or.inl hw)
        · exact Or.inl (Or.inr hw)
        · exact Or.inr ⟨j, (hpos j).2 hj, rfl⟩
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact hyK
  exact logSpecialCone_transfer_core g hgp β _ hB0 αA hpAy hcard hybar G
end SpecialConeTransfer

end LargeCharacteristic.Mixed

end
