import LargeCharacteristic.Descent.VertexReesMap
import LargeCharacteristic.LocalInvariant.Defs

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing Polynomial
open scoped TensorProduct

private theorem vertexReesRank_matrix_charpoly_smul {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] (A : Matrix ι ι K) (s : K) :
    (s • A).charpoly.comp (C s * X) = C s ^ Fintype.card ι * A.charpoly := by
  have h : (compRingHom (C s * X)).mapMatrix (s • A).charmatrix = C s • A.charmatrix := by
    refine Matrix.ext fun i j => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      coe_compRingHom_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
        sub_comp, X_comp, C_comp, map_mul]
      ring
    · rw [Matrix.charmatrix_apply_ne (h := hij), Matrix.charmatrix_apply_ne (h := hij),
        Matrix.smul_apply, smul_eq_mul, neg_comp, C_comp, map_mul]
      ring
  rw [Matrix.charpoly, Matrix.charpoly, ← coe_compRingHom_apply, RingHom.map_det, h,
    Matrix.det_smul]

private theorem vertexReesRank_charpoly_smul {K M : Type*} [CommRing K] [Nontrivial K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M] (B : Module.End K M)
    (s : K) : (s • B).charpoly.comp (C s * X) = C (s ^ Module.finrank K M) * B.charpoly := by
  classical
  let b := Module.Free.chooseBasis K M
  rw [← LinearMap.charpoly_toMatrix (s • B) b, ← LinearMap.charpoly_toMatrix B b, map_smul,
    vertexReesRank_matrix_charpoly_smul, Module.finrank_eq_card_chooseBasisIndex, map_pow]

private theorem vertexReesRank_conj_lmul {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A ≃ₐ[K] B) (a : A) :
    φ.toLinearEquiv.conj (Algebra.lmul K A a) = Algebra.lmul K B (φ a) := by
  ext b
  simp [LinearEquiv.conj_apply]

section Abstract

variable {V R D : Type*} [CommRing V] [CommRing R] [IsDomain R] [CommRing D] [Algebra V R]
  [Algebra V D] {m e : ℕ} (N : ℕ) (n : Fin e → ℕ) (xD : Fin m → D) (YD : Fin e → D)

private def vrUnit (T : R) (hT0 : T ≠ 0) : (FractionRing R)ˣ :=
  Units.mk0 (algebraMap R (FractionRing R) T)
    ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hT0)

private def vrLaurent (T : R) (hT0 : T ≠ 0) : Laurent D 1 →+* FractionRing R ⊗[V] D :=
  AddMonoidAlgebra.liftNCRingHom
    (Algebra.TensorProduct.includeRight : D →ₐ[V] FractionRing R ⊗[V] D).toRingHom
    (((algebraMap (FractionRing R) (FractionRing R ⊗[V] D)).toMonoidHom.comp
        (Units.coeHom _)).comp ((zpowersHom _ (vrUnit T hT0)).comp
          (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0))))
    (fun _ _ => Commute.all _ _)

private theorem vrLaurent_single (T : R) (hT0 : T ≠ 0) (l : Fin 1 → ℤ) (d : D) :
    vrLaurent (V := V) T hT0 (AddMonoidAlgebra.single l d) =
      (1 ⊗ₜ d) * algebraMap (FractionRing R) _ ((vrUnit T hT0 ^ (l 0) : (FractionRing R)ˣ) :
        FractionRing R) := by
  rw [vrLaurent, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

private def vrLam (T : R) (hT0 : T ≠ 0) : LaurentPolynomial V →+* FractionRing R ⊗[V] D :=
  (vrLaurent T hT0).comp ((AddMonoidAlgebra.mapDomainRingHom D vertexDegree).comp
    (AddMonoidAlgebra.mapRingHom ℤ (algebraMap V D)))

private theorem vrLam_single (T : R) (hT0 : T ≠ 0) (k : ℤ) (v : V) :
    vrLam (D := D) T hT0 (AddMonoidAlgebra.single k v) =
      (1 ⊗ₜ algebraMap V D v) * algebraMap (FractionRing R) _
        ((vrUnit T hT0 ^ k : (FractionRing R)ˣ) : FractionRing R) := by
  have h : ((AddMonoidAlgebra.mapDomainRingHom D vertexDegree).comp
      (AddMonoidAlgebra.mapRingHom ℤ (algebraMap V D))) (AddMonoidAlgebra.single k v) =
      AddMonoidAlgebra.single (fun _ => k) (algebraMap V D v) := by
    change AddMonoidAlgebra.mapDomain vertexDegree
      (AddMonoidAlgebra.map (algebraMap V D : V →+ D) (AddMonoidAlgebra.single k v)) = _
    rw [AddMonoidAlgebra.map_single, AddMonoidAlgebra.mapDomain_single]
    rfl
  rw [vrLam, RingHom.comp_apply, h, vrLaurent_single]

private theorem vrLam_comp (T : R) (hT0 : T ≠ 0) (Yp : Fin e → R) (Xv : Fin e → V)
    (lam : R →+* LaurentPolynomial V) (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v)
    (hYp : ∀ s, algebraMap V R (Xv s) = T ^ n s * Yp s)
    (hgen : ∀ P : R → Prop, P T → (∀ s, P (Yp s)) → (∀ v, P (algebraMap V R v)) →
      (∀ a b, P a → P b → P (a + b)) → (∀ a b, P a → P b → P (a * b)) → ∀ r, P r)
    (r : R) : vrLam (D := D) T hT0 (lam r) = algebraMap R (FractionRing R ⊗[V] D) r := by
  have hVc : ∀ v, vrLam (D := D) T hT0 (lam (algebraMap V R v)) =
      algebraMap R (FractionRing R ⊗[V] D) (algebraMap V R v) := by
    intro v
    rw [hV]
    change vrLam (D := D) T hT0 (AddMonoidAlgebra.single 0 v) = _
    rw [vrLam_single, zpow_zero, Units.val_one, map_one, mul_one,
      Algebra.TensorProduct.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hTc : vrLam (D := D) T hT0 (lam T) = algebraMap R (FractionRing R ⊗[V] D) T := by
    rw [hT]
    change vrLam (D := D) T hT0 (AddMonoidAlgebra.single 1 1) = _
    rw [vrLam_single, map_one, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply, zpow_one, vrUnit, Units.val_mk0,
      Algebra.algebraMap_self, RingHom.id_apply, ← Algebra.TensorProduct.one_def, one_mul]
  have hu : IsUnit (algebraMap R (FractionRing R ⊗[V] D) T) := by
    rw [IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing R ⊗[V] D)]
    exact ((vrUnit T hT0).isUnit).map _
  refine hgen (fun r => vrLam (D := D) T hT0 (lam r) = algebraMap R _ r) hTc (fun s => ?_) hVc (fun a b ha hb => by rw [map_add, map_add, ha, hb, map_add])
    (fun a b ha hb => by rw [map_mul, map_mul, ha, hb, map_mul]) r
  have h := hVc (Xv s)
  rw [hYp, map_mul, map_mul, map_pow, map_pow, map_mul, hTc, map_pow] at h
  exact (hu.pow (n s)).mul_left_cancel h

private theorem vrMap_single (k : ℤ) (v : V) :
    ((AddMonoidAlgebra.mapDomainRingHom D vertexDegree).comp
      (AddMonoidAlgebra.mapRingHom ℤ (algebraMap V D))) (AddMonoidAlgebra.single k v) =
      AddMonoidAlgebra.single (fun _ => k) (algebraMap V D v) := by
  change AddMonoidAlgebra.mapDomain vertexDegree
    (AddMonoidAlgebra.map (algebraMap V D : V →+ D) (AddMonoidAlgebra.single k v)) = _
  rw [AddMonoidAlgebra.map_single, AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem vrE_tau_pow_mul (k : ℕ) (d : D) (z : vertexAlgebra xD YD N n)
    (hz : (z : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) d) :
    vertexT xD YD N n ^ k * z = algebraMap D (vertexAlgebra xD YD N n) d := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, hz, Subalgebra.coe_algebraMap]
  change (Laurent.tau 0 : Laurent D 1) ^ k * _ = _
  rw [Laurent.tau, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
  have h0 : k • (Pi.single 0 1 : Fin 1 → ℤ) + (fun _ => -(k : ℤ)) = 0 := by
    funext i
    fin_cases i
    simp
  rw [h0]
  rfl

variable [Algebra R (vertexAlgebra xD YD N n)]

private theorem vrE_algebraMap_T (T : R) (lam : R →+* LaurentPolynomial V)
    (hT : lam T = LaurentPolynomial.T 1)
    (hρ : ∀ r, ((algebraMap R (vertexAlgebra xD YD N n) r : vertexAlgebra xD YD N n) : Laurent D 1) =
      ((AddMonoidAlgebra.mapDomainRingHom D vertexDegree).comp
        (AddMonoidAlgebra.mapRingHom ℤ (algebraMap V D))) (lam r)) :
    algebraMap R (vertexAlgebra xD YD N n) T = vertexT xD YD N n := by
  apply Subtype.ext
  rw [hρ, hT]
  change ((AddMonoidAlgebra.mapDomainRingHom D vertexDegree).comp
    (AddMonoidAlgebra.mapRingHom ℤ (algebraMap V D))) (AddMonoidAlgebra.single 1 1) = _
  rw [vrMap_single, map_one]
  change _ = AddMonoidAlgebra.single (Pi.single 0 1) 1
  congr 1
  funext i
  fin_cases i
  rfl

private theorem vrE_algebraMap_V (lam : R →+* LaurentPolynomial V)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v)
    (hρ : ∀ r, ((algebraMap R (vertexAlgebra xD YD N n) r : vertexAlgebra xD YD N n) : Laurent D 1) =
      ((AddMonoidAlgebra.mapDomainRingHom D vertexDegree).comp
        (AddMonoidAlgebra.mapRingHom ℤ (algebraMap V D))) (lam r)) (v : V) :
    algebraMap R (vertexAlgebra xD YD N n) (algebraMap V R v) =
      algebraMap D (vertexAlgebra xD YD N n) (algebraMap V D v) := by
  apply Subtype.ext
  rw [hρ, hV]
  change ((AddMonoidAlgebra.mapDomainRingHom D vertexDegree).comp
    (AddMonoidAlgebra.mapRingHom ℤ (algebraMap V D))) (AddMonoidAlgebra.single 0 v) = _
  rw [vrMap_single, Subalgebra.coe_algebraMap]
  rfl

private theorem vrLaurent_monomial (T : R) (hT0 : T ≠ 0) (k : ℤ) (d : D) :
    vrLaurent (V := V) T hT0 (Laurent.monomial (fun _ => k) d) =
      (1 ⊗ₜ d) * algebraMap (FractionRing R) _ ((vrUnit T hT0 ^ k : (FractionRing R)ˣ) :
        FractionRing R) :=
  vrLaurent_single T hT0 _ d

private theorem vrLaurent_algebraMap (T : R) (hT0 : T ≠ 0) (d : D) :
    vrLaurent (V := V) T hT0 (algebraMap D (Laurent D 1) d) = 1 ⊗ₜ d := by
  change vrLaurent (V := V) T hT0 (AddMonoidAlgebra.single 0 d) = _
  rw [vrLaurent_single, Pi.zero_apply, zpow_zero, Units.val_one, map_one, mul_one]

private theorem vrLaurent_tau (T : R) (hT0 : T ≠ 0) :
    vrLaurent (V := V) (D := D) T hT0 (Laurent.tau 0) =
      algebraMap (FractionRing R) _ (algebraMap R (FractionRing R) T) := by
  rw [Laurent.tau, Laurent.monomial, vrLaurent_single, Pi.single_eq_same, zpow_one, vrUnit,
    Units.val_mk0, Algebra.TensorProduct.one_def.symm, one_mul]

section Equiv

private def VrHrho (lam : R →+* LaurentPolynomial V) : Prop :=
  ∀ r, ((algebraMap R (vertexAlgebra xD YD N n) r : vertexAlgebra xD YD N n) : Laurent D 1) =
      ((AddMonoidAlgebra.mapDomainRingHom D vertexDegree).comp
        (AddMonoidAlgebra.mapRingHom ℤ (algebraMap V D))) (lam r)

private def VrGen (T : R) (Yp : Fin e → R) : Prop :=
  ∀ P : R → Prop, P T → (∀ s, P (Yp s)) → (∀ v, P (algebraMap V R v)) →
      (∀ a b, P a → P b → P (a + b)) → (∀ a b, P a → P b → P (a * b)) → ∀ r, P r

private def vrTheta (T : R) (hT0 : T ≠ 0) (Yp : Fin e → R) (Xv : Fin e → V)
    (lam : R →+* LaurentPolynomial V) (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v)
    (hYp : ∀ s, algebraMap V R (Xv s) = T ^ n s * Yp s) (hgen : VrGen (V := V) T Yp)
    (hρ : VrHrho N n xD YD lam) : vertexAlgebra xD YD N n →ₐ[R] FractionRing R ⊗[V] D where
  toRingHom := (vrLaurent T hT0).comp (vertexAlgebra xD YD N n).val.toRingHom
  commutes' r := by
    change vrLaurent T hT0
      ((algebraMap R (vertexAlgebra xD YD N n) r : vertexAlgebra xD YD N n) : Laurent D 1) = _
    rw [hρ r]
    exact vrLam_comp (D := D) n T hT0 Yp Xv lam hT hV hYp hgen r

private def vrPsiD (lam : R →+* LaurentPolynomial V)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v) (hρ : VrHrho N n xD YD lam) :
    D →ₐ[V] FractionRing R ⊗[R] vertexAlgebra xD YD N n where
  toRingHom := (Algebra.TensorProduct.includeRight : vertexAlgebra xD YD N n →ₐ[R]
    FractionRing R ⊗[R] vertexAlgebra xD YD N n).toRingHom.comp
      (algebraMap D (vertexAlgebra xD YD N n))
  commutes' v := by
    change (1 : FractionRing R) ⊗ₜ[R] algebraMap D (vertexAlgebra xD YD N n) (algebraMap V D v) = _
    rw [Algebra.TensorProduct.algebraMap_apply,
      IsScalarTower.algebraMap_apply V R (FractionRing R),
      Algebra.TensorProduct.tmul_one_eq_one_tmul, vrE_algebraMap_V N n xD YD lam hV hρ]

private def vrTh (T : R) (hT0 : T ≠ 0) (Yp : Fin e → R) (Xv : Fin e → V)
    (lam : R →+* LaurentPolynomial V) (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v)
    (hYp : ∀ s, algebraMap V R (Xv s) = T ^ n s * Yp s) (hgen : VrGen (V := V) T Yp)
    (hρ : VrHrho N n xD YD lam) :
    FractionRing R ⊗[R] vertexAlgebra xD YD N n →ₐ[FractionRing R] FractionRing R ⊗[V] D :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (vrTheta N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ) (fun _ _ => Commute.all _ _)

private def vrPs (lam : R →+* LaurentPolynomial V)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v) (hρ : VrHrho N n xD YD lam) :
    FractionRing R ⊗[V] D →ₐ[FractionRing R] FractionRing R ⊗[R] vertexAlgebra xD YD N n :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (vrPsiD N n xD YD lam hV hρ)
    (fun _ _ => Commute.all _ _)

private theorem vrPs_one_tmul (lam : R →+* LaurentPolynomial V)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v) (hρ : VrHrho N n xD YD lam)
    (d : D) :
    vrPs N n xD YD lam hV hρ (1 ⊗ₜ d) = 1 ⊗ₜ algebraMap D (vertexAlgebra xD YD N n) d := by
  rw [vrPs, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private theorem vrPs_monomial (T : R) (hT0 : T ≠ 0) (lam : R →+* LaurentPolynomial V)
    (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v) (hρ : VrHrho N n xD YD lam)
    (k : ℕ) (d : D) (z : vertexAlgebra xD YD N n)
    (hz : (z : Laurent D 1) = Laurent.monomial (fun _ => -(k : ℤ)) d) :
    vrPs N n xD YD lam hV hρ (vrLaurent T hT0 (z : Laurent D 1)) = 1 ⊗ₜ z := by
  have hd : (1 : FractionRing R) ⊗ₜ[R] algebraMap D (vertexAlgebra xD YD N n) d =
      algebraMap (FractionRing R) _ (((vrUnit T hT0 ^ (k : ℤ) : (FractionRing R)ˣ) :
        FractionRing R)) * (1 ⊗ₜ z) := by
    calc (1 : FractionRing R) ⊗ₜ[R] algebraMap D (vertexAlgebra xD YD N n) d
        = 1 ⊗ₜ (algebraMap R (vertexAlgebra xD YD N n) T ^ k * z) := by
          rw [vrE_algebraMap_T N n xD YD T lam hT hρ, vrE_tau_pow_mul N n xD YD k d z hz]
      _ = (1 ⊗ₜ algebraMap R (vertexAlgebra xD YD N n) T) ^ k * (1 ⊗ₜ z) := by
          rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow,
            one_mul]
      _ = (algebraMap R (FractionRing R) T ⊗ₜ 1) ^ k * (1 ⊗ₜ z) := by
          rw [Algebra.TensorProduct.tmul_one_eq_one_tmul]
      _ = _ := by
          rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow,
            Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            vrUnit, Units.val_mk0]
  rw [hz, vrLaurent_monomial, map_mul, AlgHom.commutes, vrPs_one_tmul, hd, mul_right_comm,
    ← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one,
    one_mul]

private theorem vrPs_vrLaurent (T : R) (hT0 : T ≠ 0) (lam : R →+* LaurentPolynomial V)
    (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v) (hρ : VrHrho N n xD YD lam)
    (z : vertexAlgebra xD YD N n) :
    vrPs N n xD YD lam hV hρ (vrLaurent T hT0 (z : Laurent D 1)) = 1 ⊗ₜ z := by
  obtain ⟨p, hp⟩ := z
  change vrPs N n xD YD lam hV hρ (vrLaurent T hT0 p) = _
  induction hp using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [vrLaurent_tau, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul,
        vrE_algebraMap_T N n xD YD T lam hT hρ]
      rfl
    · exact vrPs_monomial N n xD YD T hT0 lam hT hV hρ N (xD i)
        ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩ rfl
    · exact vrPs_monomial N n xD YD T hT0 lam hT hV hρ (n j) (YD j)
        ⟨_, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩ rfl
  | algebraMap d =>
    rw [vrLaurent_algebraMap, vrPs_one_tmul]
    rfl
  | add a b ha hb iha ihb =>
    rw [map_add, map_add, iha, ihb, ← TensorProduct.tmul_add]
    rfl
  | mul a b ha hb iha ihb =>
    rw [map_mul, map_mul, iha, ihb, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl

private theorem vrTh_comp_vrPs (T : R) (hT0 : T ≠ 0) (Yp : Fin e → R) (Xv : Fin e → V)
    (lam : R →+* LaurentPolynomial V) (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v)
    (hYp : ∀ s, algebraMap V R (Xv s) = T ^ n s * Yp s) (hgen : VrGen (V := V) T Yp)
    (hρ : VrHrho N n xD YD lam) :
    (vrTh N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ).comp (vrPs N n xD YD lam hV hρ) = AlgHom.id _ _ := by
  apply Algebra.TensorProduct.ext'
  intro k d
  rw [AlgHom.comp_apply, AlgHom.id_apply, vrPs, Algebra.TensorProduct.lift_tmul, map_mul,
    Algebra.ofId_apply, AlgHom.commutes]
  change _ * vrTh N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ (1 ⊗ₜ algebraMap D (vertexAlgebra xD YD N n) d) = _
  rw [vrTh, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  change _ * vrLaurent T hT0 (algebraMap D (Laurent D 1) d) = _
  rw [vrLaurent_algebraMap, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem vrPs_comp_vrTh (T : R) (hT0 : T ≠ 0) (Yp : Fin e → R) (Xv : Fin e → V)
    (lam : R →+* LaurentPolynomial V) (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v)
    (hYp : ∀ s, algebraMap V R (Xv s) = T ^ n s * Yp s) (hgen : VrGen (V := V) T Yp)
    (hρ : VrHrho N n xD YD lam) :
    (vrPs N n xD YD lam hV hρ).comp (vrTh N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ) = AlgHom.id _ _ := by
  apply Algebra.TensorProduct.ext'
  intro k z
  rw [AlgHom.comp_apply, AlgHom.id_apply, vrTh, Algebra.TensorProduct.lift_tmul, map_mul,
    Algebra.ofId_apply, AlgHom.commutes]
  change _ * vrPs N n xD YD lam hV hρ (vrLaurent T hT0 (z : Laurent D 1)) = _
  rw [vrPs_vrLaurent N n xD YD T hT0 lam hT hV hρ, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul]

private def vrEquiv (T : R) (hT0 : T ≠ 0) (Yp : Fin e → R) (Xv : Fin e → V)
    (lam : R →+* LaurentPolynomial V) (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v)
    (hYp : ∀ s, algebraMap V R (Xv s) = T ^ n s * Yp s) (hgen : VrGen (V := V) T Yp)
    (hρ : VrHrho N n xD YD lam) :
    FractionRing R ⊗[R] vertexAlgebra xD YD N n ≃ₐ[FractionRing R] FractionRing R ⊗[V] D :=
  AlgEquiv.ofAlgHom (vrTh N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ) (vrPs N n xD YD lam hV hρ)
    (vrTh_comp_vrPs N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ) (vrPs_comp_vrTh N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ)

private theorem vrEquiv_x (T : R) (hT0 : T ≠ 0) (Yp : Fin e → R) (Xv : Fin e → V)
    (lam : R →+* LaurentPolynomial V) (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v)
    (hYp : ∀ s, algebraMap V R (Xv s) = T ^ n s * Yp s) (hgen : VrGen (V := V) T Yp)
    (hρ : VrHrho N n xD YD lam) (i : Fin m) :
    vrEquiv N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ (1 ⊗ₜ vertexX xD YD N n i) =
      algebraMap (FractionRing R) _ ((vrUnit T hT0 ^ (-(N : ℤ)) : (FractionRing R)ˣ) :
        FractionRing R) * (1 ⊗ₜ xD i) := by
  change vrTh N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ (1 ⊗ₜ vertexX xD YD N n i) = _
  rw [vrTh, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  change vrLaurent T hT0 (Laurent.monomial (fun _ => -(N : ℤ)) (xD i)) = _
  rw [vrLaurent_monomial, mul_comm]

private theorem vrLmul_baseChange {F L M : Type*} [Field F] [Field L] [Algebra F L] [CommRing M]
    [Algebra F M] (a : M) :
    Algebra.lmul L (L ⊗[F] M) (1 ⊗ₜ a) = (Algebra.lmul F M a : M →ₗ[F] M).baseChange L := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul l b =>
    rw [LinearMap.baseChange_tmul]
    change ((1 : L) ⊗ₜ[F] a) * (l ⊗ₜ[F] b) = l ⊗ₜ[F] (a * b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

end Equiv

section Main

variable [IsDomain V]

private theorem vrMain (T : R) (hT0 : T ≠ 0) (Yp : Fin e → R) (Xv : Fin e → V)
    (lam : R →+* LaurentPolynomial V) (hT : lam T = LaurentPolynomial.T 1)
    (hV : ∀ v, lam (algebraMap V R v) = LaurentPolynomial.C v)
    (hYp : ∀ s, algebraMap V R (Xv s) = T ^ n s * Yp s) (hgen : VrGen (V := V) T Yp)
    (hρ : VrHrho N n xD YD lam) [Module.Finite V D]
    [Module.Finite R (vertexAlgebra xD YD N n)]
    (hinj : Function.Injective (algebraMap V (FractionRing R)))
    (fp : Fin m → Polynomial V)
    (hf : ∀ i, (fp i).map (algebraMap V (FractionRing V)) = genericCharpoly V D (xD i))
    (μ : ℕ) (hμ : genericRank V D = μ) :
    genericRank R (vertexAlgebra xD YD N n) = μ ∧
      ∀ i, C (algebraMap R (FractionRing R) T ^ (N * μ)) *
          genericCharpoly R (vertexAlgebra xD YD N n) (vertexX xD YD N n i) =
        ((fp i).map ((algebraMap R (FractionRing R)).comp (algebraMap V R))).comp
          (C (algebraMap R (FractionRing R) T ^ N) * X) := by
  let _ : Algebra (FractionRing V) (FractionRing R) := (IsFractionRing.lift hinj).toAlgebra
  have _ : IsScalarTower V (FractionRing V) (FractionRing R) :=
    IsScalarTower.of_algebraMap_eq (fun v => (IsFractionRing.lift_algebraMap hinj v).symm)
  have _ : Module.Free (FractionRing R) (FractionRing R ⊗[V] D) := Module.Free.of_divisionRing _ _
  have _ : Module.Free (FractionRing R) (FractionRing R ⊗[FractionRing V] (FractionRing V ⊗[V] D)) :=
    Module.Free.of_divisionRing _ _
  have hrankD : Module.finrank (FractionRing R) (FractionRing R ⊗[V] D) = μ := by
    rw [← (Algebra.TensorProduct.cancelBaseChange V (FractionRing V) (FractionRing R)
      (FractionRing R) D).toLinearEquiv.finrank_eq, Module.finrank_baseChange, ← hμ]
    rfl
  have hrank : genericRank R (vertexAlgebra xD YD N n) = μ := by
    rw [genericRank, (vrEquiv N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ).toLinearEquiv.finrank_eq, hrankD]
  refine ⟨hrank, fun i => ?_⟩
  have hA : (Algebra.lmul (FractionRing R) (FractionRing R ⊗[V] D) (1 ⊗ₜ xD i)).charpoly =
      (fp i).map ((algebraMap R (FractionRing R)).comp (algebraMap V R)) := by
    rw [← LinearEquiv.charpoly_conj (Algebra.TensorProduct.cancelBaseChange V (FractionRing V)
      (FractionRing R) (FractionRing R) D).symm.toLinearEquiv, vertexReesRank_conj_lmul,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul, vrLmul_baseChange,
      LinearMap.charpoly_baseChange]
    change (genericCharpoly V D (xD i)).map _ = _
    rw [← hf, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq V R (FractionRing R)]
  have hsmul : Algebra.lmul (FractionRing R) (FractionRing R ⊗[V] D)
      (vrEquiv N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ (1 ⊗ₜ vertexX xD YD N n i)) =
      ((vrUnit T hT0 ^ (-(N : ℤ)) : (FractionRing R)ˣ) : FractionRing R) •
        Algebra.lmul (FractionRing R) (FractionRing R ⊗[V] D) (1 ⊗ₜ xD i) := by
    rw [vrEquiv_x, map_mul, Algebra.lmul_algebraMap]
    exact LinearMap.ext fun _ => rfl
  have hchar : genericCharpoly R (vertexAlgebra xD YD N n) (vertexX xD YD N n i) =
      (((vrUnit T hT0 ^ (-(N : ℤ)) : (FractionRing R)ˣ) : FractionRing R) •
        Algebra.lmul (FractionRing R) (FractionRing R ⊗[V] D) (1 ⊗ₜ xD i)).charpoly := by
    rw [genericCharpoly, ← LinearEquiv.charpoly_conj
      (vrEquiv N n xD YD T hT0 Yp Xv lam hT hV hYp hgen hρ).toLinearEquiv, vertexReesRank_conj_lmul, hsmul]
  have hunit : algebraMap R (FractionRing R) T ^ N *
      ((vrUnit T hT0 ^ (-(N : ℤ)) : (FractionRing R)ˣ) : FractionRing R) = 1 := by
    have ht : algebraMap R (FractionRing R) T = (vrUnit T hT0 : FractionRing R) := rfl
    rw [ht, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one]
  have key := vertexReesRank_charpoly_smul
    (((vrUnit T hT0 ^ (-(N : ℤ)) : (FractionRing R)ˣ) : FractionRing R) •
      Algebra.lmul (FractionRing R) (FractionRing R ⊗[V] D) (1 ⊗ₜ xD i))
    (algebraMap R (FractionRing R) T ^ N)
  rw [smul_smul, hunit, one_smul, hrankD, ← pow_mul] at key
  rw [hchar, ← hA]
  exact key.symm

end Main

end Abstract

section Final

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  (x : Fin m → O) (Y : Fin e → O) (N : ℕ) (n : Fin e → ℕ)

private theorem vertexReesRank_T_ne_zero {κ : Type*} [Field κ] :
    weightedReesT κ (Fin f) n ≠ 0 := by
  intro h
  have h1 := congrArg (fun r : weightedReesRing κ (Fin f) n =>
    ((r : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) κ))).coeff 1) h
  change (LaurentPolynomial.T 1 : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) κ)).coeff 1 =
    (0 : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) κ)).coeff 1 at h1
  rw [LaurentPolynomial.T_apply, if_pos rfl] at h1
  simp at h1

private theorem vertexReesRank_gen {κ : Type*} [Field κ] :
    VrGen (V := MvPowerSeries (Fin e ⊕ Fin f) κ) (weightedReesT κ (Fin f) n)
      (weightedReesY κ (Fin f) n) := by
  intro P hT hY hV hadd hmul r
  obtain ⟨p, hp⟩ := r
  induction hp using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with hg | ⟨s, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hT
    · exact hY s
  | algebraMap v => exact hV v
  | add a b ha hb iha ihb => exact hadd ⟨a, ha⟩ ⟨b, hb⟩ iha ihb
  | mul a b ha hb iha ihb => exact hmul ⟨a, ha⟩ ⟨b, hb⟩ iha ihb

private theorem vertexReesRank_algebraMap_injective {κ : Type*} [Field κ] :
    Function.Injective (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) κ) (weightedReesRing κ (Fin f) n)) := by
  intro a b h
  have h1 := congrArg (fun r : weightedReesRing κ (Fin f) n =>
    ((r : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) κ))).coeff 0) h
  change (LaurentPolynomial.C a : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) κ)).coeff 0 =
    (LaurentPolynomial.C b : LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) κ)).coeff 0 at h1
  simpa [LaurentPolynomial.C_apply] using h1

theorem vertexReesRank_rank_charpoly
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hφ : IsProjection (Completion O) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m))
    (hchar : IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F)
    (hfin : letI := (vertexRToE x Y N n φ hY).toAlgebra
      Module.Finite (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (vertexAlgebraE x Y N n)) :
    letI := (vertexRToE x Y N n φ hY).toAlgebra
    letI := hfin
    letI : IsDomain (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) :=
      NoZeroDivisors.to_isDomain _
    genericRank (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
        (vertexAlgebraE x Y N n) = F.deg ∧
      ∀ i, Polynomial.C (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (FractionRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n))
            (weightedReesT (ResidueField (Completion O)) (Fin f) n) ^ (N * F.deg)) *
          genericCharpoly (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
            (vertexAlgebraE x Y N n) (vertexX _ _ N n i) =
        ((F.f i).map ((algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
          (FractionRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n))).comp
            (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
              (weightedReesRing (ResidueField (Completion O)) (Fin f) n)))).comp
          (Polynomial.C (algebraMap (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
            (FractionRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n))
              (weightedReesT (ResidueField (Completion O)) (Fin f) n) ^ N) * Polynomial.X) := by
  let _ := (vertexRToE x Y N n φ hY).toAlgebra
  have _ : IsDomain (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) :=
    NoZeroDivisors.to_isDomain _
  let _ : Algebra (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Completion O) :=
    φ.toAlgebra
  have hfinV : Module.Finite (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
      (Completion O) := hφ.finite
  have hρ : VrHrho N n (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j))
      (weightedReesRing (ResidueField (Completion O)) (Fin f) n).val.toRingHom := by
    unfold VrHrho
    intro r
    rfl
  have hf : ∀ i, (F.f i).map (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
      (FractionRing (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))))) =
      genericCharpoly (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Completion O)
        (algebraMap O (Completion O) (x i)) := by
    intro i
    rw [hchar.map_eq i, projectionCharpoly, dif_pos hfinV]
  have hinj : Function.Injective (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)))
      (FractionRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n))) :=
    (IsFractionRing.injective (weightedReesRing (ResidueField (Completion O)) (Fin f) n)
      (FractionRing (weightedReesRing (ResidueField (Completion O)) (Fin f) n))).comp
      (vertexReesRank_algebraMap_injective (f := f) (κ := ResidueField (Completion O)) n)
  exact vrMain N n (fun i => algebraMap O (Completion O) (x i))
    (fun j => algebraMap O (Completion O) (Y j))
    (weightedReesT (ResidueField (Completion O)) (Fin f) n) (vertexReesRank_T_ne_zero n)
    (weightedReesY (ResidueField (Completion O)) (Fin f) n) (fun s => MvPowerSeries.X (Sum.inl s))
    (weightedReesRing (ResidueField (Completion O)) (Fin f) n).val.toRingHom rfl
    (fun v => (LaurentPolynomial.C_eq_algebraMap v).symm) (fun s => weightedRees_algebraMap_X_inl s)
    (vertexReesRank_gen n) hρ
    hinj
    F.f hf F.deg hchar.deg_eq.symm

end Final

end Descent

end LargeCharacteristic

end
