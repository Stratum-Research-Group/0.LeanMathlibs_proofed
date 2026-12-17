import LargeCharacteristic.GenericRank

noncomputable section

namespace LargeCharacteristic

open Polynomial Module

private theorem finiteAlgebraRoots_charpoly_eq_mul {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (W : Submodule K V) (e : V →ₗ[K] V)
    (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  classical
  let m := Module.Free.ChooseBasisIndex K W
  let bW : Module.Basis m K W := Module.Free.chooseBasis K W
  let n := Module.Free.ChooseBasisIndex K (V ⧸ W)
  let bQ : Module.Basis n K (V ⧸ W) := Module.Free.chooseBasis K (V ⧸ W)
  let b := Module.Basis.sumQuot bW bQ
  let A : Matrix m m K := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix m n K := Matrix.of fun i l ↦
    ((Module.Basis.sumQuot bW bQ).repr (e ((Module.Basis.sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n K := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices h : LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    rw [← LinearMap.charpoly_toMatrix e b, h, Matrix.charpoly_fromBlocks_zero₂₁,
      LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, Module.Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply Module.Basis.sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, Module.Basis.sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← Module.Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

private theorem finiteAlgebraRoots_charpoly_of_isNilpotent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) (μ : K)
    (h : IsNilpotent (f - μ • 1)) : f.charpoly = (X - C μ) ^ Module.finrank K V := by
  have h1 := LinearMap.charpoly_sub_smul f μ
  rw [IsNilpotent.charpoly_eq_X_pow_finrank h] at h1
  have h2 : f.charpoly = (f.charpoly.comp (X + C μ)).comp (X - C μ) := by
    rw [Polynomial.comp_assoc]
    simp
  rw [h2, ← h1]
  simp

universe u v

private theorem finiteAlgebraRoots_module {Ω : Type u} {A : Type v} [Field Ω] [IsAlgClosed Ω]
    [CommRing A] [Algebra Ω A] [FiniteDimensional Ω A] (n : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M] [Module Ω M] [IsScalarTower Ω A M]
      [FiniteDimensional Ω M], Module.finrank Ω M = n →
      ∃ l : List (A →ₐ[Ω] Ω), l.length = n ∧ ∀ y : A,
        ((LinearMap.lsmul A M y).restrictScalars Ω).charpoly = (l.map fun τ => X - C (τ y)).prod := by
  induction n with
  | zero =>
    intro M _ _ _ _ _ hM
    refine ⟨[], rfl, fun y => ?_⟩
    simp only [List.map_nil, List.prod_nil]
    apply Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    rw [LinearMap.charpoly_natDegree, hM]
  | succ n ih =>
    intro M _ _ _ _ _ hM
    have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := Ω) (by omega)
    have : IsArtinian A M := isArtinian_of_tower Ω inferInstance
    obtain ⟨N, hN⟩ : ∃ N : Submodule A M, IsAtom N := by
      have : IsAtomic (Submodule A M) := isAtomic_of_orderBot_wellFounded_lt wellFounded_lt
      obtain h | ⟨N, hN, -⟩ := eq_bot_or_exists_atom_le (⊤ : Submodule A M)
      · exact absurd h top_ne_bot
      · exact ⟨N, hN⟩
    have : IsSimpleModule A N := isSimpleModule_iff_isAtom.mpr hN
    obtain ⟨I, hI, ⟨eN⟩⟩ := isSimpleModule_iff_quot_maximal.mp this
    let : Field (A ⧸ I) := Ideal.Quotient.field I
    have hsurj : Function.Surjective (algebraMap Ω (A ⧸ I)) :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω)).2
    let e0 : Ω ≃ₐ[Ω] A ⧸ I := AlgEquiv.ofBijective (Algebra.ofId Ω (A ⧸ I))
      ⟨(algebraMap Ω (A ⧸ I)).injective, hsurj⟩
    let τ : A →ₐ[Ω] Ω := (e0.symm : A ⧸ I →ₐ[Ω] Ω).comp (Ideal.Quotient.mkₐ Ω I)
    have hτ : ∀ y : A, algebraMap Ω (A ⧸ I) (τ y) = Ideal.Quotient.mk I y := fun y =>
      e0.apply_symm_apply _
    have key : ∀ (a : A) (w : N), eN (a • w) = Ideal.Quotient.mk I a * eN w := fun a w => by
      rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    have hact : ∀ (y : A) (v : M), v ∈ N → y • v = τ y • v := by
      intro y v hv
      have h1 : eN (y • ⟨v, hv⟩) = eN ((algebraMap Ω A (τ y)) • ⟨v, hv⟩) := by
        rw [key, key, Ideal.Quotient.mk_algebraMap, hτ]
      have h2 := congrArg Subtype.val (eN.injective h1)
      simp only [SetLike.val_smul] at h2
      rw [h2, algebraMap_smul]
    let W : Submodule Ω M := N.restrictScalars Ω
    have hW1 : Module.finrank Ω W = 1 := by
      have e1 : W ≃ₗ[Ω] A ⧸ I :=
        ((Submodule.restrictScalarsEquiv Ω A M N).trans eN).restrictScalars Ω
      rw [e1.finrank_eq, ← e0.toLinearEquiv.finrank_eq, Module.finrank_self]
    have hq : Module.finrank Ω (M ⧸ N) = n := by
      have h1 := Submodule.finrank_quotient_add_finrank W
      rw [hW1, hM] at h1
      rw [← (Submodule.Quotient.restrictScalarsEquiv Ω N).finrank_eq]
      exact Nat.add_right_cancel h1
    have : FiniteDimensional Ω (M ⧸ N) :=
      Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv Ω N)
    obtain ⟨l, hl, hlc⟩ := ih (M ⧸ N) hq
    refine ⟨τ :: l, by simp [hl], fun y => ?_⟩
    set f := (LinearMap.lsmul A M y).restrictScalars Ω with hf
    have he : W ≤ W.comap f := fun v hv => N.smul_mem y hv
    rw [finiteAlgebraRoots_charpoly_eq_mul W f he]
    have hres : f.restrict (p := W) (q := W) he - τ y • 1 = 0 := by
      ext ⟨v, hv⟩
      simp [f, LinearMap.restrict_apply, hact y v hv]
    rw [finiteAlgebraRoots_charpoly_of_isNilpotent _ (τ y) (hres ▸ IsNilpotent.zero), hW1, pow_one]
    have hconj : (Submodule.Quotient.restrictScalarsEquiv Ω N).conj (W.mapQ W f he) =
        (LinearMap.lsmul A (M ⧸ N) y).restrictScalars Ω := by
      refine LinearMap.ext fun q => ?_
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N q
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.mapQ_apply,
        Submodule.Quotient.restrictScalarsEquiv_mk, LinearMap.restrictScalars_apply,
        LinearMap.lsmul_apply, f, Submodule.Quotient.mk_smul]
    rw [← LinearEquiv.charpoly_conj (Submodule.Quotient.restrictScalarsEquiv Ω N), hconj, hlc y]
    simp

private theorem finiteAlgebraRoots_mem {Ω : Type u} {A : Type v} [Field Ω] [CommRing A]
    [Algebra Ω A] [FiniteDimensional Ω A] (l : List (A →ₐ[Ω] Ω))
    (hl : ∀ y : A, ((LinearMap.lsmul A A y).restrictScalars Ω).charpoly =
      (l.map fun τ => X - C (τ y)).prod) (τ' : A →ₐ[Ω] Ω) : τ' ∈ l := by
  classical
  by_contra hτ
  have hne : ∀ τ ∈ l, ∃ a, τ a ≠ τ' a := fun τ hτl => by
    by_contra h
    push Not at h
    exact hτ (by rw [show τ' = τ from AlgHom.ext fun a => (h a).symm]; exact hτl)
  choose a ha using hne
  let y : A := (l.attach.map fun τ => a τ.1 τ.2 - algebraMap Ω A (τ.1 (a τ.1 τ.2))).prod
  have h0 : ∀ τ ∈ l, τ y = 0 := by
    intro τ hτl
    simp only [y, map_list_prod, List.map_map]
    apply List.prod_eq_zero
    simp only [List.mem_map, List.mem_attach, true_and, Function.comp_apply, Subtype.exists]
    exact ⟨τ, hτl, by simp⟩
  have h1 : τ' y ≠ 0 := by
    simp only [y, map_list_prod, List.map_map]
    refine List.prod_ne_zero ?_
    simp only [List.mem_map, List.mem_attach, true_and, Function.comp_apply, Subtype.exists,
      not_exists]
    intro τ hτl h
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact ha τ hτl (sub_eq_zero.mp h).symm
  have hc : ((LinearMap.lsmul A A y).restrictScalars Ω).charpoly = X ^ l.length := by
    rw [hl]
    have : (l.map fun τ => (X - C (τ y) : Polynomial Ω)) = l.map fun _ => X := by
      apply List.map_congr_left
      intro τ hτl
      simp [h0 τ hτl]
    rw [this]
    simp
  have h2 := LinearMap.aeval_self_charpoly ((LinearMap.lsmul A A y).restrictScalars Ω)
  rw [hc] at h2
  have h3 : y ^ l.length = 0 := by
    have hp : ∀ k : ℕ, (((LinearMap.lsmul A A y).restrictScalars Ω) ^ k) 1 = y ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        simp [pow_succ']
    have := congrArg (fun φ : Module.End Ω A => φ 1) h2
    simp only [map_pow, Polynomial.aeval_X] at this
    rw [hp] at this
    simpa using this
  exact h1 (pow_eq_zero_iff' |>.mp (by rw [← map_pow, h3, map_zero])).1

open scoped TensorProduct

private theorem finiteAlgebraRoots_main {R : Type*} [CommRing R] [IsDomain R] {E : Type*}
    [CommRing E] [Algebra R E] [Module.Finite R E] :
    ∃ (S : Finset (GeometricPoint R E)) (m : GeometricPoint R E → ℕ), (∀ g, g ∈ S) ∧
      (∀ g ∈ S, 1 ≤ m g) ∧ ∑ g ∈ S, m g = genericRank R E ∧
      ∀ x : E, (genericCharpoly R E x).map
          (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))) =
        ∏ g ∈ S, (X - C (g x)) ^ m g := by
  classical
  let K := FractionRing R
  let Ω := AlgebraicClosure K
  let EK := K ⊗[R] E
  let A := Ω ⊗[K] EK
  obtain ⟨l, hl, hlc⟩ := finiteAlgebraRoots_module (Ω := Ω) (A := A) (Module.finrank Ω A) A rfl
  let gp : (A →ₐ[Ω] Ω) → GeometricPoint R E := fun τ =>
    (((τ.restrictScalars K).comp (Algebra.TensorProduct.includeRight : EK →ₐ[K] A)).restrictScalars
      R).comp (Algebra.TensorProduct.includeRight : E →ₐ[R] EK)
  have hgp : ∀ (τ : A →ₐ[Ω] Ω) (x : E), gp τ x = τ ((1 : Ω) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] x)) :=
    fun τ x => rfl
  let τg : GeometricPoint R E → (A →ₐ[Ω] Ω) := fun g =>
    Algebra.TensorProduct.lift (Algebra.ofId Ω Ω)
      (Algebra.TensorProduct.lift (Algebra.ofId K Ω) g fun _ _ => Commute.all _ _)
      fun _ _ => Commute.all _ _
  have hτg : ∀ g, gp (τg g) = g := fun g => by
    ext x
    rw [hgp]
    simp only [τg]
    erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    simp
  have hall : ∀ g : GeometricPoint R E, g ∈ l.map gp := fun g => by
    rw [← hτg g]
    exact List.mem_map_of_mem (finiteAlgebraRoots_mem l hlc (τg g))
  have hchar : ∀ x : E, (genericCharpoly R E x).map (algebraMap K Ω) =
      ((LinearMap.lsmul A A ((1 : Ω) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] x))).restrictScalars Ω).charpoly := by
    intro x
    rw [genericCharpoly, ← LinearMap.charpoly_baseChange]
    congr 1
    apply TensorProduct.AlgebraTensorModule.ext
    intro a b
    rw [LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
      smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    simp
  refine ⟨(l.map gp).toFinset, fun g => (l.map gp).count g, fun g => List.mem_toFinset.mpr (hall g),
    fun g hg => List.count_pos_iff.mpr (List.mem_toFinset.mp hg), ?_, fun x => ?_⟩
  · rw [show ∑ g ∈ (l.map gp).toFinset, (l.map gp).count g = (l.map gp).length by simp,
      List.length_map, hl]
    exact Module.finrank_baseChange
  · rw [hchar x, hlc]
    have : (l.map fun τ => (X - C (τ ((1 : Ω) ⊗ₜ[K] ((1 : K) ⊗ₜ[R] x))) : Polynomial Ω)) =
        (l.map gp).map (fun g => X - C (g x)) := by
      simp [List.map_map, Function.comp_def, hgp]
    rw [this, Finset.prod_list_map_count]

private theorem finiteAlgebraRoots_integral {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] {E : Type*} [CommRing E] [Algebra R E] [Module.Finite R E] (x : E) :
    ∃ P : R[X], P.map (algebraMap R (FractionRing R)) = genericCharpoly R E x := by
  classical
  obtain ⟨S, m, -, -, -, hprod⟩ := finiteAlgebraRoots_main (R := R) (E := E)
  let K := FractionRing R
  let Ω := AlgebraicClosure K
  let T := integralClosure R Ω
  have hx : IsIntegral R x := Algebra.IsIntegral.isIntegral x
  have hmem : (genericCharpoly R E x).map (algebraMap K Ω) ∈
      Polynomial.liftsRing (T.val : T →ₐ[R] Ω).toRingHom := by
    rw [hprod x]
    refine prod_mem fun g _ => pow_mem (sub_mem ?_ ?_) _
    · rw [← Polynomial.lifts_iff_liftsRing]
      exact Polynomial.X_mem_lifts _
    · rw [← Polynomial.lifts_iff_liftsRing]
      exact Polynomial.C_mem_lifts (T.val : T →ₐ[R] Ω).toRingHom ⟨g x, hx.map g⟩
  rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hmem
  have hcoeff : ∀ n, (genericCharpoly R E x).coeff n ∈ Set.range (algebraMap R K) := by
    intro n
    obtain ⟨t, ht⟩ := hmem n
    have hint : IsIntegral R (algebraMap K Ω ((genericCharpoly R E x).coeff n)) := by
      rw [Polynomial.coeff_map] at ht
      rw [← ht]
      exact t.2
    have hint' : IsIntegral R ((genericCharpoly R E x).coeff n) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K Ω) (algebraMap K Ω).injective).mp hint
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
    exact ⟨y, hy⟩
  obtain ⟨P, hP⟩ := Polynomial.mem_lifts _ |>.mp
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoeff)
  exact ⟨P, hP⟩

private theorem finiteAlgebraRoots_extend {R T Ω' : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [Algebra.IsIntegral R T] (hinj : Function.Injective (algebraMap R T)) [Field Ω']
    [IsAlgClosed Ω'] (r : R →+* Ω') : ∃ r' : T →+* Ω', r'.comp (algebraMap R T) = r := by
  classical
  have : (RingHom.ker r).IsPrime := RingHom.ker_isPrime r
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker r) ⊥
    (Ideal.comap_bot_le_of_injective _ hinj)
  have := hQ
  let p := Q.comap (algebraMap R T)
  have hp : p = RingHom.ker r := hQc
  let r0 : R ⧸ p →+* Ω' := Ideal.Quotient.lift p r (fun a ha => by
    rw [hp] at ha
    exact ha)
  have hr0 : Function.Injective r0 := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, hp]
    exact hq
  let : Algebra (R ⧸ p) Ω' := r0.toAlgebra
  have : IsTorsionFree (R ⧸ p) Ω' := isTorsionFree_iff_algebraMap_injective.mpr hr0
  have : IsTorsionFree (R ⧸ p) (T ⧸ Q) :=
    isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  have : Algebra.IsAlgebraic (R ⧸ p) (T ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let s : T ⧸ Q →ₐ[R ⧸ p] Ω' := IsAlgClosed.lift
  refine ⟨s.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 : Ideal.Quotient.mk Q (algebraMap R T a) =
      algebraMap (R ⧸ p) (T ⧸ Q) (Ideal.Quotient.mk p a) := rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, AlgHom.commutes]
  rfl

private theorem finiteAlgebraRoots_specialize {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] {E : Type*} [CommRing E] [Algebra R E] [Module.Finite R E]
    {Ω' : Type*} [Field Ω'] [IsAlgClosed Ω'] (r : R →+* Ω') :
    ∃ (S : Finset (GeometricPoint R E)) (m : GeometricPoint R E → ℕ)
      (τ : GeometricPoint R E → (E →+* Ω')), (∀ g, g ∈ S) ∧ (∀ g ∈ S, 1 ≤ m g) ∧
      ∑ g ∈ S, m g = genericRank R E ∧ (∀ g, (τ g).comp (algebraMap R E) = r) ∧
      ∀ (x : E) (P : R[X]), P.map (algebraMap R (FractionRing R)) = genericCharpoly R E x →
        (genericCharpoly R E x).map
            (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))) =
          ∏ g ∈ S, (X - C (g x)) ^ m g ∧
        P.map r = ∏ g ∈ S, (X - C (τ g x)) ^ m g := by
  classical
  obtain ⟨S, m, hS, hm, hsum, hprod⟩ := finiteAlgebraRoots_main (R := R) (E := E)
  let K := FractionRing R
  let Ω := AlgebraicClosure K
  let T := integralClosure R Ω
  have hinj : Function.Injective (algebraMap R T) := by
    intro a b h
    apply IsFractionRing.injective R K
    apply (algebraMap K Ω).injective
    have := congrArg (fun t : T => (t : Ω)) h
    simpa [← IsScalarTower.algebraMap_apply] using this
  obtain ⟨r', hr'⟩ := finiteAlgebraRoots_extend (T := T) hinj r
  have hint : ∀ (g : GeometricPoint R E) (x : E), g x ∈ T := fun g x =>
    (Algebra.IsIntegral.isIntegral x).map g
  let gT : GeometricPoint R E → (E →ₐ[R] T) := fun g => g.codRestrict T (hint g)
  refine ⟨S, m, fun g => r'.comp (gT g).toRingHom, hS, hm, hsum, fun g => ?_, fun x P hP => ?_⟩
  · ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact congrArg (fun f : R →+* Ω' => f a) hr'
  · refine ⟨hprod x, ?_⟩
    have hT : P.map (algebraMap R T) = ∏ g ∈ S, (X - C (gT g x)) ^ m g := by
      apply Polynomial.map_injective (T.val : T →ₐ[R] Ω).toRingHom Subtype.val_injective
      rw [Polynomial.map_map]
      have e1 : ((T.val : T →ₐ[R] Ω).toRingHom).comp (algebraMap R T) =
          (algebraMap K Ω).comp (algebraMap R K) := by
        ext a
        simp [← IsScalarTower.algebraMap_apply]
      rw [e1, ← Polynomial.map_map, hP, hprod x, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun g _ => ?_
      simp [gT]
    rw [← hr', ← Polynomial.map_map, hT, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun g _ => ?_
    simp

variable {R : Type*} [CommRing R] [IsDomain R] {E : Type*} [CommRing E] [Algebra R E]
  [Module.Finite R E]

theorem genericCharpoly_eq_prod_geometricPoint :
    ∃ (S : Finset (GeometricPoint R E)) (m : GeometricPoint R E → ℕ), (∀ g, g ∈ S) ∧
      (∀ g ∈ S, 1 ≤ m g) ∧ ∑ g ∈ S, m g = genericRank R E ∧
      ∀ x : E, (genericCharpoly R E x).map
          (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))) =
        ∏ g ∈ S, (X - C (g x)) ^ m g :=
  finiteAlgebraRoots_main

theorem exists_genericCharpoly_eq_map [IsIntegrallyClosed R] (x : E) :
    ∃ P : R[X], P.map (algebraMap R (FractionRing R)) = genericCharpoly R E x :=
  finiteAlgebraRoots_integral x

theorem genericCharpoly_specialize [IsIntegrallyClosed R] {Ω' : Type*} [Field Ω'] [IsAlgClosed Ω']
    (r : R →+* Ω') :
    ∃ (S : Finset (GeometricPoint R E)) (m : GeometricPoint R E → ℕ)
      (τ : GeometricPoint R E → (E →+* Ω')), (∀ g, g ∈ S) ∧ (∀ g ∈ S, 1 ≤ m g) ∧
      ∑ g ∈ S, m g = genericRank R E ∧ (∀ g, (τ g).comp (algebraMap R E) = r) ∧
      ∀ (x : E) (P : R[X]), P.map (algebraMap R (FractionRing R)) = genericCharpoly R E x →
        (genericCharpoly R E x).map
            (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))) =
          ∏ g ∈ S, (X - C (g x)) ^ m g ∧
        P.map r = ∏ g ∈ S, (X - C (τ g x)) ^ m g :=
  finiteAlgebraRoots_specialize r

end LargeCharacteristic

end
