import LargeCharacteristic.GenericRank
import LargeCharacteristic.Foundations.Dimension

namespace LargeCharacteristic

open Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R] [IsDomain R]

theorem finiteAlgebraRank_genericRank_eq_finrank (R : Type*) [CommRing R] [IsDomain R]
    (E : Type*) [AddCommGroup E] [Module R E] : genericRank R E = Module.finrank R E := by
  have : FaithfulSMul R (FractionRing R) :=
    (faithfulSMul_iff_algebraMap_injective R _).mpr (IsFractionRing.injective R _)
  exact (TensorProduct.isBaseChange R E (FractionRing R)).finrank_eq

theorem genericRank_eq_add_of_exact {E' E E'' : Type*} [AddCommGroup E'] [Module R E']
    [AddCommGroup E] [Module R E] [AddCommGroup E''] [Module R E''] [Module.Finite R E]
    (f : E' →ₗ[R] E) (g : E →ₗ[R] E'') (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    genericRank R E = genericRank R E' + genericRank R E'' := by
  simp only [finiteAlgebraRank_genericRank_eq_finrank]
  have h1 := (LinearMap.range f).finrank_quotient_add_finrank
  have h2 : Module.finrank R (LinearMap.range f) = Module.finrank R E' :=
    (LinearEquiv.ofInjective f hf).finrank_eq.symm
  have h3 : Module.finrank R (E ⧸ LinearMap.range f) = Module.finrank R E'' :=
    ((Submodule.quotEquivOfEq _ _ hfg).trans (g.quotKerEquivOfSurjective hg)).finrank_eq
  omega

theorem genericRank_eq_zero_iff {E : Type*} [AddCommGroup E] [Module R E] [Module.Finite R E] :
    genericRank R E = 0 ↔ ∃ r : R, r ≠ 0 ∧ ∀ e : E, r • e = 0 := by
  rw [finiteAlgebraRank_genericRank_eq_finrank, Module.finrank_eq_zero_iff_isTorsion]
  constructor
  · intro hM
    obtain ⟨r, hr1, hr2⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
    exact ⟨r, nonZeroDivisors.ne_zero hr2, fun e => (Submodule.mem_annihilator.mp hr1) e
      Submodule.mem_top⟩
  · rintro ⟨r, hr, h⟩ e
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, h e⟩

theorem genericRank_baseChange {R' : Type*} [CommRing R'] [IsDomain R'] [Algebra R R']
    (h : Function.Injective (algebraMap R R')) {E : Type*} [AddCommGroup E] [Module R E]
    [Module.Finite R E] : genericRank R' (R' ⊗[R] E) = genericRank R E := by
  have : FaithfulSMul R R' := (faithfulSMul_iff_algebraMap_injective R R').mpr h
  rw [finiteAlgebraRank_genericRank_eq_finrank, finiteAlgebraRank_genericRank_eq_finrank]
  exact (TensorProduct.isBaseChange R E R').finrank_eq

private theorem finiteAlgebraRank_charpoly_eq_of_comm {K M N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (e : M ≃ₗ[K] N) (φ : Module.End K M) (ψ : Module.End K N) (h : ∀ x, e (φ x) = ψ (e x)) :
    ψ.charpoly = φ.charpoly := by
  have hc : e.conj φ = ψ := by
    ext x
    rw [LinearEquiv.conj_apply_apply, h, LinearEquiv.apply_symm_apply]
  rw [← hc, LinearEquiv.charpoly_conj]

open Module.Basis in

private theorem finiteAlgebraRank_charpoly_eq_mul {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (W : Submodule K V) (e : Module.End K V)
    (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  classical
  let bW := Module.Free.chooseBasis K W
  let bQ := Module.Free.chooseBasis K (V ⧸ W)
  let b := sumQuot bW bQ
  let A := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix (Module.Free.ChooseBasisIndex K W) (Module.Free.ChooseBasisIndex K (V ⧸ W)) K :=
    Matrix.of fun i l ↦ (b.repr (e (b (Sum.inr l)))) (Sum.inl i)
  let D := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  have hb : LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D := by
    ext u v
    cases u with
    | inl i =>
      cases v with
      | inl k =>
        simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
        apply sumQuot_repr_inl_of_mem
      | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
    | inr j =>
      cases v with
      | inl k =>
        suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact he (Submodule.coe_mem (bW k))
      | inr l =>
        simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr, Matrix.fromBlocks_apply₂₂, b, D]
        rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
        simp
  rw [← LinearMap.charpoly_toMatrix e b, hb, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

theorem genericCharpoly_baseChange {R' : Type*} [CommRing R'] [IsDomain R'] [Algebra R R']
    (h : Function.Injective (algebraMap R R')) {E : Type*} [CommRing E] [Algebra R E]
    [Module.Finite R E] (x : E) :
    genericCharpoly R' (R' ⊗[R] E) ((1 : R') ⊗ₜ[R] x) =
      (genericCharpoly R E x).map (IsFractionRing.lift (A := R) (K := FractionRing R)
        (g := (algebraMap R' (FractionRing R')).comp (algebraMap R R'))
        ((IsFractionRing.injective R' (FractionRing R')).comp h)) := by
  set ι : FractionRing R →+* FractionRing R' := IsFractionRing.lift (A := R)
    (K := FractionRing R) (g := (algebraMap R' (FractionRing R')).comp (algebraMap R R'))
    ((IsFractionRing.injective R' (FractionRing R')).comp h) with hι
  let _ : Algebra (FractionRing R) (FractionRing R') := ι.toAlgebra
  have : IsScalarTower R (FractionRing R) (FractionRing R') :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap R (FractionRing R') r = ι (algebraMap R (FractionRing R) r)
      rw [hι, IsFractionRing.lift_algebraMap, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply])
  let Φ : FractionRing R' ⊗[R'] (R' ⊗[R] E) ≃ₗ[FractionRing R']
      FractionRing R' ⊗[FractionRing R] (FractionRing R ⊗[R] E) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R R' (FractionRing R') (FractionRing R')
      E).trans (TensorProduct.AlgebraTensorModule.cancelBaseChange R (FractionRing R)
      (FractionRing R') (FractionRing R') E).symm
  have hΦ : ∀ z, Φ (Algebra.lmul (FractionRing R') (FractionRing R' ⊗[R'] (R' ⊗[R] E))
      ((1 : FractionRing R') ⊗ₜ[R'] ((1 : R') ⊗ₜ[R] x)) z) =
      (Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E)
        ((1 : FractionRing R) ⊗ₜ[R] x)).baseChange (FractionRing R') (Φ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul k w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul r e => simp [Φ, Algebra.TensorProduct.tmul_mul_tmul]
      | add w₁ w₂ h₁ h₂ =>
        simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add]
      rw [h₁, h₂]
  unfold genericCharpoly
  rw [← finiteAlgebraRank_charpoly_eq_of_comm Φ _ _ hΦ, LinearMap.charpoly_baseChange]
  rfl

theorem charpoly_baseChange_eq_mul_of_exact {E' E E'' : Type*} [AddCommGroup E'] [Module R E']
    [AddCommGroup E] [Module R E] [AddCommGroup E''] [Module R E''] [Module.Finite R E']
    [Module.Finite R E] [Module.Finite R E''] (f : E' →ₗ[R] E) (g : E →ₗ[R] E'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) (φ' : Module.End R E') (φ : Module.End R E)
    (φ'' : Module.End R E'') (h₁ : f ∘ₗ φ' = φ ∘ₗ f) (h₂ : g ∘ₗ φ = φ'' ∘ₗ g) :
    (φ.baseChange (FractionRing R)).charpoly =
      (φ'.baseChange (FractionRing R)).charpoly * (φ''.baseChange (FractionRing R)).charpoly := by
  have hfK : Function.Injective (f.baseChange (FractionRing R)) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hgK : Function.Surjective (g.baseChange (FractionRing R)) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective _ hg
  have hex : LinearMap.range (f.baseChange (FractionRing R)) =
      LinearMap.ker (g.baseChange (FractionRing R)) := by
    have h0 : Function.Exact f g := LinearMap.exact_iff.mpr hfg.symm
    have h1 : Function.Exact (f.baseChange (FractionRing R)) (g.baseChange (FractionRing R)) := by
      rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
      exact lTensor_exact _ h0 hg
    exact (LinearMap.exact_iff.mp h1).symm
  have c1 : ∀ y, φ.baseChange (FractionRing R) (f.baseChange (FractionRing R) y) =
      f.baseChange (FractionRing R) (φ'.baseChange (FractionRing R) y) := by
    intro y
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, h₁]
  have c2 : ∀ y, g.baseChange (FractionRing R) (φ.baseChange (FractionRing R) y) =
      φ''.baseChange (FractionRing R) (g.baseChange (FractionRing R) y) := by
    intro y
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, h₂]
  have he : LinearMap.range (f.baseChange (FractionRing R)) ≤
      (LinearMap.range (f.baseChange (FractionRing R))).comap (φ.baseChange (FractionRing R)) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨φ'.baseChange (FractionRing R) y, (c1 y).symm⟩
  rw [finiteAlgebraRank_charpoly_eq_mul _ _ he]
  congr 1
  · exact finiteAlgebraRank_charpoly_eq_of_comm (LinearEquiv.ofInjective _ hfK) _ _
      (fun y => Subtype.ext (by simp [c1]))
  · refine (finiteAlgebraRank_charpoly_eq_of_comm ((Submodule.quotEquivOfEq _ _ hex).trans
      ((g.baseChange (FractionRing R)).quotKerEquivOfSurjective hgK)) _ _ ?_).symm
    intro q
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    simp [c2]

theorem aeval_eq_zero_of_torsionFree {E : Type*} [CommRing E] [Algebra R E] [Module.Finite R E]
    (hE : ∀ (r : R) (e : E), r • e = 0 → r = 0 ∨ e = 0) (x : E) (P : R[X])
    (hP : P.map (algebraMap R (FractionRing R)) = genericCharpoly R E x) :
    aeval x P = 0 := by
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : E →ₐ[R] FractionRing R ⊗[R] E) := by
    intro a b hab
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors R)
      (f := TensorProduct.mk R (FractionRing R) E 1) (x₁ := a) (x₂ := b) hab
    have hc' : (c : R) • (a - b) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact hc
    rcases hE _ _ hc' with h0 | h0
    · exact absurd h0 (nonZeroDivisors.ne_zero c.2)
    · exact sub_eq_zero.mp h0
  apply hinj
  rw [map_zero, ← Polynomial.aeval_algHom_apply]
  have hx : (Algebra.TensorProduct.includeRight : E →ₐ[R] FractionRing R ⊗[R] E) x =
      (1 : FractionRing R) ⊗ₜ[R] x := rfl
  rw [hx, ← Polynomial.aeval_map_algebraMap (FractionRing R), hP]
  exact aeval_genericCharpoly x

theorem genericRank_eq_zero_of_ringKrullDim_lt {k E : Type*} [Field k] {n : ℕ} [CommRing E]
    [Algebra (MvPowerSeries (Fin n) k) E] [Module.Finite (MvPowerSeries (Fin n) k) E]
    (h : ringKrullDim E < n) : genericRank (MvPowerSeries (Fin n) k) E = 0 := by
  have : IsDomain (MvPowerSeries (Fin n) k) := NoZeroDivisors.to_isDomain _
  rw [genericRank_eq_zero_iff]
  by_contra hne
  push Not at hne
  have hinj : Function.Injective (algebraMap (MvPowerSeries (Fin n) k) E) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    obtain ⟨e, he⟩ := hne a ha0
    exact he (by rw [Algebra.smul_def, ha, zero_mul])
  rw [← ringKrullDim_eq_of_isIntegral hinj, ringKrullDim_mvPowerSeries, Fintype.card_fin] at h
  exact lt_irrefl _ h

end LargeCharacteristic
