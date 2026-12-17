import Mathlib
open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

theorem derivation_aeval_eq_sum_pderiv {E K M : Type*} [CommRing E] [CommRing K] [Algebra E K] [AddCommGroup M] [Module K M]
    [Module E M] [IsScalarTower E K M] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : Derivation E K M) (x : σ → K) (P : MvPolynomial σ E) :
    D (aeval x P) = ∑ j, aeval x (pderiv j P) • D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have e : ∀ j, aeval x (pderiv j (p * X k)) =
        (if k = j then aeval x p else 0) + x k * aeval x (pderiv j p) := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : k = j
      · subst h; simp [mul_comm]
      · simp [h, Pi.single_apply, Ne.symm h, mul_comm]
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [e, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.smul_sum, smul_smul]

theorem eq_zero_of_isUnit_det_of_sum_smul_eq_zero {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ K) (hA : IsUnit A.det) (v : σ → M)
    (hv : ∀ i, ∑ j, A i j • v j = 0) : v = 0 := by
  funext k
  have h1 : ∑ i, A⁻¹ k i • (∑ j, A i j • v j) = v k := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have : ∀ j, (∑ i, A⁻¹ k i * A i j) = (A⁻¹ * A) k j := fun j => by simp [Matrix.mul_apply]
    simp only [this, Matrix.nonsing_inv_mul A hA, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← h1]; simp [hv]

theorem isIntegral_and_isSeparable_of_jacobian_det_ne_zero {K E : Type*} [Field K] [Field E] [Algebra K E] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (G : σ → MvPolynomial σ K) (x : σ → E) (hz : ∀ i, aeval x (G i) = 0)
    (hJ : (Matrix.of fun i j => aeval x (pderiv j (G i))).det ≠ 0) :
    ∀ i, IsIntegral K (x i) ∧ IsSeparable K (x i) := by
  classical
  set F := IntermediateField.adjoin K (Set.range x) with hF
  have hx : ∀ i, x i ∈ F := fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
  set xk : σ → F := fun i => ⟨x i, hx i⟩ with hxk
  haveI : Algebra.EssFiniteType K F := by
    rw [IntermediateField.essFiniteType_iff]
    exact IntermediateField.fg_def.2 ⟨Set.range x, Set.finite_range x, rfl⟩
  have hval : ∀ P : MvPolynomial σ K, ((aeval xk P : F) : E) = aeval x P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X, aeval_X, MulMemClass.coe_mul, hp]
  have hzk : ∀ i, aeval xk (G i) = 0 := fun i => by
    apply Subtype.ext; rw [hval]; simpa using hz i
  have hJk : IsUnit (Matrix.of fun i j => aeval xk (pderiv j (G i))).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hJ
    have := congrArg (fun a : F => (a : E)) h0
    simp only [ZeroMemClass.coe_zero] at this
    rw [← this]
    have e := RingHom.map_det (F.val : F →+* E) (Matrix.of fun i j => aeval xk (pderiv j (G i)))
    rw [show ((F.val : F →+* E) ((Matrix.of fun i j => aeval xk (pderiv j (G i))).det)) =
      (((Matrix.of fun i j => aeval xk (pderiv j (G i))).det : F) : E) from rfl] at e
    rw [e]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, hval]
  set D := KaehlerDifferential.D K F
  have hD : ∀ i, D (xk i) = 0 := by
    have := eq_zero_of_isUnit_det_of_sum_smul_eq_zero _ hJk (fun j => D (xk j)) (fun i => by
      simp only [Matrix.of_apply]
      rw [← derivation_aeval_eq_sum_pderiv D xk (G i), hzk i, map_zero])
    exact fun i => congrFun this i
  have hall : ∀ a : F, D a = 0 := by
    rintro ⟨a, ha⟩
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact hD i
    | algebraMap c =>
      have : (⟨algebraMap K E c, IntermediateField.algebraMap_mem _ c⟩ : F) = algebraMap K F c := rfl
      rw [this, Derivation.map_algebraMap]
    | add a b ha hb iha ihb =>
      have : (⟨a + b, add_mem ha hb⟩ : F) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [this, map_add, iha, ihb, add_zero]
    | inv a ha ih =>
      have : (⟨a⁻¹, inv_mem ha⟩ : F) = (⟨a, ha⟩ : F)⁻¹ := rfl
      rw [this, Derivation.leibniz_inv, ih, smul_zero]
    | mul a b ha hb iha ihb =>
      have : (⟨a * b, mul_mem ha hb⟩ : F) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      rw [this, Derivation.leibniz, iha, ihb, smul_zero, smul_zero, add_zero]
  have hsub : Subsingleton (Ω[F⁄K]) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ m : Ω[F⁄K], m = 0 := by
      intro m
      have hm : m ∈ Submodule.span F (Set.range (KaehlerDifferential.D K F)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      have hle : Submodule.span F (Set.range (KaehlerDifferential.D K F)) ≤ ⊥ := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        simpa using hall a
      simpa using hle hm
    rw [key a, key b]
  haveI : Algebra.FormallyUnramified K F := ⟨hsub⟩
  haveI : Algebra.IsSeparable K F :=
    (Algebra.FormallyUnramified.iff_isSeparable (K := K) F).1 inferInstance
  intro i
  have h1 : IsSeparable K (xk i) := Algebra.IsSeparable.isSeparable K (xk i)
  have h2 : IsSeparable K (x i) := by
    have e := minpoly.algHom_eq F.val F.val.injective (xk i)
    unfold IsSeparable at h1 ⊢
    rw [show x i = F.val (xk i) from rfl, e]; exact h1
  exact ⟨h2.isIntegral, h2⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
