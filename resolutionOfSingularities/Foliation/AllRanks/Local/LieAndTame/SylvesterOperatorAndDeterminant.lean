import Foliation.AllRanks.Local.IndEtale.StandardFacts
namespace Foliation.AllRanks.Local.LieAndTame end Foliation.AllRanks.Local.LieAndTame

universe u v

namespace Foliation.AllRanks.Local.IndEtale

open Polynomial

section Sylvester

open Matrix

variable {F : Type u} [Field F] {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def _root_.Foliation.AllRanks.Local.LieAndTame.sylvesterMap (A₁ : Matrix m m F) (A₂ : Matrix n n F) : Matrix n m F →ₗ[F] Matrix n m F where
  toFun C := C * A₁ - A₂ * C
  map_add' C C' := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c C := by simp [smul_sub, Matrix.smul_mul, Matrix.mul_smul]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.mul_pow_eq_pow_mul_of_mul_eq {A₁ : Matrix m m F} {A₂ : Matrix n n F} {C : Matrix n m F} (h : C * A₁ = A₂ * C)
    (k : ℕ) : C * A₁ ^ k = A₂ ^ k * C := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.mul_aeval_eq_aeval_mul_of_mul_eq {A₁ : Matrix m m F} {A₂ : Matrix n n F} {C : Matrix n m F} (h : C * A₁ = A₂ * C)
    (p : F[X]) : C * aeval A₁ p = aeval A₂ p * C := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, LieAndTame.mul_pow_eq_pow_mul_of_mul_eq h]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.sylvesterMap_injective_of_isCoprime_charpoly (A₁ : Matrix m m F) (A₂ : Matrix n n F)
    (h : IsCoprime A₁.charpoly A₂.charpoly) : Function.Injective (LieAndTame.sylvesterMap A₁ A₂) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro C hC
  have hC' : C * A₁ = A₂ * C := sub_eq_zero.1 hC
  obtain ⟨U, V, hUV⟩ := h
  have h1 : aeval A₁ (A₂.charpoly * V) = 1 := by
    have := congrArg (aeval A₁) hUV
    rw [_root_.map_add, _root_.map_mul, Matrix.aeval_self_charpoly, MulZeroClass.mul_zero, zero_add, _root_.map_one] at this
    rw [mul_comm]; exact this
  have h2 : C * aeval A₁ A₂.charpoly = 0 := by
    rw [LieAndTame.mul_aeval_eq_aeval_mul_of_mul_eq hC', Matrix.aeval_self_charpoly, Matrix.zero_mul]
  calc C = C * aeval A₁ (A₂.charpoly * V) := by rw [h1, Matrix.mul_one]
    _ = (C * aeval A₁ A₂.charpoly) * aeval A₁ V := by rw [_root_.map_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h2, Matrix.zero_mul]

def _root_.Foliation.AllRanks.Local.LieAndTame.SylvesterBijectiveOfCoprimeCharpoly : Prop :=
  ∀ (F : Type u) [Field F] (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A₁ : Matrix m m F) (A₂ : Matrix n n F),
    IsCoprime A₁.charpoly A₂.charpoly → Function.Bijective (fun C : Matrix n m F => C * A₁ - A₂ * C)

theorem _root_.Foliation.AllRanks.Local.LieAndTame.sylvesterBijectiveOfCoprimeCharpoly : LieAndTame.SylvesterBijectiveOfCoprimeCharpoly.{u} := by
  intro F _ m n _ _ _ _ A₁ A₂ h
  have hi := LieAndTame.sylvesterMap_injective_of_isCoprime_charpoly A₁ A₂ h
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

def _root_.Foliation.AllRanks.Local.LieAndTame.sylvesterMatrix {R : Type*} [CommRing R] (A₁ : Matrix m m R) (A₂ : Matrix n n R) : Matrix (n × m) (n × m) R :=
  fun p q => (if p.1 = q.1 then A₁ q.2 p.2 else 0) - (if p.2 = q.2 then A₂ p.1 q.1 else 0)

theorem _root_.Foliation.AllRanks.Local.LieAndTame.sylvesterMatrix_mulVec {R : Type*} [CommRing R] (A₁ : Matrix m m R) (A₂ : Matrix n n R) (C : Matrix n m R) :
    LieAndTame.sylvesterMatrix A₁ A₂ *ᵥ (fun q => C q.1 q.2) = fun p => (C * A₁ - A₂ * C) p.1 p.2 := by
  funext p
  obtain ⟨a, b⟩ := p
  simp [Matrix.mulVec, dotProduct, LieAndTame.sylvesterMatrix, Fintype.sum_prod_type, Matrix.mul_apply, mul_comm]
  simp only [_root_.mul_sub, Finset.sum_sub_distrib, mul_ite, MulZeroClass.mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1 <;> simp [mul_comm]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.sylvesterMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A₁ : Matrix m m R)
    (A₂ : Matrix n n R) : (LieAndTame.sylvesterMatrix A₁ A₂).map f = LieAndTame.sylvesterMatrix (A₁.map f) (A₂.map f) := by
  ext p q
  simp only [Matrix.map_apply, LieAndTame.sylvesterMatrix, _root_.map_sub, apply_ite f, _root_.map_zero]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.isCoprime_charpoly_of_sylvester_injective (A₁ : Matrix m m F) (A₂ : Matrix n n F)
    (h : Function.Injective (fun C : Matrix n m F => C * A₁ - A₂ * C)) : IsCoprime A₁.charpoly A₂.charpoly := by
  classical

  have hdet : (LieAndTame.sylvesterMatrix A₁ A₂).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hC : (fun C : Matrix n m F => C * A₁ - A₂ * C) (fun i j => w (i, j)) =
        (fun C : Matrix n m F => C * A₁ - A₂ * C) 0 := by
      have := LieAndTame.sylvesterMatrix_mulVec A₁ A₂ (fun i j => w (i, j))
      simp only [Prod.mk.eta] at this
      rw [hw0] at this
      ext i j
      have := congrFun this (i, j)
      simpa using this.symm
    have := h hC
    apply hw
    funext q
    have := congrFun (congrFun this q.1) q.2
    simpa using this
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) _ _).2 fun a => ?_
  let φ : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  have e1 : ((Matrix.scalar m a) - A₁.map φ).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]; exact h1
  have e2 : ((Matrix.scalar n a) - A₂.map φ).det = 0 := by
    rw [← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]; exact h2
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e1
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e2
  have hu1 : u ᵥ* A₁.map φ = a • u := by
    rw [Matrix.vecMul_sub, sub_eq_zero] at hu0
    rw [← hu0]; ext j; simp [Matrix.vecMul, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
  have hv1 : A₂.map φ *ᵥ v = a • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
    rw [← hv0]; ext j; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hu
  let C' : Matrix n m (AlgebraicClosure F) := Matrix.of fun i j => v i * u j
  have hC' : C' * A₁.map φ - A₂.map φ * C' = 0 := by
    ext i j
    have hu2 := congrFun hu1 j
    have hv2 := congrFun hv1 i
    simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul] at hu2 hv2
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, C', Matrix.of_apply]
    have r1 : ∑ k, v i * u k * (A₁.map φ) k j = v i * (a * u j) := by
      rw [← hu2, Finset.mul_sum]; simp [_root_.mul_assoc]
    have r2 : ∑ k, (A₂.map φ) i k * (v k * u j) = a * v i * u j := by
      rw [← hv2, Finset.sum_mul]; simp [_root_.mul_assoc]
    rw [r1, r2]; ring
  have hdet' : (LieAndTame.sylvesterMatrix (A₁.map φ) (A₂.map φ)).det ≠ 0 := by
    rw [← LieAndTame.sylvesterMatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (_root_.map_ne_zero_iff φ φ.injective).2 hdet
  have hz := LieAndTame.sylvesterMatrix_mulVec (A₁.map φ) (A₂.map φ) C'
  rw [hC'] at hz
  have hz' : LieAndTame.sylvesterMatrix (A₁.map φ) (A₂.map φ) *ᵥ (fun q => C' q.1 q.2) = 0 := by
    rw [hz]; funext p; simp
  by_cases hw : (fun q : n × m => C' q.1 q.2) = 0
  · have := congrFun hw (i0, j0)
    simp only [C', Matrix.of_apply, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h' | h'
    · exact hi0 h'
    · exact hj0 h'
  · exact hdet' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hw, hz'⟩)

theorem _root_.Foliation.AllRanks.Local.LieAndTame.sylvester_bijective_iff_isCoprime_charpoly : SylvesterBijectiveIffCoprime.{u} := by
  intro F _ m n _ _ _ _ A₁ A₂
  refine ⟨fun hb => LieAndTame.isCoprime_charpoly_of_sylvester_injective A₁ A₂ hb.1, fun h => LieAndTame.sylvesterBijectiveOfCoprimeCharpoly F m n A₁ A₂ h⟩

end Sylvester

section Jacobi

variable {R : Type u} {F : Type v} [CommRing R] [Field F] [Algebra R F]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.derivation_prod_eq_sum_prod_erase {ι : Type*} [DecidableEq ι] (D : Derivation R F F) (f : ι → F) (s : Finset ι) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.smul_sum, smul_eq_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne (Ne.symm hia), Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)),
      smul_eq_mul, mul_assoc]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.derivation_prod_univ_eq_sum_update {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Derivation R F F) (f : ι → F) :
    D (∏ i, f i) = ∑ i, ∏ j, Function.update f i (D (f i)) j := by
  rw [LieAndTame.derivation_prod_eq_sum_prod_erase]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), mul_comm, Finset.sdiff_singleton_eq_erase]

variable {n : Type} [Fintype n] [DecidableEq n]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.derivation_det_eq_trace_adjugate_mul (D : Derivation R F F) (T : Matrix n n F) :
    D T.det = Matrix.trace (T.adjugate * T.map D) := by
  have key : ∀ i : n, (T.updateCol i (fun r => D (T r i))).det = ∑ r, T.adjugate i r * D (T r i) := by
    intro i
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp [Matrix.mulVec, dotProduct]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, ← key]
  simp only [Matrix.det_apply]
  rw [_root_.map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, LieAndTame.derivation_prod_univ_eq_sum_update, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.trace_map_derivation_mul_inv_eq_div_det : TraceLogDerivativeDet.{u, v} := by
  intro R F _ _ _ D n _ _ T hT
  rw [LieAndTame.derivation_det_eq_trace_adjugate_mul, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm, smul_eq_mul, div_eq_inv_mul]

end Jacobi

end Foliation.AllRanks.Local.IndEtale
