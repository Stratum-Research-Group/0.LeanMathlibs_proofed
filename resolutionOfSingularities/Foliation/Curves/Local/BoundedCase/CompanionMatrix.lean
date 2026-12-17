import Mathlib

namespace Foliation.Curves.Local.BoundedCase

open Polynomial Matrix

section Companion

variable {F : Type*} [Field F]

def companion {n : ℕ} (a : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if (i : ℕ) + 1 = n then -a j else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

noncomputable def lowerPoly {n : ℕ} (a : Fin n → F) : F[X] :=
  ∑ q : Fin n, C (a q) * X ^ (q : ℕ)

noncomputable def companionPoly {n : ℕ} (a : Fin n → F) : F[X] :=
  X ^ n + lowerPoly a

lemma lowerPoly_coeff {n : ℕ} (a : Fin n → F) (j : ℕ) :
    (lowerPoly a).coeff j = if h : j < n then a ⟨j, h⟩ else 0 := by
  simp only [lowerPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin n)]
    · simp
    · intro q _ hq
      rw [if_neg]
      intro hj; apply hq; ext; exact hj.symm
    · simp
  · apply Finset.sum_eq_zero
    intro q _
    rw [if_neg]
    intro hj; exact h (hj ▸ q.isLt)

lemma lowerPoly_degree_lt {n : ℕ} (a : Fin n → F) : degree (lowerPoly a) < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [lowerPoly_coeff, dif_neg (by omega)]

lemma companionPoly_monic {n : ℕ} (a : Fin n → F) : (companionPoly a).Monic :=
  monic_X_pow_add (lowerPoly_degree_lt a)

lemma companionPoly_natDegree {n : ℕ} (a : Fin n → F) : (companionPoly a).natDegree = n := by
  unfold companionPoly
  rw [natDegree_add_eq_left_of_degree_lt] <;> simp [lowerPoly_degree_lt]

lemma lowerPoly_eq_zero_iff {n : ℕ} (a : Fin n → F) : lowerPoly a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have := congrArg (fun p => p.coeff (j : ℕ)) h
    simpa [lowerPoly_coeff, j.isLt] using this
  · rintro rfl
    simp [lowerPoly]

section Action

variable {n : ℕ} (a : Fin n → F)

lemma companion_transpose_mulVec_single (i : Fin n) :
    (companion a)ᵀ *ᵥ Pi.single i 1 = fun j => companion a i j := by
  ext j
  rw [mulVec_single_one]
  rfl

lemma companion_transpose_pow_mulVec (hn : 0 < n) (i : ℕ) (hi : i < n) :
    ((companion a)ᵀ ^ i) *ᵥ Pi.single (⟨0, hn⟩ : Fin n) 1 = Pi.single (⟨i, hi⟩ : Fin n) 1 := by
  induction i with
  | zero => simp only [pow_zero, one_mulVec]
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega), companion_transpose_mulVec_single]
    have hne : m + 1 ≠ n := by omega
    funext j
    simp [companion, Pi.single_apply, Fin.ext_iff, hne]

lemma companion_transpose_pow_n_mulVec (hn : 0 < n) :
    ((companion a)ᵀ ^ n) *ᵥ Pi.single (⟨0, hn⟩ : Fin n) 1 = fun j => -a j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ', ← mulVec_mulVec, companion_transpose_pow_mulVec a hn m (by omega),
    companion_transpose_mulVec_single]
  funext j
  simp [companion]

lemma aeval_mulVec_of_natDegree_lt (hn : 0 < n) (r : F[X]) (hr : r.natDegree < n) :
    (aeval (companion a)ᵀ r) *ᵥ Pi.single (⟨0, hn⟩ : Fin n) 1 = fun j : Fin n => r.coeff (j : ℕ) := by
  rw [aeval_eq_sum_range' hr, Finset.sum_range (fun i => r.coeff i • (companion a)ᵀ ^ i)]
  funext j
  rw [← Matrix.mulVec.addMonoidHomLeft_apply, _root_.map_sum]
  simp only [Matrix.mulVec.addMonoidHomLeft_apply, smul_mulVec,
    companion_transpose_pow_mulVec a hn _ (Fin.isLt _), Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, _root_.mul_one, MulZeroClass.mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]
  · simp

lemma aeval_companionPoly_mulVec (hn : 0 < n) :
    (aeval (companion a)ᵀ (companionPoly a)) *ᵥ Pi.single (⟨0, hn⟩ : Fin n) 1 = 0 := by
  have hlow : (lowerPoly a).natDegree < n := by
    rcases eq_or_ne (lowerPoly a) 0 with h | h
    · rw [h]; simpa using hn
    · exact (natDegree_lt_iff_degree_lt h).mpr (lowerPoly_degree_lt a)
  rw [companionPoly, _root_.map_add, add_mulVec, _root_.map_pow, aeval_X, companion_transpose_pow_n_mulVec a hn,
    aeval_mulVec_of_natDegree_lt a hn _ hlow]
  funext j
  simp [lowerPoly_coeff]

end Action

theorem charpoly_companion_transpose {n : ℕ} (a : Fin n → F) :
    (companion a)ᵀ.charpoly = companionPoly a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [companionPoly, lowerPoly, Matrix.charpoly, Matrix.det_isEmpty]
  set χ := (companion a)ᵀ.charpoly with hχ
  set q := χ - companionPoly a with hq
  have hχm : χ.Monic := charpoly_monic _
  have hχd : χ.natDegree = n := by simp [χ]
  have hdeg : q.natDegree < n := by
    rcases eq_or_ne q 0 with h | h
    · rw [h]; simpa using hn
    · rw [natDegree_lt_iff_degree_lt h]
      have hχ0 : χ ≠ 0 := hχm.ne_zero
      have hpd : (companionPoly a).degree = χ.degree := by
        rw [degree_eq_natDegree hχ0, degree_eq_natDegree (companionPoly_monic a).ne_zero, hχd,
          companionPoly_natDegree]
      have := degree_sub_lt_left hpd.symm hχ0
        (by rw [hχm.leadingCoeff, (companionPoly_monic a).leadingCoeff])
      rwa [degree_eq_natDegree hχ0, hχd] at this
  have hzero : (aeval (companion a)ᵀ q) *ᵥ Pi.single (⟨0, hn⟩ : Fin n) 1 = 0 := by
    rw [hq, _root_.map_sub, sub_mulVec, aeval_companionPoly_mulVec a hn, hχ, aeval_self_charpoly,
      zero_mulVec, sub_zero]
  rw [aeval_mulVec_of_natDegree_lt a hn q hdeg] at hzero
  have : q = 0 := by
    ext j
    by_cases hj : j < n
    · simpa using congrFun hzero ⟨j, hj⟩
    · rw [coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  exact sub_eq_zero.mp this

theorem charpoly_companion {n : ℕ} (a : Fin n → F) :
    (companion a).charpoly = companionPoly a := by
  rw [← charpoly_transpose, charpoly_companion_transpose]

theorem isNilpotent_iff_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) :
    IsNilpotent M ↔ M.charpoly = X ^ Fintype.card ι := by
  constructor
  · intro h
    exact sub_eq_zero.mp (IsNilpotent.eq_zero (isNilpotent_charpoly_sub_pow_of_isNilpotent h))
  · intro h
    refine ⟨Fintype.card ι, ?_⟩
    have := M.aeval_self_charpoly
    rwa [h, _root_.map_pow, aeval_X] at this

theorem isNilpotent_companion_iff {n : ℕ} (a : Fin n → F) :
    IsNilpotent (companion a) ↔ a = 0 := by
  rw [isNilpotent_iff_charpoly_eq, charpoly_companion, Fintype.card_fin, companionPoly,
    add_eq_left, lowerPoly_eq_zero_iff]

theorem isNilpotent_companion_transpose_iff {n : ℕ} (a : Fin n → F) :
    IsNilpotent (companion a)ᵀ ↔ a = 0 := by
  rw [isNilpotent_transpose_iff, isNilpotent_companion_iff]

example : ¬ IsNilpotent (companion (fun _ : Fin 1 => (1 : ℚ))) := by
  rw [isNilpotent_companion_iff]
  intro h
  have := congrFun h 0
  simp at this

end Companion

section Quotient

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem not_isNilpotent_of_mapQ (f : Module.End K V) (U : Submodule K V) (hU : U ≤ U.comap f)
    (h : ¬ IsNilpotent (U.mapQ U f hU)) : ¬ IsNilpotent f :=
  fun hf => h (Module.End.IsNilpotent.mapQ hU hf)

theorem isNilpotent_mapQ_iff_of_basis {c : ℕ} (f : Module.End K V) (U : Submodule K V)
    (hU : U ≤ U.comap f) (z : Fin c → V) (b : Module.Basis (Fin c) K (V ⧸ U))
    (hb : ∀ i, b i = U.mkQ (z i)) (H : Matrix (Fin c) (Fin c) K)
    (hf : ∀ i, f (z i) - ∑ q, H i q • z q ∈ U) :
    IsNilpotent (U.mapQ U f hU) ↔ IsNilpotent H := by
  have hmat : LinearMap.toMatrix b b (U.mapQ U f hU) = Hᵀ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb j, Submodule.mkQ_apply, Submodule.mapQ_apply]
    have h1 : (Submodule.Quotient.mk (f (z j)) : V ⧸ U) = ∑ q, H j q • b q := by
      have := (Submodule.Quotient.mk_eq_zero U).mpr (hf j)
      rw [← Submodule.mkQ_apply, _root_.map_sub, _root_.map_sum, sub_eq_zero] at this
      rw [← Submodule.mkQ_apply, this]
      simp [hb]
    rw [h1, ← Module.Basis.equivFun_symm_apply, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply, transpose_apply]
  rw [← LinearMap.isNilpotent_toMatrix_iff b, hmat, isNilpotent_transpose_iff]

theorem not_isNilpotent_of_quotient_matrix {c : ℕ} (f : Module.End K V) (U : Submodule K V)
    (hU : U ≤ U.comap f) (z : Fin c → V) (b : Module.Basis (Fin c) K (V ⧸ U))
    (hb : ∀ i, b i = U.mkQ (z i)) (H : Matrix (Fin c) (Fin c) K)
    (hf : ∀ i, f (z i) - ∑ q, H i q • z q ∈ U) (hH : ¬ IsNilpotent H) :
    ¬ IsNilpotent f :=
  not_isNilpotent_of_mapQ f U hU (by rwa [isNilpotent_mapQ_iff_of_basis f U hU z b hb H hf])

theorem isNilpotent_iff_of_isCompl {c : ℕ} (f : Module.End K V) (U Z : Submodule K V)
    (hUZ : IsCompl U Z) (hU : ∀ u ∈ U, f u = 0) (bZ : Module.Basis (Fin c) K Z)
    (H : Matrix (Fin c) (Fin c) K) (hf : ∀ i, f (bZ i) = ∑ q, H i q • (bZ q : V)) :
    IsNilpotent f ↔ IsNilpotent H := by
  have hU' : U ≤ U.comap f := fun u hu => by simp [Submodule.mem_comap, hU u hu]
  let b : Module.Basis (Fin c) K (V ⧸ U) :=
    bZ.map (Submodule.quotientEquivOfIsCompl U Z hUZ).symm
  have hb : ∀ i, b i = U.mkQ (bZ i : V) := fun i => by
    simp [b, Submodule.quotientEquivOfIsCompl_symm_apply]
  rw [← isNilpotent_mapQ_iff_of_basis f U hU' (fun i => (bZ i : V)) b hb H
    (fun i => by simp [hf i])]
  constructor
  · exact Module.End.IsNilpotent.mapQ hU'
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [← Submodule.mapQ_pow] at hn
    ext v
    have h1 : (f ^ n) v ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have := congrArg (fun g => g (Submodule.Quotient.mk v)) hn
      simpa using this
    rw [pow_succ', Module.End.mul_apply, hU _ h1, LinearMap.zero_apply]

end Quotient

end Foliation.Curves.Local.BoundedCase
