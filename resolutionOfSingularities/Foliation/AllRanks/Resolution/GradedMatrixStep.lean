import Foliation.AllRanks.Resolution.SaturatedReesFamilies

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ContactIndependence

open Resolution Matrix Polynomial

variable {M : Type*} [CommRing M]

def gradedMatrixSubalgebra {K : ℚ → Ideal M} (hK : IsReesFiltration K) {n : ℕ} (α : Fin n → ℚ) :
    Subalgebra M (Matrix (Fin n) (Fin n) M) where
  carrier := {P | ∀ k m, P k m ∈ K (α m - α k)}
  mul_mem' := by
    intro P Q hP hQ
    show ∀ k m, (P * Q) k m ∈ K (α m - α k)
    intro k m
    rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ (fun l _ => mul_mem_of_isReesFiltration hK (hP k l) (hQ l m) (by linarith))
  one_mem' := by
    show ∀ k m, (1 : Matrix (Fin n) (Fin n) M) k m ∈ K (α m - α k)
    intro k m
    rw [Matrix.one_apply]; split_ifs with h
    · subst h; exact mem_of_isReesFiltration_of_nonpos hK (by simp) _
    · exact Ideal.zero_mem _
  add_mem' := by
    intro P Q hP hQ
    show ∀ k m, (P + Q) k m ∈ K (α m - α k)
    intro k m
    rw [Matrix.add_apply]; exact Ideal.add_mem _ (hP k m) (hQ k m)
  zero_mem' := by
    show ∀ k m, (0 : Matrix (Fin n) (Fin n) M) k m ∈ K (α m - α k)
    intro k m; exact Ideal.zero_mem _
  algebraMap_mem' := by
    intro c
    show ∀ k m, (algebraMap M (Matrix (Fin n) (Fin n) M) c) k m ∈ K (α m - α k)
    intro k m
    rw [Matrix.algebraMap_matrix_apply]; split_ifs with h
    · subst h; exact mem_of_isReesFiltration_of_nonpos hK (by simp) _
    · exact Ideal.zero_mem _

lemma det_mul_mem_of_vecMul_mem {K : ℚ → Ideal M} (hK : IsReesFiltration K) {n : ℕ} (α : Fin n → ℚ) (β : ℚ)
    (N : Matrix (Fin n) (Fin n) M) (hN : ∀ k m, N k m ∈ K (α m - α k)) (c : Fin n → M)
    (hc : ∀ m, vecMul c N m ∈ K (α m - β)) : ∀ k, N.det * c k ∈ K (α k - β) := by
  have hNA : N ∈ gradedMatrixSubalgebra hK α := hN
  have hQA : aeval N N.charpoly.divX ∈ gradedMatrixSubalgebra hK α := by
    rw [← aeval_subalgebra_coe N.charpoly.divX (gradedMatrixSubalgebra hK α) ⟨N, hNA⟩]
    exact Subtype.mem _
  have hNQ : N * aeval N N.charpoly.divX = -(algebraMap M _ (N.charpoly.coeff 0)) := by
    have h0 := aeval_self_charpoly N
    rw [← X_mul_divX_add N.charpoly, _root_.map_add, _root_.map_mul, aeval_X, aeval_C] at h0
    exact eq_neg_of_add_eq_zero_left h0
  intro k
  have hv : vecMul (vecMul c N) (aeval N N.charpoly.divX) = -(N.charpoly.coeff 0 • c) := by
    rw [vecMul_vecMul, hNQ, Algebra.algebraMap_eq_smul_one, vecMul_neg, vecMul_smul, vecMul_one]
  have hmem : vecMul (vecMul c N) (aeval N N.charpoly.divX) k ∈ K (α k - β) := by
    simp only [vecMul, dotProduct]
    exact Ideal.sum_mem _ (fun m _ => mul_mem_of_isReesFiltration hK (hc m) (hQA m k) (by linarith))
  rw [hv] at hmem
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hmem
  rw [det_eq_sign_charpoly_coeff N]
  have e : (-1 : M) ^ Fintype.card (Fin n) * N.charpoly.coeff 0 * c k =
      -((-1) ^ Fintype.card (Fin n)) * (-(N.charpoly.coeff 0 * c k)) := by ring
  rw [e]; exact Ideal.mul_mem_left _ _ hmem

section core
variable (Δ : DerivationDatum M)

def contactMatrix {n : ℕ} (x : Fin n → M) (θ : Fin n → Fin Δ.rank → M) : Matrix (Fin n) (Fin n) M :=
  Matrix.of fun i i' => Δ.action (θ i) (x i')

def adjugateCoeffs {n : ℕ} (x : Fin n → M) (θ : Fin n → Fin Δ.rank → M) (ζ : Fin Δ.rank → M) : Fin n → M :=
  vecMul (fun i' => Δ.action ζ (x i')) (contactMatrix Δ x θ).adjugate

lemma act_det_smul_sub_sum_eq_zero {n : ℕ} (x : Fin n → M) (θ : Fin n → Fin Δ.rank → M) (ζ : Fin Δ.rank → M)
    (m : Fin n) : Δ.action ((contactMatrix Δ x θ).det • ζ - ∑ i, adjugateCoeffs Δ x θ ζ i • θ i) (x m) = 0 := by
  have h : vecMul (adjugateCoeffs Δ x θ ζ) (contactMatrix Δ x θ) = (contactMatrix Δ x θ).det • (fun i' => Δ.action ζ (x i')) := by
    rw [adjugateCoeffs, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
  have hm : ∑ i, adjugateCoeffs Δ x θ ζ i * Δ.action (θ i) (x m) = (contactMatrix Δ x θ).det * Δ.action ζ (x m) := by
    have := congrFun h m
    simpa [vecMul, dotProduct, contactMatrix] using this
  rw [act_sub_vec, act_smul_vec, act_sum_vec]
  simp only [act_smul_vec]
  rw [hm]; ring

variable (q : Ideal M) [hq : q.IsPrime]

lemma det_contactMatrix_not_mem {n : ℕ} (x : Fin n → M) (θ : Fin n → Fin Δ.rank → M)
    (hθx : ∀ i i', i < i' → Δ.action (θ i) (x i') = 0) (hθd : ∀ i, Δ.action (θ i) (x i) ∉ q) :
    (contactMatrix Δ x θ).det ∉ q := by
  rw [det_of_isLowerTriangular (contactMatrix Δ x θ) ?_]
  · exact (q.primeCompl).prod_mem (fun i _ => hθd i)
  · intro i j hij
    simp only [contactMatrix, Matrix.of_apply]
    exact hθx i j (OrderDual.toDual_lt_toDual.mp hij)

lemma hasDegree_of_not_filtrationNontrivialAt {K : ℚ → Ideal M} (hK : IsReesFiltration K)
    (hsat : ∀ e (u y : M), u ∉ q → u * y ∈ K e → y ∈ K e) (h : ¬ FiltrationNontrivialAt q K) :
    ∀ (η : Fin Δ.rank → M) (d : ℚ), Δ.HasDegree K η d := by
  simp only [FiltrationNontrivialAt, not_forall] at h
  obtain ⟨e0, he0, hle⟩ := h
  obtain ⟨y0, hy0, hy0q⟩ := Set.not_subset.mp hle
  have h1 : (1 : M) ∈ K e0 := hsat e0 y0 1 hy0q (by simpa using hy0)
  have hn : ∀ n : ℕ, (1 : M) ∈ K (n * e0) := by
    intro n
    induction n with
    | zero => simpa using mem_of_isReesFiltration_of_nonpos hK (le_refl (0:ℚ)) 1
    | succ n ih =>
      have := mul_mem_of_isReesFiltration hK h1 ih (g := ((n + 1 : ℕ) : ℚ) * e0) (by push_cast; linarith)
      simpa using this
  have hall : ∀ f, (1 : M) ∈ K f := by
    intro f
    obtain ⟨n, hn'⟩ := exists_nat_ge (f / e0)
    have : f ≤ n * e0 := by rwa [div_le_iff₀ he0] at hn'
    exact hK.2.1 this (hn n)
  intro η d e y _
  have := Ideal.mul_mem_left (K (e - d)) (Δ.action η y) (hall (e - d))
  simpa using this

theorem hasDegree_of_annihilates_triangular_contacts {n : ℕ} {K : ℚ → Ideal M} (hK : IsReesFiltration K)
    (hsat : ∀ e (u y : M), u ∉ q → u * y ∈ K e → y ∈ K e) (hnt : FiltrationNontrivialAt q K)
    (α : Fin n → ℚ) (β : ℚ) (x x' : Fin n → M) (θ θ' : Fin n → Fin Δ.rank → M)
    (hθx : ∀ i i', i < i' → Δ.action (θ i) (x i') = 0) (hθd : ∀ i, Δ.action (θ i) (x i) ∉ q)
    (hθx' : ∀ i i', i < i' → Δ.action (θ' i) (x' i') = 0) (hθd' : ∀ i, Δ.action (θ' i) (x' i) ∉ q)
    (hdeg : ∀ i, Δ.HasDegree K (θ i) (α i)) (hx' : ∀ i, x' i ∈ K (α i)) (hβ : ∀ i, β < α i)
    (hG : ∀ η, (∀ i, Δ.action η (x i) = 0) → Δ.HasDegree K η β) :
    ∀ η, (∀ i, Δ.action η (x' i) = 0) → Δ.HasDegree K η β := by
  intro η hη
  have hT := det_contactMatrix_not_mem Δ q x θ hθx hθd
  have hT' := det_contactMatrix_not_mem Δ q x' θ' hθx' hθd'
  let N : Matrix (Fin n) (Fin n) M := Matrix.of fun i m => Δ.action (θ i) (x' m)
  have hN : ∀ i m, N i m ∈ K (α m - α i) := fun i m => hdeg i _ _ (hx' m)
  have hdN : N.det ∉ q := by
    intro hNq
    let E : Matrix (Fin n) (Fin n) M := Matrix.of fun k i => adjugateCoeffs Δ x θ (θ' k) i
    have hrel : ∀ k m, (contactMatrix Δ x θ).det * contactMatrix Δ x' θ' k m - (E * N) k m ∈ q := by
      intro k m
      have h1 := hnt _ (by linarith [hβ m])
        (hG _ (act_det_smul_sub_sum_eq_zero Δ x θ (θ' k)) _ _ (hx' m))
      have h2 : Δ.action ((contactMatrix Δ x θ).det • θ' k - ∑ i, adjugateCoeffs Δ x θ (θ' k) i • θ i) (x' m) =
          (contactMatrix Δ x θ).det * contactMatrix Δ x' θ' k m - (E * N) k m := by
        simp only [act_sub_vec, act_smul_vec, act_sum_vec, Matrix.mul_apply, E, N, contactMatrix, Matrix.of_apply]
      rw [← h2]; exact h1
    have hmat : (Ideal.Quotient.mk q).mapMatrix ((contactMatrix Δ x θ).det • contactMatrix Δ x' θ') =
        (Ideal.Quotient.mk q).mapMatrix (E * N) := by
      ext k m
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      exact Ideal.Quotient.eq.mpr (hrel k m)
    have hdet := congrArg Matrix.det hmat
    rw [← RingHom.map_det, ← RingHom.map_det, det_smul, det_mul, _root_.map_mul, _root_.map_mul,
      (Ideal.Quotient.eq_zero_iff_mem).mpr hNq, MulZeroClass.mul_zero, ← _root_.map_mul,
      Ideal.Quotient.eq_zero_iff_mem] at hdet
    exact mul_not_mem_of_isPrime q (fun h => hT (hq.mem_of_pow_mem _ h)) hT' hdet
  have hψ := act_det_smul_sub_sum_eq_zero Δ x θ η
  have hc : ∀ m, vecMul (adjugateCoeffs Δ x θ η) N m ∈ K (α m - β) := by
    intro m
    have h1 := hG _ hψ _ _ (hx' m)
    have h2 : vecMul (adjugateCoeffs Δ x θ η) N m =
        -Δ.action ((contactMatrix Δ x θ).det • η - ∑ i, adjugateCoeffs Δ x θ η i • θ i) (x' m) := by
      simp only [act_sub_vec, act_smul_vec, act_sum_vec, hη m, MulZeroClass.mul_zero, zero_sub, neg_neg, vecMul,
        dotProduct, N, Matrix.of_apply]
    rw [h2]; exact neg_mem h1
  have hd := det_mul_mem_of_vecMul_mem hK α β N hN _ hc
  intro e y hy
  apply hsat _ (N.det * (contactMatrix Δ x θ).det) _ (mul_not_mem_of_isPrime q hdN hT)
  have key : N.det * (contactMatrix Δ x θ).det * Δ.action η y =
      N.det * Δ.action ((contactMatrix Δ x θ).det • η - ∑ i, adjugateCoeffs Δ x θ η i • θ i) y +
        ∑ i, N.det * (adjugateCoeffs Δ x θ η i * Δ.action (θ i) y) := by
    simp only [act_sub_vec, act_smul_vec, act_sum_vec]
    rw [_root_.mul_sub, Finset.mul_sum]; ring
  rw [key]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hG _ hψ e y hy)) ?_
  refine Ideal.sum_mem _ (fun i _ => ?_)
  rw [← _root_.mul_assoc]
  exact mul_mem_of_isReesFiltration hK (hd i) (hdeg i e y hy) (by linarith)

end core

end Foliation.AllRanks.Resolution.ContactIndependence
