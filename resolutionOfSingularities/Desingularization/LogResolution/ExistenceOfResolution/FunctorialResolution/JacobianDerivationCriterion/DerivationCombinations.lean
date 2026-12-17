import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.StalkDerivationData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.DerivationCombinations
open IsLocalRing

section

section

variable {R Oy : Type*} [CommRing R] [IsLocalRing R] [CommRing Oy] [IsDomain Oy] [IsLocalRing Oy]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivation_zero (ev : R →+* Oy) {n : ℕ} (D : R → (Fin n → Oy))
    (hA : ∀ a b, ev a = 0 → ev b = 0 → D (a + b) = D a + D b) : D 0 = 0 := by
  have h0 := hA 0 0 (map_zero ev) (map_zero ev)
  rw [add_zero] at h0
  linear_combination -h0

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivation_finset_sum (ev : R →+* Oy) {n : ℕ} (D : R → (Fin n → Oy))
    (hA : ∀ a b, ev a = 0 → ev b = 0 → D (a + b) = D a + D b) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, ev (f i) = 0) : D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivation_zero ev D hA
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, ev (f i) = 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : ev (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero hs
    rw [hA _ _ (hf a (Finset.mem_insert_self a s)) hsum, ih hs]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivation_sum_smul (ev : R →+* Oy) {n c : ℕ} (D : R → (Fin n → Oy))
    (hL : ∀ a b, ev b = 0 → D (a * b) = ev a • D b) (hA : ∀ a b, ev a = 0 → ev b = 0 → D (a + b) = D a + D b)
    (s e : Fin c → R) (he : ∀ i, ev (e i) = 0) : D (∑ i, s i * e i) = ∑ i, ev (s i) • D (e i) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivation_finset_sum ev D hA _ _ (fun i _ => by rw [map_mul, he i, mul_zero])]
  exact Finset.sum_congr rfl fun i _ => hL _ _ (he i)

end

section

variable {R Oy : Type*} [CommRing R] [IsLocalRing R] [CommRing Oy] [IsDomain Oy] [IsLocalRing Oy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivation_combination_of_jacobian_minor (ev : R →+* Oy) {n M c : ℕ} (D : R → (Fin n → Oy)) (w : Oy) (r : Fin M → Fin n → Oy)
    (hL : ∀ a b, ev b = 0 → D (a * b) = ev a • D b) (hA : ∀ a b, ev a = 0 → ev b = 0 → D (a + b) = D a + D b)
    (AA : Matrix (Fin M) (Fin n) R) (gx : Fin M → R) (τ : R) (N h : ℕ) (hN : h + 3 ≤ N)
    (hτ0 : ev τ ≠ 0) (hτm : ev τ ∈ maximalIdeal Oy) (hg0 : ∀ k, ev (gx k) = 0)
    (hgD : ∀ k i, D (gx k) i = ev τ ^ N * w * (ev (AA k i) + ev τ ^ (N - 1) * r k i))
    (f0 : Fin c → Fin M) (J : Fin c → Fin n) (hjac : τ ^ (h + 1) ∈ Ideal.span {(AA.submatrix f0 J).det})
    (e : Fin c → R)
    (he : ∀ i, τ ^ N * (AA.submatrix f0 J).det * e i = (AA.submatrix f0 J).adjugate.mulVec (fun a => gx (f0 a)) i) :
    (∀ i, ev (e i) = 0) ∧
      ∀ i l, ∃ m ∈ maximalIdeal Oy, D (e i) (J l) = w * (1 : Matrix (Fin c) (Fin c) Oy) i l + m := by
  set G := AA.submatrix f0 J with hG
  set t := ev τ with ht
  set GP := G.map ev with hGP
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hjac
  have hevdet : ev G.det = GP.det := RingHom.map_det ev G
  have hadj : ∀ i a, ev (G.adjugate i a) = GP.adjugate i a := by
    intro i a
    exact congrFun (congrFun (RingHom.map_adjugate ev G) i) a
  have hqδ : ev q * GP.det = t ^ (h + 1) := by
    rw [← hevdet, ← map_mul, hq, map_pow]
  have hδ : GP.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hqδ
    exact pow_ne_zero _ hτ0 hqδ.symm
  have htδ : t ^ N * GP.det ≠ 0 := mul_ne_zero (pow_ne_zero _ hτ0) hδ
  have hmv : ∀ i, G.adjugate.mulVec (fun a => gx (f0 a)) i = ∑ a, G.adjugate i a * gx (f0 a) :=
    fun i => rfl
  have hev : ∀ i, ev (e i) = 0 := by
    intro i
    have h1 := congrArg ev (he i)
    rw [hmv, map_sum] at h1
    simp only [map_mul, hg0, mul_zero, Finset.sum_const_zero, map_pow] at h1
    rw [hevdet] at h1
    exact (mul_eq_zero.1 h1).resolve_left htδ
  refine ⟨hev, fun i l => ?_⟩
  have h1 := congrFun (congrArg D (he i)) (J l)
  rw [hmv, hL _ _ (hev i), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.derivation_sum_smul ev D hL hA _ _ (fun a => hg0 (f0 a))] at h1
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hgD, map_mul, map_pow, hevdet, hadj] at h1
  have hsum1 : ∑ a, GP.adjugate i a * ev (AA (f0 a) (J l)) =
      GP.det * (1 : Matrix (Fin c) (Fin c) Oy) i l := by
    have hx := congrFun (congrFun (Matrix.adjugate_mul GP) i) l
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hx
    exact hx
  set S := ∑ a, GP.adjugate i a * r (f0 a) (J l) with hS
  have hsum : ∑ a, GP.adjugate i a * (t ^ N * w * (ev (AA (f0 a) (J l)) + t ^ (N - 1) * r (f0 a) (J l))) =
      t ^ N * w * (∑ a, GP.adjugate i a * ev (AA (f0 a) (J l))) + t ^ N * w * t ^ (N - 1) * S := by
    rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsum, hsum1] at h1
  have hp : t ^ (N - 1) = t ^ (N - h - 2) * t ^ (h + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp, ← hqδ] at h1
  have key : t ^ N * GP.det * (D (e i) (J l) - (w * (1 : Matrix (Fin c) (Fin c) Oy) i l +
      w * t ^ (N - h - 2) * ev q * S)) = 0 := by
    linear_combination h1
  refine ⟨w * t ^ (N - h - 2) * ev q * S, ?_, ?_⟩
  · refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_))
    exact Ideal.pow_mem_of_mem _ hτm _ (by omega)
  · exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left htδ)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianDerivationCriterion.DerivationCombinations
