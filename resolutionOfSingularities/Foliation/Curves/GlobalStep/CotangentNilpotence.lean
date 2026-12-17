import Mathlib

namespace Foliation.Curves.GlobalStep

open IsLocalRing

section Good

variable {R : Type*} [CommRing R]

def NotInvariantOrNonnilpotentOnCotangent (I : Ideal R) (T : R → R) : Prop :=
  (∃ s, T s ∉ I) ∨ ∀ n : ℕ, ∃ z ∈ I, T^[n] z ∉ I ^ 2

structure IsAdditiveLeibniz (T : R → R) : Prop where
  map_add : ∀ a b, T (a + b) = T a + T b
  leibniz : ∀ a b, T (a * b) = a * T b + b * T a

variable {T : R → R} {I : Ideal R}

lemma IsAdditiveLeibniz.apply_mem_sq (hT : IsAdditiveLeibniz T) (hI : ∀ s, T s ∈ I) {z : R} (hz : z ∈ I ^ 2) :
    T z ∈ I ^ 2 := by
  rw [pow_two] at hz ⊢
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    rw [hT.leibniz]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha (hI b)) (Ideal.mul_mem_mul hb (hI a))
  · intro x y hx hy
    rw [hT.map_add]
    exact Ideal.add_mem _ hx hy

lemma iterate_mem_of_forall_apply_mem (hI : ∀ s, T s ∈ I) {z : R} (hz : z ∈ I) : ∀ n : ℕ, T^[n] z ∈ I
  | 0 => hz
  | n + 1 => by rw [Function.iterate_succ_apply']; exact hI _

lemma iterate_mul_sub_mul_iterate_mem_sq (hT : IsAdditiveLeibniz T) (hI : ∀ s, T s ∈ I) (u : R) {w : R} (hw : w ∈ I) :
    ∀ n : ℕ, T^[n] (u * w) - u * T^[n] w ∈ I ^ 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize he : T^[n] (u * w) - u * T^[n] w = e at ih
    have h1 : T^[n] (u * w) = u * T^[n] w + e := by rw [← he]; ring
    have h2 : T (T^[n] (u * w)) - u * T (T^[n] w) = T^[n] w * T u + T e := by
      rw [h1, hT.map_add, hT.leibniz]; ring
    rw [h2]
    refine Ideal.add_mem _ ?_ (hT.apply_mem_sq hI ih)
    rw [pow_two]
    exact Ideal.mul_mem_mul (iterate_mem_of_forall_apply_mem hI hw n) (hI u)

lemma iterate_mul_sub_pow_mul_iterate_mem_sq (hT : IsAdditiveLeibniz T) (hI : ∀ s, T s ∈ I) (u : R) {z : R} (hz : z ∈ I) :
    ∀ n : ℕ, (fun a => u * T a)^[n] z - u ^ n * T^[n] z ∈ I ^ 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize he : (fun a => u * T a)^[n] z - u ^ n * T^[n] z = e at ih
    have h1 : (fun a => u * T a)^[n] z = u ^ n * T^[n] z + e := by rw [← he]; ring
    have h2 : u * T ((fun a => u * T a)^[n] z) - u ^ (n + 1) * T (T^[n] z) =
        u * (T^[n] z * T (u ^ n) + T e) := by
      rw [h1, hT.map_add, hT.leibniz]; ring
    rw [h2]
    refine Ideal.mul_mem_left _ _ (Ideal.add_mem _ ?_ (hT.apply_mem_sq hI ih))
    rw [pow_two]
    exact Ideal.mul_mem_mul (iterate_mem_of_forall_apply_mem hI hz n) (hI _)

lemma notInvariantOrNonnilpotentOnCotangent_unit_mul_iff (hT : IsAdditiveLeibniz T) {u : R} (hu : IsUnit u) :
    NotInvariantOrNonnilpotentOnCotangent I (fun a => u * T a) ↔ NotInvariantOrNonnilpotentOnCotangent I T := by
  by_cases h : ∃ s, T s ∉ I
  · have h' : ∃ s, u * T s ∉ I := by
      obtain ⟨s, hs⟩ := h
      exact ⟨s, by rwa [Ideal.unit_mul_mem_iff_mem I hu]⟩
    exact ⟨fun _ => Or.inl h, fun _ => Or.inl h'⟩
  · push_neg at h
    have h' : ¬ ∃ s, u * T s ∉ I := by
      push_neg; intro s; exact Ideal.mul_mem_left _ _ (h s)
    have key : ∀ n z, z ∈ I → ((fun a => u * T a)^[n] z ∈ I ^ 2 ↔ T^[n] z ∈ I ^ 2) := by
      intro n z hz
      have hd := iterate_mul_sub_pow_mul_iterate_mem_sq hT h u hz n
      have e1 : (fun a => u * T a)^[n] z ∈ I ^ 2 ↔ u ^ n * T^[n] z ∈ I ^ 2 := by
        constructor
        · intro hm
          have := Ideal.sub_mem _ hm hd
          simpa using this
        · intro hm
          have := Ideal.add_mem _ hd hm
          simpa using this
      rw [e1, Ideal.unit_mul_mem_iff_mem _ (hu.pow n)]
    unfold NotInvariantOrNonnilpotentOnCotangent
    constructor
    · rintro (h1 | h1)
      · exact absurd h1 h'
      · right; intro n; obtain ⟨z, hz, hn⟩ := h1 n; exact ⟨z, hz, by rwa [← key n z hz]⟩
    · rintro (h1 | h1)
      · obtain ⟨s, hs⟩ := h1; exact absurd (h s) hs
      · right; intro n; obtain ⟨z, hz, hn⟩ := h1 n; exact ⟨z, hz, by rwa [key n z hz]⟩

end Good

section Charpoly

open Polynomial

lemma matrix_isNilpotent_iff_charpoly_eq_X_pow {S : Type*} [CommRing S] [IsDomain S] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) S) : IsNilpotent N ↔ N.charpoly = X ^ n := by
  constructor
  · intro h
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
    rw [Fintype.card_fin] at this
    exact sub_eq_zero.mp (IsNilpotent.eq_zero this)
  · intro h
    refine ⟨n, ?_⟩
    have := Matrix.aeval_self_charpoly N
    rwa [h, _root_.map_pow, Polynomial.aeval_X] at this

lemma matrix_charpoly_eq_X_pow_iff_coeff_eq_zero {S : Type*} [CommRing S] [Nontrivial S] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) S) : N.charpoly = X ^ n ↔ ∀ m < n, N.charpoly.coeff m = 0 := by
  have hd : N.charpoly.natDegree = n := by rw [N.charpoly_natDegree_eq_dim, Fintype.card_fin]
  constructor
  · intro h m hm; rw [h, Polynomial.coeff_X_pow, if_neg hm.ne]
  · intro h
    ext m
    rw [Polynomial.coeff_X_pow]
    rcases lt_trichotomy m n with hm | hm | hm
    · rw [h m hm, if_neg hm.ne]
    · rw [if_pos hm, hm]
      have := N.charpoly_monic.coeff_natDegree
      rwa [hd] at this
    · rw [if_neg hm.ne']
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hm)

end Charpoly

section Kaehler

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

lemma derivation_eq_sum_coord_smul {M : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    {n : ℕ} (x : Fin n → A) (bx : Module.Basis (Fin n) A (Ω[A⁄k]))
    (hbx : ∀ i, bx i = KaehlerDifferential.D k A (x i)) (d : Derivation k A M) (f : A) :
    d f = ∑ j, bx.repr (KaehlerDifferential.D k A f) j • d (x j) := by
  rw [← Derivation.liftKaehlerDifferential_comp_D d f]
  conv_lhs => rw [← bx.sum_repr (KaehlerDifferential.D k A f)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hbx, Derivation.liftKaehlerDifferential_comp_D]

end Kaehler

section HardInj

variable {k A R : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing R] [IsLocalRing R]
  [Algebra k R] [Algebra A R] [IsScalarTower k A R]

lemma mem_maximalIdeal_sq_of_partialDerivation_mem [Algebra.FormallySmooth k (R ⧸ maximalIdeal R)] {n : ℕ} (x : Fin n → A)
    (bx : Module.Basis (Fin n) A (Ω[A⁄k])) (hbx : ∀ i, bx i = KaehlerDifferential.D k A (x i))
    (f : A) (hf : algebraMap A R f ∈ maximalIdeal R)
    (hd : ∀ j, algebraMap A R (bx.repr (KaehlerDifferential.D k A f) j) ∈ maximalIdeal R) :
    algebraMap A R f ∈ maximalIdeal R ^ 2 := by
  set m := maximalIdeal R with hm
  have hle : m ^ 2 ≤ m := Ideal.pow_le_self two_ne_zero
  let g : (R ⧸ m ^ 2) →ₐ[k] (R ⧸ m) := Ideal.Quotient.factorₐ k hle
  have hgmk : ∀ r : R, g (Ideal.Quotient.mk (m ^ 2) r) = Ideal.Quotient.mk m r := fun r => rfl
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective hle
  have hsq : ∀ y y' : R ⧸ m ^ 2, g y = 0 → g y' = 0 → y * y' = 0 := by
    intro y y' hy hy'
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective y'
    rw [hgmk, Ideal.Quotient.eq_zero_iff_mem] at hy hy'
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul hy hy'
  have hnil : IsNilpotent (RingHom.ker (g : (R ⧸ m ^ 2) →+* (R ⧸ m))) := by
    refine ⟨2, ?_⟩
    have e : RingHom.ker (g : (R ⧸ m ^ 2) →+* (R ⧸ m)) ^ 2 =
        RingHom.ker (g : (R ⧸ m ^ 2) →+* (R ⧸ m)) * RingHom.ker (g : (R ⧸ m ^ 2) →+* (R ⧸ m)) :=
      pow_two _
    rw [Submodule.zero_eq_bot, eq_bot_iff, e]
    refine Ideal.mul_le.mpr fun y hy y' hy' => ?_
    rw [hsq y y' hy hy']
    exact Ideal.zero_mem _
  let s : (R ⧸ m) →ₐ[k] (R ⧸ m ^ 2) :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (R ⧸ m)) g hg hnil
  have hs : ∀ c, g (s c) = c := fun c =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k (R ⧸ m)) g hg hnil c
  let φ : A →ₐ[k] (R ⧸ m ^ 2) := IsScalarTower.toAlgHom k A (R ⧸ m ^ 2)
  have hφ : ∀ a, φ a = Ideal.Quotient.mk (m ^ 2) (algebraMap A R a) := fun a => rfl
  let L : A →ₗ[k] (R ⧸ m ^ 2) :=
    φ.toLinearMap - (s.toLinearMap ∘ₗ g.toLinearMap ∘ₗ φ.toLinearMap)
  have hL : ∀ a, L a = φ a - s (g (φ a)) := fun a => rfl
  have hLg : ∀ a, g (L a) = 0 := by intro a; rw [hL, map_sub, hs, sub_self]
  let d : Derivation k A (R ⧸ m ^ 2) := Derivation.mk' L (by
    intro a b
    rw [Algebra.smul_def, Algebra.smul_def, hL, hL, hL]
    have e1 : algebraMap A (R ⧸ m ^ 2) a = φ a := rfl
    have e2 : algebraMap A (R ⧸ m ^ 2) b = φ b := rfl
    rw [e1, e2, map_mul, map_mul, map_mul]
    have h0 := hsq (φ a - s (g (φ a))) (φ b - s (g (φ b))) (by rw [map_sub, hs, sub_self])
      (by rw [map_sub, hs, sub_self])
    linear_combination -h0)
  have hdL : ∀ a, d a = L a := fun a => rfl
  have key := derivation_eq_sum_coord_smul x bx hbx d f
  have hgf : g (φ f) = 0 := by
    rw [hφ, hgmk, Ideal.Quotient.eq_zero_iff_mem]; exact hf
  have lhs : d f = φ f := by rw [hdL, hL, hgf, map_zero, sub_zero]
  have rhs : ∑ j, bx.repr (KaehlerDifferential.D k A f) j • d (x j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Algebra.smul_def]
    refine hsq _ _ ?_ (by rw [hdL]; exact hLg _)
    have : algebraMap A (R ⧸ m ^ 2) (bx.repr (KaehlerDifferential.D k A f) j) =
      φ (bx.repr (KaehlerDifferential.D k A f) j) := rfl
    rw [this, hφ, hgmk, Ideal.Quotient.eq_zero_iff_mem]
    exact hd j
  rw [lhs, rhs, hφ, Ideal.Quotient.eq_zero_iff_mem] at key
  exact key

end HardInj

end Foliation.Curves.GlobalStep
