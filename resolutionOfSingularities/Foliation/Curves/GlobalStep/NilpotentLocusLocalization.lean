import Mathlib
import Foliation.Curves.GlobalStep.CotangentNilpotence

namespace Foliation.Curves.GlobalStep

open IsLocalRing GlobalStep

noncomputable section

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

def partialDerivation (bx : Module.Basis (Fin n) A (Ω[A⁄k])) (j : Fin n) : Derivation k A A :=
  (bx.coord j).compDer (KaehlerDifferential.D k A)

lemma partialDerivation_apply (bx : Module.Basis (Fin n) A (Ω[A⁄k])) (j : Fin n) (f : A) :
    partialDerivation bx j f = bx.repr (KaehlerDifferential.D k A f) j := by
  simp [partialDerivation, Module.Basis.coord_apply]

variable (P : Ideal A) [hP : P.IsPrime]

lemma derivation_mem_of_mem_sq (d : Derivation k A A) {z : A} (hz : z ∈ P ^ 2) : d z ∈ P := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
  · intro a b ha hb
    rw [map_add]
    exact Ideal.add_mem _ ha hb

def gradientModPrime (bx : Module.Basis (Fin n) A (Ω[A⁄k])) (f : A) : Fin n → A ⧸ P :=
  fun j => Ideal.Quotient.mk P (partialDerivation bx j f)

def derivationJacobianModPrime (x : Fin n → A) (bx : Module.Basis (Fin n) A (Ω[A⁄k])) (δ : Derivation k A A) :
    Matrix (Fin n) (Fin n) (A ⧸ P) :=
  Matrix.of fun i j => Ideal.Quotient.mk P (bx.repr (KaehlerDifferential.D k A (δ (x i))) j)

variable (x : Fin n → A) (bx : Module.Basis (Fin n) A (Ω[A⁄k]))
  (hbx : ∀ i, bx i = KaehlerDifferential.D k A (x i))

include hbx in
lemma derivation_mem_of_forall_coord_mem (δ : Derivation k A A) (ha : ∀ i, δ (x i) ∈ P) (f : A) : δ f ∈ P := by
  rw [derivation_eq_sum_coord_smul x bx hbx δ f]
  exact Ideal.sum_mem _ fun i _ => by rw [smul_eq_mul]; exact Ideal.mul_mem_left _ _ (ha i)

include hbx in
lemma gradientModPrime_derivation (δ : Derivation k A A) (ha : ∀ i, δ (x i) ∈ P) (f : A) :
    gradientModPrime P bx (δ f) = Matrix.vecMul (gradientModPrime P bx f) (derivationJacobianModPrime P x bx δ) := by
  funext j
  simp only [gradientModPrime, derivationJacobianModPrime, Matrix.vecMul, dotProduct, Matrix.of_apply]
  rw [derivation_eq_sum_coord_smul x bx hbx δ f, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
    (Ideal.Quotient.eq_zero_iff_mem).mpr (ha i), zero_mul, add_zero, partialDerivation_apply, partialDerivation_apply]

include hbx in
lemma gradientModPrime_iterate_derivation (δ : Derivation k A A) (ha : ∀ i, δ (x i) ∈ P) :
    ∀ (m : ℕ) (f : A), gradientModPrime P bx ((⇑δ)^[m] f) = Matrix.vecMul (gradientModPrime P bx f) (derivationJacobianModPrime P x bx δ ^ m)
  | 0, f => by simp
  | m + 1, f => by
    rw [Function.iterate_succ_apply, gradientModPrime_iterate_derivation δ ha m (δ f), gradientModPrime_derivation P x bx hbx δ ha f,
      Matrix.vecMul_vecMul, pow_succ']

include hbx in
lemma gradientModPrime_coord (i : Fin n) : gradientModPrime P bx (x i) = Pi.single i 1 := by
  funext j
  simp only [gradientModPrime, partialDerivation_apply]
  rw [← hbx, Module.Basis.repr_self]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma single_one_vecMul_apply (N : Matrix (Fin n) (Fin n) (A ⧸ P)) (i j : Fin n) :
    Matrix.vecMul (Pi.single i 1) N j = N i j := by
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

variable (R : Type*) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R P] [IsLocalRing R]

lemma algebraMap_mem_maximalIdeal_atPrime_iff (a : A) : algebraMap A R a ∈ maximalIdeal R ↔ a ∈ P :=
  IsLocalization.AtPrime.to_map_mem_maximal_iff R P a

lemma map_algebraMap_eq_maximalIdeal_atPrime : P.map (algebraMap A R) = maximalIdeal R := by
  have h := IsLocalization.map_under P.primeCompl R (maximalIdeal R)
  rw [IsLocalization.AtPrime.under_maximalIdeal R P] at h
  exact h

lemma partialDerivation_mem_of_mem_maximalIdeal_sq (f : A) (hf : algebraMap A R f ∈ maximalIdeal R ^ 2) (j : Fin n) : partialDerivation bx j f ∈ P := by
  have hfP : f ∈ P := (algebraMap_mem_maximalIdeal_atPrime_iff P R f).mp (Ideal.pow_le_self two_ne_zero hf)
  rw [← map_algebraMap_eq_maximalIdeal_atPrime P R, ← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff P.primeCompl R] at hf
  obtain ⟨⟨⟨p, hp⟩, ⟨s, hs⟩⟩, he⟩ := hf
  rw [← map_mul] at he
  obtain ⟨⟨c, hc⟩, hce⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) (S := R) he
  have ht : c * s ∉ P := fun h => (hP.mem_or_mem h).elim hc hs
  have htf : c * s * f ∈ P ^ 2 := by
    have e : c * s * f = c * (f * s) := by ring
    rw [e]
    simp only at hce
    rw [hce]
    exact Ideal.mul_mem_left _ _ hp
  have hd := derivation_mem_of_mem_sq P (partialDerivation bx j) htf
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hd
  have h3 : c * s * partialDerivation bx j f ∈ P := by
    have := Ideal.sub_mem _ hd (Ideal.mul_mem_right (partialDerivation bx j (c * s)) _ hfP)
    simpa using this
  exact (hP.mem_or_mem h3).resolve_left ht

variable {R}

lemma iterate_algebraMap_eq_algebraMap_iterate (δ : Derivation k A A) {T : R → R}
    (hTδ : ∀ a, T (algebraMap A R a) = algebraMap A R (δ a)) (a : A) :
    ∀ m : ℕ, T^[m] (algebraMap A R a) = algebraMap A R ((⇑δ)^[m] a)
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iterate_algebraMap_eq_algebraMap_iterate δ hTδ a m, hTδ]

lemma apply_mem_maximalIdeal_of_derivation_mem_prime (δ : Derivation k A A) {T : R → R} (hT : IsAdditiveLeibniz T)
    (hTδ : ∀ a, T (algebraMap A R a) = algebraMap A R (δ a)) (hδP : ∀ a, δ a ∈ P) (r : R) :
    T r ∈ maximalIdeal R := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
  dsimp only
  have hspec := IsLocalization.mk'_spec R a s
  have h1 := congrArg T hspec
  rw [hT.leibniz, hTδ, hTδ] at h1
  have hu : IsUnit (algebraMap A R s) := IsLocalization.map_units R s
  have h2 : algebraMap A R s * T (IsLocalization.mk' R a s) ∈ maximalIdeal R := by
    have e : algebraMap A R s * T (IsLocalization.mk' R a s) =
        algebraMap A R (δ a) - IsLocalization.mk' R a s * algebraMap A R (δ s) := by
      rw [← h1]; ring
    rw [e]
    exact Ideal.sub_mem _ ((algebraMap_mem_maximalIdeal_atPrime_iff P R _).mpr (hδP a))
      (Ideal.mul_mem_left _ _ ((algebraMap_mem_maximalIdeal_atPrime_iff P R _).mpr (hδP s)))
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h2

include hbx in

theorem notInvariantOrNonnilpotentOnCotangent_localization_iff [Algebra k R] [IsScalarTower k A R]
    [Algebra.FormallySmooth k (R ⧸ maximalIdeal R)] (δ : Derivation k A A) {T : R → R}
    (hT : IsAdditiveLeibniz T) (hTδ : ∀ a, T (algebraMap A R a) = algebraMap A R (δ a)) :
    NotInvariantOrNonnilpotentOnCotangent (maximalIdeal R) T ↔ ¬ ((∀ i, δ (x i) ∈ P) ∧ IsNilpotent (derivationJacobianModPrime P x bx δ)) := by
  constructor
  · rintro hg ⟨ha, r, hr⟩
    have hδP := derivation_mem_of_forall_coord_mem P x bx hbx δ ha
    have hTm := apply_mem_maximalIdeal_of_derivation_mem_prime P δ hT hTδ hδP
    rcases hg with ⟨s, hs⟩ | hg
    · exact hs (hTm s)
    · obtain ⟨z, hz, hzn⟩ := hg r
      apply hzn
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
      dsimp only at hz ⊢
      have haP : a ∈ P := by
        rw [← algebraMap_mem_maximalIdeal_atPrime_iff P R a, ← IsLocalization.mk'_spec R a s]
        exact Ideal.mul_mem_right _ _ hz
      rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
      have hw : algebraMap A R a ∈ maximalIdeal R := (algebraMap_mem_maximalIdeal_atPrime_iff P R a).mpr haP
      have hdiff := iterate_mul_sub_mul_iterate_mem_sq hT hTm (IsLocalization.mk' R (1 : A) s) hw r
      have hmain : T^[r] (algebraMap A R a) ∈ maximalIdeal R ^ 2 := by
        rw [iterate_algebraMap_eq_algebraMap_iterate δ hTδ a r]
        apply mem_maximalIdeal_sq_of_partialDerivation_mem x bx hbx
        · exact (algebraMap_mem_maximalIdeal_atPrime_iff P R _).mpr (iterate_mem_of_forall_apply_mem (T := ⇑δ) hδP haP r)
        · intro j
          rw [algebraMap_mem_maximalIdeal_atPrime_iff P R]
          have hv := gradientModPrime_iterate_derivation P x bx hbx δ ha r a
          rw [hr, Matrix.vecMul_zero] at hv
          have := congrFun hv j
          simp only [gradientModPrime, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, partialDerivation_apply] at this
          exact this
      have := Ideal.add_mem _ hdiff (Ideal.mul_mem_left _ (IsLocalization.mk' R (1 : A) s) hmain)
      simpa using this
  · intro hn
    by_cases ha : ∀ i, δ (x i) ∈ P
    · have hnil : ¬ IsNilpotent (derivationJacobianModPrime P x bx δ) := fun h => hn ⟨ha, h⟩
      right
      intro m
      have hne : derivationJacobianModPrime P x bx δ ^ (m + 1) ≠ 0 := fun h => hnil ⟨m + 1, h⟩
      obtain ⟨i, j, hij⟩ : ∃ i j, (derivationJacobianModPrime P x bx δ ^ (m + 1)) i j ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hne (Matrix.ext fun i j => by simpa using hc i j)
      refine ⟨algebraMap A R (δ (x i)), (algebraMap_mem_maximalIdeal_atPrime_iff P R _).mpr (ha i), ?_⟩
      intro hin
      have e : (⇑δ)^[m] (δ (x i)) = (⇑δ)^[m + 1] (x i) := (Function.iterate_succ_apply _ _ _).symm
      rw [iterate_algebraMap_eq_algebraMap_iterate δ hTδ, e] at hin
      apply hij
      have hv := gradientModPrime_iterate_derivation P x bx hbx δ ha (m + 1) (x i)
      rw [gradientModPrime_coord P x bx hbx] at hv
      have := congrFun hv j
      rw [single_one_vecMul_apply] at this
      rw [← this]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (partialDerivation_mem_of_mem_maximalIdeal_sq P bx R _ hin j)
    · push_neg at ha
      obtain ⟨i, hi⟩ := ha
      left
      refine ⟨algebraMap A R (x i), ?_⟩
      rw [hTδ, algebraMap_mem_maximalIdeal_atPrime_iff P R]
      exact hi

end

end Foliation.Curves.GlobalStep
