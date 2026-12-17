import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.EvaluationAtOne
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum HomogeneousLocalization

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {S : Subalgebra R (MvPolynomial Unit K)}

theorem isIntegral_of_mem_homogeneousIntegralClosure {x : MvPolynomial Unit K} (hx : x ∈ homogeneousIntegralClosure (univariateGrading R K) S) : IsIntegral S x := by
  refine Submodule.iSup_induction _ (motive := fun x => IsIntegral S x) ((mem_homogeneousIntegralClosure _ _).1 hx) ?_ ?_ ?_
  · intro n x hx; exact hx.2
  · exact isIntegral_zero
  · intro a b ha hb; exact ha.add hb

variable {d : ℕ} {f : homogeneousIntegralClosure (univariateGrading R K) S} (hf : f ∈ homogeneousIntegralClosureGrading (univariateGrading R K) S d)
  (hf0 : evalOne (f : MvPolynomial Unit K) ≠ 0)

include hf0 in
theorem isUnit_evalOne_comp_val : IsUnit ((evalOne.comp (homogeneousIntegralClosure (univariateGrading R K) S).val.toRingHom) f) := hf0.isUnit

noncomputable def awayHomogeneousIntegralClosureToField : Away (homogeneousIntegralClosureGrading (univariateGrading R K) S) f →+* K :=
  (IsLocalization.Away.lift f (S := Localization.Away f) (isUnit_evalOne_comp_val hf0)).comp
    (algebraMap (Away (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) (Localization.Away f))

include hf in
theorem awayHomogeneousIntegralClosureToField_mk_mul_evalOne_pow (n : ℕ) (b : homogeneousIntegralClosure (univariateGrading R K) S) (hb : b ∈ homogeneousIntegralClosureGrading (univariateGrading R K) S (n • d)) :
    awayHomogeneousIntegralClosureToField hf0 (Away.mk _ hf n b hb) * evalOne (f : MvPolynomial Unit K) ^ n = evalOne (b : MvPolynomial Unit K) := by
  have h := congrArg (IsLocalization.Away.lift f (S := Localization.Away f) (isUnit_evalOne_comp_val hf0))
    (localizationMk_mul_algebraMap_pow f n b)
  rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
  simpa [awayHomogeneousIntegralClosureToField, Away.val_mk] using h

include hf in
theorem awayHomogeneousIntegralClosureToField_injective : Function.Injective (awayHomogeneousIntegralClosureToField (S := S) hf0) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective _ hf z
  have h1 := awayHomogeneousIntegralClosureToField_mk_mul_evalOne_pow hf hf0 n b hb
  rw [hz, zero_mul] at h1
  have hb0 : b = 0 := Subtype.ext (eq_zero_of_evalOne_eq_zero hb.1 h1.symm)
  subst hb0
  apply val_injective
  simp [Away.val_mk, Localization.mk_zero]

include hf in
theorem exists_awayHomogeneousIntegralClosureToField_eq (z : K) (hz : (awayHomogeneousIntegralClosureToField hf0).IsIntegralElem z) : ∃ w, awayHomogeneousIntegralClosureToField hf0 w = z := by
  classical
  obtain ⟨p, hm, hp⟩ := hz
  set k := p.natDegree
  choose n b hb hab using fun j => Away.mk_surjective _ hf (p.coeff j)
  set m := ∑ j ∈ Finset.range k, n j
  have hnm : ∀ j ∈ Finset.range k, n j ≤ m := fun j hj =>
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hj
  have hF : (f : MvPolynomial Unit K) ∈ univariateGrading R K d := hf.1
  have iden : ∀ j, ((b j : homogeneousIntegralClosure (univariateGrading R K) S) : MvPolynomial Unit K) =
      MvPolynomial.C (awayHomogeneousIntegralClosureToField hf0 (p.coeff j)) * (f : MvPolynomial Unit K) ^ (n j) := by
    intro j
    have h1 := awayHomogeneousIntegralClosureToField_mk_mul_evalOne_pow hf hf0 (n j) (b j) (hb j)
    rw [hab j] at h1
    have hbj : ((b j : homogeneousIntegralClosure (univariateGrading R K) S) : MvPolynomial Unit K) ∈ univariateGrading R K (n j • d) := (hb j).1
    rw [eq_C_evalOne_mul_X_pow hbj, eq_C_evalOne_mul_X_pow hF, ← h1]
    simp only [map_mul, map_pow, mul_pow, ← pow_mul, smul_eq_mul]
    ring
  set y : MvPolynomial Unit K := MvPolynomial.C z * (f : MvPolynomial Unit K) ^ m
  set c : ℕ → MvPolynomial Unit K := fun j =>
    ((b j : homogeneousIntegralClosure (univariateGrading R K) S) : MvPolynomial Unit K) * (f : MvPolynomial Unit K) ^ (m * (k - j) - n j)
  have hev : z ^ k + ∑ j ∈ Finset.range k, awayHomogeneousIntegralClosureToField hf0 (p.coeff j) * z ^ j = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
      one_mul, add_comm] at hp
    exact hp
  have heq : y ^ k + ∑ j ∈ Finset.range k, c j * y ^ j = 0 := by
    have hterm : ∀ j ∈ Finset.range k, c j * y ^ j =
        MvPolynomial.C (awayHomogeneousIntegralClosureToField hf0 (p.coeff j) * z ^ j) * (f : MvPolynomial Unit K) ^ (m * k) := by
      intro j hj
      have hjk := Finset.mem_range.1 hj
      obtain ⟨e, he⟩ : ∃ e, e = m * (k - j) - n j := ⟨_, rfl⟩
      have e1 : n j + e = m * (k - j) := by
        rw [he]
        exact Nat.add_sub_cancel' (le_trans (hnm j hj) (Nat.le_mul_of_pos_right m (Nat.sub_pos_of_lt hjk)))
      have e2 : m * (k - j) + m * j = m * k := by rw [← mul_add, Nat.sub_add_cancel hjk.le]
      have e3 : m * k = n j + e + m * j := by rw [e1, e2]
      simp only [c, y, iden j, ← he]
      rw [e3, pow_add, pow_add, mul_pow, ← pow_mul, map_mul, map_pow]
      ring
    have hlead : y ^ k = MvPolynomial.C (z ^ k) * (f : MvPolynomial Unit K) ^ (m * k) := by
      simp only [y, mul_pow, ← pow_mul, map_pow]
    rw [hlead, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← add_mul, ← map_sum, ← map_add, hev,
      map_zero, zero_mul]
  have hc : ∀ j, IsIntegral S (c j) := fun j => by
    simpa [c] using isIntegral_of_mem_homogeneousIntegralClosure (b j * f ^ (m * (k - j) - n j)).2
  have hyH : y ∈ integralHomogeneousComponent (univariateGrading R K) S (m • d) := by
    refine ⟨?_, isIntegral_of_equation_of_isIntegral_coeff hc heq⟩
    have h0 : MvPolynomial.C z ∈ univariateGrading R K 0 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ _)
    simpa using SetLike.mul_mem_graded h0 (SetLike.pow_mem_graded m hF)
  let yT : homogeneousIntegralClosure (univariateGrading R K) S := ⟨y, integralHomogeneousComponent_le_homogeneousIntegralClosure _ _ _ hyH⟩
  refine ⟨Away.mk _ hf m yT hyH, ?_⟩
  have h1 := awayHomogeneousIntegralClosureToField_mk_mul_evalOne_pow hf hf0 m yT hyH
  have hφ : evalOne (f : MvPolynomial Unit K) ^ m ≠ 0 := pow_ne_zero _ hf0
  have h2 : evalOne (yT : MvPolynomial Unit K) = z * evalOne (f : MvPolynomial Unit K) ^ m := by simp [yT, y]
  exact mul_right_cancel₀ hφ (h1.trans h2)

include hf hf0 in
theorem isIntegrallyClosed_away : IsIntegrallyClosed (Away (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) := by
  let _ : Algebra (Away (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) K := (awayHomogeneousIntegralClosureToField hf0).toAlgebra
  have hinj := awayHomogeneousIntegralClosureToField_injective hf hf0
  have : FaithfulSMul (Away (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsIntegrallyClosedIn (Away (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) K := by
    rw [isIntegrallyClosedIn_iff]
    exact ⟨hinj, fun {z} hz => exists_awayHomogeneousIntegralClosureToField_eq hf hf0 z hz⟩
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn _ K

include hf hf0 in
theorem isDomain_away : IsDomain (Away (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) :=
  (awayHomogeneousIntegralClosureToField_injective hf hf0).isDomain _

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
