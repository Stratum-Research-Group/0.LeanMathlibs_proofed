import Desingularization.SemistableReduction.LevelSubgroups.PBasisSeparableClosure
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization
open Polynomial

lemma nonempty_adjoin_algHom_of_eval_eq_zero {κ E : Type u} [Field κ] [CommRing E] [Algebra κ E] (s : Finset E) (c : s → κ)
    (h : ∀ P : MvPolynomial s κ, MvPolynomial.aeval (fun i : s => (i : E)) P = 0 →
      MvPolynomial.eval c P = 0) :
    Nonempty (Algebra.adjoin κ (s : Set E) →ₐ[κ] κ) := by
  classical
  let A := Algebra.adjoin κ (s : Set E)
  let f : MvPolynomial s κ →ₐ[κ] A :=
    MvPolynomial.aeval fun i : s => (⟨i, Algebra.subset_adjoin i.2⟩ : A)
  have hval : ∀ P, ((f P : A) : E) = MvPolynomial.aeval (fun i : s => (i : E)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [f]
    | add P Q hP hQ => simp only [map_add, Subalgebra.coe_add, hP, hQ]
    | mul_X P i hP => simp only [map_mul, Subalgebra.coe_mul, hP, f, MvPolynomial.aeval_X]
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Algebra.adjoin κ (Set.range fun i : s => (i : E)) := by
      rwa [show (Set.range fun i : s => (i : E)) = (s : Set E) from by ext; simp]
    rw [Algebra.adjoin_range_eq_range_aeval] at hy'
    obtain ⟨P, hP⟩ := hy'
    exact ⟨P, Subtype.ext (by rw [hval]; exact hP)⟩
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let l : (MvPolynomial s κ ⧸ RingHom.ker f) →ₐ[κ] κ :=
    Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval c) (fun P hP => by
      show MvPolynomial.aeval c P = 0
      rw [MvPolynomial.aeval_eq_eval]
      apply h
      rw [← hval]
      have : f P = 0 := hP
      rw [this]; rfl)
  exact ⟨l.comp e.symm.toAlgHom⟩

lemma exists_eq_prod_pow_totalDegree_mul_aeval_div {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R] {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ κ) (Q d : σ → R) :
    ∃ H : R, ∀ (L : Type u) [Field L] [Algebra κ L] (γ : R →+* L),
      (∀ k, γ (algebraMap κ R k) = algebraMap κ L k) → (∀ i, γ (d i) ≠ 0) →
      γ H = (∏ i, γ (d i) ^ P.totalDegree) *
        MvPolynomial.aeval (fun i => γ (Q i) / γ (d i)) P := by
  classical
  refine ⟨∑ α ∈ P.support, algebraMap κ R (P.coeff α) *
    ∏ i, (Q i ^ α i * d i ^ (P.totalDegree - α i)), ?_⟩
  intro L _ _ γ hγ hd
  have hle : ∀ α ∈ P.support, ∀ i, α i ≤ P.totalDegree := by
    intro α hα i
    refine le_trans ?_ (MvPolynomial.le_totalDegree hα)
    by_cases hi : i ∈ α.support
    · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.1 hi]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [map_mul, hγ, map_prod]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hαi := hle α hα i
  rw [map_mul, map_pow, map_pow, div_pow]
  have hdi : γ (d i) ^ α i ≠ 0 := pow_ne_zero _ (hd i)
  rw [show P.totalDegree = (P.totalDegree - α i) + α i by omega, pow_add]
  field_simp
  rw [Nat.add_sub_cancel]

lemma exists_mul_add_mul_derivative_eq_C_of_separable {C K : Type*} [CommRing C] [IsDomain C] [Field K] [Algebra C K]
    [IsFractionRing C K] (G : C[X]) (hsep : (G.map (algebraMap C K)).Separable) :
    ∃ (U V : C[X]) (D : C), D ≠ 0 ∧ U * G + V * derivative G = Polynomial.C D := by
  classical
  obtain ⟨u, w, huw⟩ := hsep
  obtain ⟨bu, hbu, hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors C) u
  obtain ⟨bw, hbw, hw⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors C) w
  refine ⟨Polynomial.C bw * IsLocalization.integerNormalization (nonZeroDivisors C) u,
    Polynomial.C bu * IsLocalization.integerNormalization (nonZeroDivisors C) w, bu * bw,
    mul_ne_zero (nonZeroDivisors.ne_zero hbu) (nonZeroDivisors.ne_zero hbw), ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective C K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, hw,
    ← Polynomial.derivative_map]
  rw [← IsScalarTower.algebraMap_smul K bu u, ← IsScalarTower.algebraMap_smul K bw w,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  calc Polynomial.C (algebraMap C K bw) * (Polynomial.C (algebraMap C K bu) * u) *
        G.map (algebraMap C K) + Polynomial.C (algebraMap C K bu) *
        (Polynomial.C (algebraMap C K bw) * w) * derivative (G.map (algebraMap C K))
      = Polynomial.C (algebraMap C K bu) * Polynomial.C (algebraMap C K bw) *
        (u * G.map (algebraMap C K) + w * derivative (G.map (algebraMap C K))) := by ring
    _ = _ := by rw [huw, mul_one, map_mul, Polynomial.C_mul]

lemma infinite_of_isSepClosed (κ : Type*) [Field κ] [IsSepClosed κ] : Infinite κ := by
  classical
  by_contra hinf
  haveI : Finite κ := not_infinite_iff_finite.1 hinf
  haveI := Fintype.ofFinite κ
  set q := Fintype.card κ
  have hq : 1 < q := Fintype.one_lt_card
  set f : κ[X] := X ^ q - (X + 1)
  have hdeg : f.degree = q := by
    rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    calc (X + 1 : κ[X]).degree ≤ 1 := by
          rw [← C_1, degree_X_add_C]
      _ < q := by exact_mod_cast hq
  have hder : derivative f = -1 := by
    have hq0 : (q : κ) = 0 := FiniteField.cast_card_eq_zero κ
    simp [f, derivative_X_pow, hq0]
  have hsep : f.Separable := by
    rw [Polynomial.Separable, hder]; exact isCoprime_one_right.neg_right
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root f (by rw [hdeg]; exact_mod_cast (by omega : q ≠ 0)) hsep
  have : r ^ q - (r + 1) = 0 := by simpa [f] using hr
  rw [FiniteField.pow_card] at this
  simp at this

lemma exists_algHom_apply_ne_zero_of_ne_zero {κ C : Type*} [Field κ] [Infinite κ] [CommRing C] [Algebra κ C] {σ : Type*}
    (e : MvPolynomial σ κ ≃ₐ[κ] C) (x : C) (hx : x ≠ 0) : ∃ χ : C →ₐ[κ] κ, χ x ≠ 0 := by
  have h1 : e.symm x ≠ 0 := by simpa using hx
  by_contra hall
  push Not at hall
  apply h1
  apply MvPolynomial.funext
  intro a
  have := hall ((MvPolynomial.aeval a).comp e.symm.toAlgHom)
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

end Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization
