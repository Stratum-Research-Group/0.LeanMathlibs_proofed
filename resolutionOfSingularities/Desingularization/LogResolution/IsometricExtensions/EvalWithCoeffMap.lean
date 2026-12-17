import Desingularization.LogResolution.IsometricExtensions.BoxVanishingIdeal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {p : ℕ} [Fact p.Prime] {j : ℕ} {O : Type*} [CommRing O] {R : Type*} [CommRing R] [CharP R p]

def IsEvalWithPowCoeffs (p : ℕ) (x : Fin j → O) (N : ℕ) (f : O) (F : MvPolynomial (Fin j) O) : Prop :=
  (∀ K, ∃ b : O, F.coeff K = b ^ p ^ N) ∧ MvPolynomial.aeval x F = f

noncomputable def evalWithCoeffMap (ψ : O →+* R) (y : Fin j → MvPowerSeries (Fin j) R)
    (F : MvPolynomial (Fin j) O) : MvPowerSeries (Fin j) R :=
  MvPolynomial.eval₂ ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) y F

omit [Fact p.Prime] [CharP R p] in
lemma evalWithCoeffMap_eq_eval₂ (ψ : O →+* R) (y : Fin j → MvPowerSeries (Fin j) R) (F : MvPolynomial (Fin j) O) :
    evalWithCoeffMap ψ y F = MvPolynomial.eval₂ ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) y F := rfl

lemma sub_evalWithCoeffMap_mem_boxVanishingIdeal (x : Fin j → O) (Φ : O →+* MvPowerSeries (Fin j) R) (ψ : O →+* R)
    (hψ : ∀ f, constantCoeff (Φ f) = ψ f) {N : ℕ} {f : O} {F : MvPolynomial (Fin j) O}
    (hF : IsEvalWithPowCoeffs p x N f F) : Φ f - evalWithCoeffMap ψ (fun i => Φ (x i)) F ∈ boxVanishingIdeal (Fin j) R (p ^ N) := by
  classical
  rw [← hF.2, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, evalWithCoeffMap, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun K _ => ?_
  obtain ⟨b, hb⟩ := hF.1 K
  have h := Ideal.mul_mem_right (∏ i, Φ (x i) ^ K i) _ (pow_char_pow_sub_C_mem_boxVanishingIdeal (σ := Fin j) N (Φ b))
  convert h using 1
  simp only [RingHom.comp_apply, hb, map_pow, Algebra.algebraMap_self, RingHom.id_apply, ← hψ,
    Function.comp_apply]
  ring

omit [Fact p.Prime] [CharP R p] in
lemma le_sup_pow_of_le_sup_sq {A : Type*} [CommRing A] (L I : Ideal A) (h : I ≤ L ⊔ I ^ 2) (n : ℕ) :
    I ≤ L ⊔ I ^ (n + 2) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hA : I * L ≤ L ⊔ I ^ (n + 1 + 2) := le_trans Ideal.mul_le_right le_sup_left
    have hB : I * I ^ (n + 2) ≤ L ⊔ I ^ (n + 1 + 2) := by
      rw [← pow_succ', show n + 2 + 1 = n + 1 + 2 by omega]; exact le_sup_right
    have hC : I * I ≤ L ⊔ I ^ (n + 1 + 2) :=
      le_trans (Ideal.mul_mono_right ih) (by rw [Ideal.mul_sup]; exact sup_le hA hB)
    refine le_trans h (sup_le le_sup_left ?_)
    rw [pow_two]; exact hC

omit [Fact p.Prime] [CharP R p] in
lemma mem_sup_vanishingBelowDegreeIdeal_of_isUnit_det (L : Ideal (MvPowerSeries (Fin j) R)) (d : Fin j → MvPowerSeries (Fin j) R)
    (M : Matrix (Fin j) (Fin j) (MvPowerSeries (Fin j) R)) (hdet : IsUnit M.det)
    (hrow : ∀ m, ∑ i, M m i * d i ∈ L ⊔ Ideal.span (Set.range d) ^ 2)
    (hd0 : ∀ i, constantCoeff (d i) = 0) (i : Fin j) (n : ℕ) :
    d i ∈ L ⊔ vanishingBelowDegreeIdeal (Fin j) R n := by
  classical
  have hsub : Ideal.span (Set.range d) ≤ L ⊔ Ideal.span (Set.range d) ^ 2 := by
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : M.det * d k ∈ L ⊔ Ideal.span (Set.range d) ^ 2 := by
      have e : M.adjugate.mulVec (M.mulVec d) = M.det • d := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have := congrFun e k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (hrow m)
    obtain ⟨u, hu'⟩ := hdet
    have : d k = ↑u⁻¹ * (M.det * d k) := by rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact Ideal.mul_mem_left _ _ hk
  have hpow := le_sup_pow_of_le_sup_sq L _ hsub
  have hd1 : Ideal.span (Set.range d) ≤ vanishingBelowDegreeIdeal (Fin j) R 1 := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩ K hK
    have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
    subst this
    rw [coeff_zero_eq_constantCoeff_apply]; exact hd0 i
  have hpw : ∀ n : ℕ, Ideal.span (Set.range d) ^ n ≤ vanishingBelowDegreeIdeal (Fin j) R 1 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hd1
  have h1 := hpow n (Ideal.subset_span ⟨i, rfl⟩)
  refine (sup_le_sup_left (le_trans (hpw (n + 2)) (le_trans (vanishingBelowDegreeIdeal_one_pow_le (n + 2)) ?_)) L) h1
  intro a ha K hK; exact ha K (by omega)

theorem ringHom_ext_of_isUnit_det_of_map_eq (x β : Fin j → O) (D : Matrix (Fin j) (Fin j) O)
    (hdec : ∀ N (f : O), ∃ F, IsEvalWithPowCoeffs p x N f F)
    (hder : ∀ N m, ∃ F, IsEvalWithPowCoeffs p x (N + 1) (β m) F ∧
      ∀ i, D m i = MvPolynomial.aeval x (MvPolynomial.pderiv i F))
    (Φ₁ Φ₂ : O →+* MvPowerSeries (Fin j) R)
    (hc : ∀ f, constantCoeff (Φ₁ f) = constantCoeff (Φ₂ f))
    (hβ : ∀ m, Φ₁ (β m) = Φ₂ (β m))
    (hu : IsUnit (constantCoeff (Φ₁ D.det))) : Φ₁ = Φ₂ := by
  classical
  obtain ⟨ψ, hψ₁⟩ : ∃ ψ : O →+* R, ∀ f, constantCoeff (Φ₁ f) = ψ f :=
    ⟨(constantCoeff : MvPowerSeries (Fin j) R →+* R).comp Φ₁, fun _ => rfl⟩
  have hψ₂ : ∀ f, constantCoeff (Φ₂ f) = ψ f := fun f => (hc f).symm ▸ hψ₁ f
  obtain ⟨y₁, hy₁⟩ : ∃ y : Fin j → MvPowerSeries (Fin j) R, y = fun i => Φ₁ (x i) := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y : Fin j → MvPowerSeries (Fin j) R, y = fun i => Φ₂ (x i) := ⟨_, rfl⟩
  have hy : y₂ + (y₁ - y₂) = y₁ := by abel
  have hd0 : ∀ i, constantCoeff ((y₁ - y₂) i) = 0 := fun i => by
    simp [hy₁, hy₂, hc]
  have key : ∀ N i, (y₁ - y₂) i ∈ boxVanishingIdeal (Fin j) R (p ^ (N + 1)) := by
    intro N
    choose F hF hD using hder N
    have hrow : ∀ m, ∑ i, (Matrix.of fun m i => evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) m i *
        (y₁ - y₂) i ∈ boxVanishingIdeal (Fin j) R (p ^ (N + 1)) ⊔ Ideal.span (Set.range (y₁ - y₂)) ^ 2 := by
      intro m
      have e1 := sub_evalWithCoeffMap_mem_boxVanishingIdeal x Φ₁ ψ hψ₁ (hF m)
      have e2 := sub_evalWithCoeffMap_mem_boxVanishingIdeal x Φ₂ ψ hψ₂ (hF m)
      rw [← hy₁] at e1; rw [← hy₂] at e2
      have t := (eval₂_add_sub_eval₂_mem_span_and_taylor_sq ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) (F m) y₂ (y₁ - y₂)).2
      rw [hy] at t
      have h3 : evalWithCoeffMap ψ y₁ (F m) - evalWithCoeffMap ψ y₂ (F m) ∈ boxVanishingIdeal (Fin j) R (p ^ (N + 1)) := by
        have := Ideal.sub_mem _ e2 e1
        convert this using 1; rw [hβ m]; ring
      have e : ∑ i, (Matrix.of fun m i => evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) m i *
          (y₁ - y₂) i = (evalWithCoeffMap ψ y₁ (F m) - evalWithCoeffMap ψ y₂ (F m)) -
          (evalWithCoeffMap ψ y₁ (F m) - evalWithCoeffMap ψ y₂ (F m) -
            ∑ i, (y₁ - y₂) i * evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) := by
        rw [sub_sub_cancel]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left h3) (Ideal.mem_sup_right t)
    have hM0 : ∀ m i, constantCoeff (evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) = ψ (D m i) := by
      intro m i
      rw [hD m i, evalWithCoeffMap, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
      have h1 : (constantCoeff : MvPowerSeries (Fin j) R →+* R).comp
          ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) = ψ.comp (algebraMap O O) := by
        ext a; simp
      have h2 : (fun i => (constantCoeff : MvPowerSeries (Fin j) R →+* R) (y₂ i)) =
          fun i => ψ (x i) := by
        funext i; simp [hy₂, hψ₂]
      rw [h1, h2]
    have hdet : IsUnit (Matrix.of fun m i => evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))).det := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
      have : (constantCoeff : MvPowerSeries (Fin j) R →+* R).mapMatrix
          (Matrix.of fun m i => evalWithCoeffMap ψ y₂ (MvPolynomial.pderiv i (F m))) = ψ.mapMatrix D := by
        ext m i; simp [hM0]
      rw [this, ← RingHom.map_det, ← hψ₁]; exact hu
    intro i
    rw [mem_boxVanishingIdeal]
    intro K hK
    have h := mem_sup_vanishingBelowDegreeIdeal_of_isUnit_det _ _ _ hdet hrow hd0 i (K.degree + 1)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
    rw [← hab, map_add, ha K hK, hb K (by omega), add_zero]
  refine RingHom.ext fun f => MvPowerSeries.ext fun K => ?_
  have hN : ∀ i, K i < p ^ (∑ i, K i + 1) := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (K i)) (Finset.mem_univ i))
      (lt_of_lt_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ _)))
  obtain ⟨F, hF⟩ := hdec (∑ i, K i + 1) f
  have e1 := sub_evalWithCoeffMap_mem_boxVanishingIdeal x Φ₁ ψ hψ₁ hF
  have e2 := sub_evalWithCoeffMap_mem_boxVanishingIdeal x Φ₂ ψ hψ₂ hF
  rw [← hy₁] at e1; rw [← hy₂] at e2
  have t := (eval₂_add_sub_eval₂_mem_span_and_taylor_sq ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) F y₂ (y₁ - y₂)).1
  rw [hy] at t
  have hspan : Ideal.span (Set.range (y₁ - y₂)) ≤ boxVanishingIdeal (Fin j) R (p ^ (∑ i, K i + 1)) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact key _ i
  have h := Ideal.add_mem _ (Ideal.sub_mem _ e1 e2) (hspan t)
  have e : Φ₁ f - evalWithCoeffMap ψ y₁ F - (Φ₂ f - evalWithCoeffMap ψ y₂ F) +
      (MvPolynomial.eval₂ ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) y₁ F -
        MvPolynomial.eval₂ ((C : R →+* MvPowerSeries (Fin j) R).comp ψ) y₂ F) =
      Φ₁ f - Φ₂ f := by rw [← evalWithCoeffMap_eq_eval₂, ← evalWithCoeffMap_eq_eval₂]; ring
  rw [e] at h
  have := h K hN
  rwa [map_sub, sub_eq_zero] at this

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition
