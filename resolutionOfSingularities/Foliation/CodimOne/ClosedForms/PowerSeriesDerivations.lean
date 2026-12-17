import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements

universe u v

open MvPowerSeries

namespace Foliation.CodimOne.ClosedForms

section Ord

variable {K : Type u} [Field K] {σ : Type v}

open Classical in

noncomputable def PowerSeriesDerivations.divXCofactor (f : MvPowerSeries σ K) (i : σ) : MvPowerSeries σ K :=
  fun m => haveI : Nonempty σ := ⟨i⟩
    if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
      coeff (m + Finsupp.single i 1) f else 0

open Classical in
lemma PowerSeriesDerivations.coeff_divXCofactor (f : MvPowerSeries σ K) (i : σ) (m : σ →₀ ℕ) :
    coeff m (PowerSeriesDerivations.divXCofactor f i) = haveI : Nonempty σ := ⟨i⟩
      if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
        coeff (m + Finsupp.single i 1) f else 0 := rfl

lemma PowerSeriesDerivations.eq_sum_X_mul_divXCofactor [Fintype σ] (f : MvPowerSeries σ K) (hf : constantCoeff f = 0) :
    f = ∑ i, X i * PowerSeriesDerivations.divXCofactor f i := by
  classical
  ext n
  rw [map_sum]
  simp_rw [X, coeff_monomial_mul, _root_.one_mul, PowerSeriesDerivations.coeff_divXCofactor]
  by_cases hn : n = 0
  · subst hn
    have : ∀ i : σ, ¬ Finsupp.single i 1 ≤ (0 : σ →₀ ℕ) := fun i h => by
      have := h i; simp at this
    simp only [this, if_false, Finset.sum_const_zero]
    simpa using hf
  · obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ n.support := Finsupp.support_nonempty_iff.mpr hn
    haveI : Nonempty σ := ⟨i0⟩
    set e := Classical.epsilon (fun j => j ∈ n.support) with he
    have hem : e ∈ n.support := Classical.epsilon_spec ⟨i0, hi0⟩
    have key : ∀ i : σ, (if Finsupp.single i 1 ≤ n then
        (haveI : Nonempty σ := ⟨i⟩
          if Classical.epsilon (fun j => j ∈ (n - Finsupp.single i 1 + Finsupp.single i 1).support) = i then
            coeff (n - Finsupp.single i 1 + Finsupp.single i 1) f else 0) else 0) =
        if e = i then coeff n f else 0 := by
      intro i
      by_cases hle : Finsupp.single i 1 ≤ n
      · rw [if_pos hle, tsub_add_cancel_of_le hle]
      · rw [if_neg hle, if_neg]
        rintro rfl
        apply hle
        intro j
        by_cases hj : j = e
        · subst hj; simp only [Finsupp.single_eq_same]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hem)
        · simp [Finsupp.single_eq_of_ne hj]
    rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_ite_eq]
    simp

theorem PowerSeriesDerivations.mem_pow_span_X_of_coeff_eq_zero [Fintype σ] (N : ℕ) :
    ∀ f : MvPowerSeries σ K, (∀ n : σ →₀ ℕ, n.degree < N → coeff n f = 0) →
      f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) ^ N := by
  induction N with
  | zero => intro f _; simp
  | succ N ih =>
    intro f hf
    have h0 : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0 (by simp)
    rw [PowerSeriesDerivations.eq_sum_X_mul_divXCofactor f h0, pow_succ']
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih _ ?_)
    intro m hm
    rw [PowerSeriesDerivations.coeff_divXCofactor]
    split_ifs
    · apply hf
      rw [map_add, Finsupp.degree_single]; omega
    · rfl

theorem PowerSeriesDerivations.maximalIdeal_eq_span_X [Fintype σ] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ K) = Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) := by
  apply le_antisymm
  · intro f hf
    have h0 : constantCoeff f = 0 := by
      by_contra h
      exact (IsLocalRing.mem_maximalIdeal _).mp hf (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
    simpa using mem_pow_span_X_of_coeff_eq_zero 1 f (fun n hn => by
      have : n = 0 := (Finsupp.degree_eq_zero_iff n).mp (by omega)
      subst this; simpa using h0)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
    simp

theorem PowerSeriesDerivations.sub_truncTotal_mem_pow [Fintype σ] (N : ℕ) (f : MvPowerSeries σ K) :
    f - (truncTotal N f : MvPowerSeries σ K) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
  rw [maximalIdeal_eq_span_X]
  apply mem_pow_span_X_of_coeff_eq_zero
  intro n hn
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hn, sub_self]

end Ord

section Der

theorem PowerSeriesDerivations.derivation_apply_mem_pow_of_mem_pow_succ {k : Type*} [CommRing k] {O : Type*} [CommRing O] [Algebra k O] (D : Derivation k O O)
    (I : Ideal O) (n : ℕ) (f : O) (hf : f ∈ I ^ (n + 1)) : D f ∈ I ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      have h1 : a * D b ∈ I ^ (n + 1) := by rw [pow_succ']; exact Ideal.mul_mem_mul ha (ih b hb)
      exact add_mem h1 (Ideal.mul_mem_right _ _ hb)
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy

theorem PowerSeriesDerivations.derivation_mapsTo_pow {k : Type*} [CommRing k] {O : Type*} [CommRing O] [Algebra k O] (D : Derivation k O O)
    (I : Ideal O) (hD : ∀ f ∈ I, D f ∈ I) (n : ℕ) : ∀ f ∈ I ^ n, D f ∈ I ^ n := by
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, pow_succ']
      refine add_mem (Ideal.mul_mem_mul ha (ih b hb)) ?_
      have := Ideal.mul_mem_mul (hD a ha) hb
      rwa [mul_comm (D a) b] at this
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

theorem PowerSeriesDerivations.eq_zero_of_forall_mem_pow (f : MvPowerSeries σ K)
    (h : ∀ n : ℕ, f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) : f = 0 := by
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have h2 : f ∈ (⨅ i : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ i) := Ideal.mem_iInf.mpr h
  rw [this, Ideal.mem_bot] at h2
  exact h2

theorem PowerSeriesDerivations.derivation_eq_zero_of_apply_X (E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hE : ∀ i, E (X i) = 0) : E = 0 := by
  have hpoly : ∀ p : MvPolynomial σ K, E (p : MvPowerSeries σ K) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.coe_C]
      have hC : (C a : MvPowerSeries σ K) = algebraMap K (MvPowerSeries σ K) a := by
        rfl
      rw [hC, Derivation.map_algebraMap]
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, E.leibniz, hp, hE, smul_zero, smul_zero, add_zero]
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  apply eq_zero_of_forall_mem_pow
  intro N
  have h1 := derivation_apply_mem_pow_of_mem_pow_succ E _ N _ (sub_truncTotal_mem_pow (N + 1) f)
  rwa [map_sub, hpoly, sub_zero] at h1

theorem PowerSeriesDerivations.derivation_sum_apply {R A M ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid M] [Module A M] [Module R M] (s : Finset ι) (D : ι → Derivation R A M) (a : A) :
    (∑ j ∈ s, D j) a = ∑ j ∈ s, D j a := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl

theorem PowerSeriesDerivations.sum_smul_pderiv_apply_X [DecidableEq σ] (c : σ → MvPowerSeries σ K) (i : σ) :
    (∑ j, c j • MvPowerSeries.pderiv (R := K) j) (X i) = c i := by
  rw [derivation_sum_apply]
  simp [Derivation.smul_apply, pderiv_X, Pi.single_apply]

theorem PowerSeriesDerivations.derivation_eq_sum_smul_pderiv [DecidableEq σ] (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) :
    D = ∑ j, D (X j) • MvPowerSeries.pderiv (R := K) j := by
  have := derivation_eq_zero_of_apply_X (D - ∑ j, D (X j) • MvPowerSeries.pderiv (R := K) j)
    (fun i => by rw [Derivation.sub_apply, sum_smul_pderiv_apply_X, sub_self])
  exact sub_eq_zero.mp this

theorem PowerSeriesDerivations.finiteDimensional_quot_maximalIdeal_pow (k : ℕ) :
    FiniteDimensional K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k) := by
  classical
  set P := IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k
  set T : Set (σ →₀ ℕ) := {e | Finsupp.degree e ≤ k}
  have hT : T.Finite := Finsupp.finite_of_degree_le k
  set A : Set (MvPowerSeries σ K ⧸ P) :=
    (fun e => Submodule.Quotient.mk (p := P) (MvPowerSeries.monomial e (1 : K))) '' T
  have hA : A.Finite := hT.image _
  have hspan : Submodule.span K A = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    induction q using Submodule.Quotient.induction_on with
    | H f =>
    have h1 : (Submodule.Quotient.mk f : MvPowerSeries σ K ⧸ P) =
        Submodule.Quotient.mk (truncTotal k f : MvPowerSeries σ K) :=
      (Submodule.Quotient.eq P).mpr (sub_truncTotal_mem_pow k f)
    rw [h1, MvPolynomial.as_sum (truncTotal k f)]
    rw [show ((∑ v ∈ (truncTotal k f).support, MvPolynomial.monomial v
        (MvPolynomial.coeff v (truncTotal k f)) : MvPolynomial σ K) : MvPowerSeries σ K) =
        ∑ v ∈ (truncTotal k f).support, (MvPolynomial.coeff v (truncTotal k f)) •
          MvPowerSeries.monomial v (1 : K) by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial, smul_eq_C_mul,
        ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial, zero_add, _root_.mul_one]]
    have hms := map_sum P.mkQ (fun v => (MvPolynomial.coeff v (truncTotal k f)) •
          MvPowerSeries.monomial v (1 : K)) (truncTotal k f).support
    simp only [Submodule.mkQ_apply] at hms
    rw [hms]
    refine Submodule.sum_mem _ fun v hv => ?_
    rw [Submodule.Quotient.mk_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, ?_, rfl⟩)
    show Finsupp.degree v ≤ k
    by_contra hlt
    rw [MvPolynomial.mem_support_iff, coeff_truncTotal_eq_zero _ (by omega)] at hv
    exact hv rfl
  exact ⟨⟨hA.toFinset, by simpa using hspan⟩⟩

end Der

section Quot

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
  {M' : Type*} [AddCommGroup M'] [Module A M'] [Module K M'] [IsScalarTower K A M']

noncomputable def PowerSeriesDerivations.quotMapLinear (P : Submodule A M) (P' : Submodule A M') (T : M →ₗ[K] M')
    (hT : ∀ x ∈ P, T x ∈ P') : (M ⧸ P) →ₗ[K] (M' ⧸ P') :=
  ((Submodule.Quotient.restrictScalarsEquiv K P').toLinearMap ∘ₗ
    ((P.restrictScalars K).mapQ (P'.restrictScalars K) T hT)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K P).symm.toLinearMap

theorem PowerSeriesDerivations.quotMapLinear_mk (P : Submodule A M) (P' : Submodule A M') (T : M →ₗ[K] M')
    (hT : ∀ x ∈ P, T x ∈ P') (x : M) :
    quotMapLinear P P' T hT (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := by
  simp only [quotMapLinear, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.mapQ_apply]
  rfl

theorem PowerSeriesDerivations.quot_linearMap_ext {N : Type*} [AddCommGroup N] [Module K N] (P : Submodule A M) (f g : (M ⧸ P) →ₗ[K] N)
    (h : ∀ x : M, f (Submodule.Quotient.mk x) = g (Submodule.Quotient.mk x)) : f = g := by
  ext q
  induction q using Submodule.Quotient.induction_on with
  | H x => exact h x

noncomputable def PowerSeriesDerivations.restrictScalarsMkQ (P : Submodule A M) : M →ₗ[K] (M ⧸ P) := P.mkQ.restrictScalars K

@[simp] theorem PowerSeriesDerivations.restrictScalarsMkQ_apply (P : Submodule A M) (x : M) : restrictScalarsMkQ (K := K) P x = Submodule.Quotient.mk x := rfl

end Quot

end Foliation.CodimOne.ClosedForms
