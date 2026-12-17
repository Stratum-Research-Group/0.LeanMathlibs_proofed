import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IntegralDependenceOverIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.BaseChange
universe u

section

open AddMonoidAlgebra Polynomial TensorProduct
open scoped nonZeroDivisors

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegral_of_monic_equation {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {x : S} {n : ℕ} (c : ℕ → R)
    (h : x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap R S (c (i + 1)) * x ^ (n - i) = 0) :
    IsIntegral R x := by
  refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (c (i + 1)) * X ^ (n - i), ?_, ?_⟩
  · apply monic_X_pow_add
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast (show n - i < n + 1 by omega)
  · simpa [eval₂_finsetSum] using h

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.scaled_equation_eq {K : Type*} [CommRing K] (d x : K) (n : ℕ) (c : ℕ → K) :
    (d * x) ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), d ^ (i + 1) * c (i + 1) * (d * x) ^ (n - i) =
      d ^ (n + 1) * (x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), c (i + 1) * x ^ (n - i)) := by
  rw [mul_add, Finset.mul_sum, mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_pow, show n + 1 = (i + 1) + (n - i) by omega, pow_add]
  ring

end

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_self_iff {R : Type u} [CommRing R] (I : Ideal R) (r : R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (K := R) I r ↔ r ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure I := by
  constructor
  · rintro ⟨n, a, ha, h⟩
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    have hc : ∀ i, (monomial i (a i) : R[X]) ∈ reesAlgebra I := fun i =>
      (mem_reesAlgebra_iff I _).2 fun j => by
        rw [Polynomial.coeff_monomial_apply]
        split_ifs with hij
        · subst hij; exact ha _
        · exact zero_mem _
    let c : ℕ → reesAlgebra I := fun i => ⟨monomial i (a i), hc i⟩
    have hcv : ∀ i, algebraMap (reesAlgebra I) R[X] (c i) = monomial i (a i) := fun i => rfl
    show IsIntegral (reesAlgebra I) (monomial 1 r : R[X])
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegral_of_monic_equation c (n := n) ?_
    have h2 : ∀ i ∈ Finset.range (n + 1),
        algebraMap (reesAlgebra I) R[X] (c (i + 1)) * (monomial 1 r) ^ (n - i) =
          monomial (n + 1) (a (i + 1) * r ^ (n - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hcv, monomial_pow, one_mul, monomial_mul_monomial, show i + 1 + (n - i) = n + 1 by omega]
    rw [Finset.sum_congr rfl h2, monomial_pow, one_mul, ← map_sum, ← map_add, h, map_zero]
  · rintro ⟨p, hp, hpe⟩
    set N := p.natDegree with hN
    have hco := congrArg (fun f : R[X] => f.coeff N) hpe
    simp only [eval₂_eq_sum_range, finsetSum_coeff, Polynomial.coeff_zero] at hco
    have hterm : ∀ i ∈ Finset.range (N + 1),
        (algebraMap (reesAlgebra I) R[X] (p.coeff i) * (monomial 1 r) ^ i).coeff N =
          ((p.coeff i : reesAlgebra I) : R[X]).coeff (N - i) * r ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [monomial_pow, one_mul]
      conv_lhs => rw [show N = N - i + i by omega]
      rw [coeff_mul_monomial]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, show N - N = 0 by omega] at hco
    have hlead : ((p.coeff N : reesAlgebra I) : R[X]) = 1 := by
      rw [hN, coeff_natDegree, hp.leadingCoeff]; rfl
    rw [hlead, Polynomial.coeff_one_zero, one_mul] at hco
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, Finset.sum_range_zero, zero_add, pow_zero] at hco
      have := subsingleton_of_zero_eq_one hco.symm
      exact ⟨0, fun _ => 0, fun _ => zero_mem _, Subsingleton.elim _ _⟩
    · obtain ⟨m, hm⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      refine ⟨m, fun i => ((p.coeff (N - i) : reesAlgebra I) : R[X]).coeff i,
        fun i => (mem_reesAlgebra_iff I _).1 (p.coeff (N - i)).2 i, ?_⟩
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [hm] at hco
      rw [← hco, add_comm (r ^ (m + 1))]
      congr 1
      rw [← Finset.sum_range_reflect (fun j => ((p.coeff j : reesAlgebra I) : R[X]).coeff (m + 1 - j) * r ^ j) (m + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [hm, show m + 1 - 1 - i = m - i by omega, show m + 1 - (i + 1) = m - i by omega,
        show m + 1 - (m - i) = i + 1 by omega]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_mul_of_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K)) {I : Ideal A} {x : K} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra I x) {δ e : A}
    (he : algebraMap A K δ * x = algebraMap A K e) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (K := A) (Ideal.span {δ} * I) e := by
  obtain ⟨n, a, ha, h⟩ := hx
  refine ⟨n, fun i => δ ^ i * a i, fun i => ?_, ?_⟩
  · rw [mul_pow, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (ha i)
  · apply hinj
    simp only [Algebra.algebraMap_self, RingHom.id_apply, map_add, map_sum, map_mul, map_pow, map_zero, ← he]
    have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.scaled_equation_eq (algebraMap A K δ) x n (fun i => algebraMap A K (a i))
    rw [hs, h, mul_zero]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_of_mul_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {I : Ideal A} {δ e : A}
    (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (K := A) (Ideal.span {δ} * I) e) (hδ : IsUnit (algebraMap A K δ)) {x : K}
    (hx : algebraMap A K δ * x = algebraMap A K e) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra I x := by
  obtain ⟨n, a, ha, h⟩ := he
  have hb : ∀ i, ∃ b, b ∈ I ^ i ∧ δ ^ i * b = a i := fun i => by
    have := ha i
    rw [mul_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton_mul] at this
    exact this
  choose b hbI hba using hb
  refine ⟨n, b, hbI, ?_⟩
  have h2 := congrArg (algebraMap A K) h
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_add, map_sum, map_mul, map_pow, map_zero, ← hx,
    ← hba] at h2
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.scaled_equation_eq (algebraMap A K δ) x n (fun i => algebraMap A K (b i))
  rw [hs] at h2
  exact (hδ.pow _).mul_right_eq_zero.1 h2

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_map {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
    [Algebra B KB] [Algebra A B] (φK : K →+* KB)
    (hφ : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) {I : Ideal A} {x : K}
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra I x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (I.map (algebraMap A B)) (φK x) := by
  obtain ⟨n, a, ha, h⟩ := hx
  refine ⟨n, fun i => algebraMap A B (a i), fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ (ha i)
  · have := congrArg φK h
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← RingHom.comp_apply (algebraMap B KB), ← hφ, RingHom.comp_apply]

end

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.tensor_localization_exists_clear_denominator {A B L : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing L] [Algebra A L]
    [IsLocalization (nonZeroDivisors A) L] (t : B ⊗[A] L) :
    ∃ s ∈ nonZeroDivisors A, ∃ b : B, ((1 : B) ⊗ₜ[A] algebraMap A L s) * t = b ⊗ₜ[A] (1 : L) := by
  have key : ∀ (s : A) (b : B), ((1 : B) ⊗ₜ[A] algebraMap A L s) * (b ⊗ₜ[A] (1 : L)) = (s • b) ⊗ₜ[A] (1 : L) := by
    intro s b
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_eq_smul_one, ← smul_tmul]
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, one_mem _, 0, by simp⟩
  | tmul b l =>
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) l
    refine ⟨s, s.2, a • b, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, IsLocalization.mk'_spec', Algebra.algebraMap_eq_smul_one,
      ← smul_tmul]
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨s₁, hs₁, b₁, e₁⟩ := h₁
    obtain ⟨s₂, hs₂, b₂, e₂⟩ := h₂
    refine ⟨s₁ * s₂, mul_mem hs₁ hs₂, s₂ • b₁ + s₁ • b₂, ?_⟩
    have hm : ((1 : B) ⊗ₜ[A] algebraMap A L (s₁ * s₂)) =
        ((1 : B) ⊗ₜ[A] algebraMap A L s₂) * ((1 : B) ⊗ₜ[A] algebraMap A L s₁) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul, mul_comm (algebraMap A L s₁)]
    have hm' : ((1 : B) ⊗ₜ[A] algebraMap A L (s₁ * s₂)) =
        ((1 : B) ⊗ₜ[A] algebraMap A L s₁) * ((1 : B) ⊗ₜ[A] algebraMap A L s₂) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
    rw [mul_add, add_tmul]
    congr 1
    · rw [hm, mul_assoc, e₁, key]
    · rw [hm', mul_assoc, e₂, key]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.tensor_localization_injective {A B L KB : Type u} [CommRing A] [CommRing B] [Algebra A B] [CommRing L]
    [Algebra A L] [IsLocalization (nonZeroDivisors A) L] [CommRing KB] [Algebra B KB]
    (hB : Function.Injective (algebraMap B KB)) (ψ : B ⊗[A] L →ₐ[B] KB) : Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨s, hs, b, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.tensor_localization_exists_clear_denominator (B := B) t
  have hb1 : (b ⊗ₜ[A] (1 : L)) = algebraMap B (B ⊗[A] L) b := by
    rw [Algebra.TensorProduct.algebraMap_apply]; rfl
  have hb : b = 0 := by
    apply hB
    have := congrArg ψ e
    rw [map_mul, ht, mul_zero, hb1, ψ.commutes] at this
    rw [← this, map_zero]
  rw [hb, zero_tmul] at e
  have hu : IsUnit ((1 : B) ⊗ₜ[A] algebraMap A L s) :=
    (IsLocalization.map_units L ⟨s, hs⟩).map (Algebra.TensorProduct.includeRight (R := A) (A := B))
  exact hu.mul_right_eq_zero.1 e

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isUnit_of_mem_nonZeroDivisors_of_isLocalization {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    [IsLocalization (nonZeroDivisors B) KB] {x : KB} (hx : x ∈ nonZeroDivisors KB) : IsUnit x := by
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors B) x
  have hb : b ∈ nonZeroDivisors B := by
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    apply IsLocalization.injective KB (le_refl (nonZeroDivisors B))
    rw [map_zero]
    apply (mul_right_mem_nonZeroDivisors_eq_zero_iff hx).1
    rw [IsLocalization.mk'_eq_mul_mk'_one, ← mul_assoc, ← map_mul, hz, map_zero, zero_mul]
  apply isUnit_of_mul_isUnit_left (y := algebraMap B KB s)
  rw [IsLocalization.mk'_spec]
  exact IsLocalization.map_units KB ⟨b, hb⟩

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B] [IsLocalization (nonZeroDivisors A) K] [IsLocalization (nonZeroDivisors B) KB]
  [Module.Flat A B] [Algebra A KB] [IsScalarTower A B KB]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.algebraMap_fractionRing_injective : Function.Injective (algebraMap B KB) :=
  IsLocalization.injective KB (le_refl (nonZeroDivisors B))

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.exists_nonZeroDivisor_mul_eq_of_isIntegral [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B]
    (hNorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.IntegralClosureSmoothTensorIsIntegrallyClosed.{u}) (φ : K →ₐ[A] KB) {y : KB} (hy : IsIntegral B y) :
    ∃ δ ∈ nonZeroDivisors A, ∃ e : B, algebraMap B KB (algebraMap A B δ) * y = algebraMap B KB e := by
  classical
  have hC : IsIntegrallyClosed (B ⊗[A] integralClosure A (FractionRing A)) := hNorm A B
  let φF : FractionRing A →ₐ[A] KB :=
    φ.comp (IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) K).toAlgHom
  let ψF : B ⊗[A] FractionRing A →ₐ[B] KB :=
    Algebra.TensorProduct.lift (Algebra.ofId B KB) φF (fun _ _ => Commute.all _ _)
  have hB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.algebraMap_fractionRing_injective (B := B) (KB := KB)
  have hψF : Function.Injective ψF := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.tensor_localization_injective hB ψF
  let ι : B ⊗[A] integralClosure A (FractionRing A) →ₐ[B] B ⊗[A] FractionRing A :=
    Algebra.TensorProduct.map (AlgHom.id B B) (integralClosure A (FractionRing A)).val
  have hι : Function.Injective ι := by
    have hfl := Module.Flat.lTensor_preserves_injective_linearMap (M := B)
      ((integralClosure A (FractionRing A)).val.toLinearMap) Subtype.val_injective
    have key : ∀ t, ι t = LinearMap.lTensor B ((integralClosure A (FractionRing A)).val.toLinearMap) t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b a => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro s t hst
    apply hfl
    rw [← key, ← key, hst]
  let C := B ⊗[A] integralClosure A (FractionRing A)
  let ψC : C →ₐ[B] KB := ψF.comp ι
  have hψC : Function.Injective ψC := hψF.comp hι
  have hψCB : ∀ b : B, ψC (algebraMap B C b) = algebraMap B KB b := fun b => ψC.commutes b
  have hU : ∀ c : nonZeroDivisors C, IsUnit (ψC c) := by
    intro c
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isUnit_of_mem_nonZeroDivisors_of_isLocalization (B := B)
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    obtain ⟨e, t, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors B) z
    have h1 : ψC (algebraMap B C e * c) = 0 := by
      rw [map_mul, hψCB, ← IsLocalization.mk'_spec (S := KB) e t, mul_assoc, mul_comm _ (ψC c), ← mul_assoc, hz,
        zero_mul]
    have h2 : algebraMap B C e = 0 := by
      have h3 : algebraMap B C e * c = 0 := hψC (by rw [h1, map_zero])
      exact (mul_right_mem_nonZeroDivisors_eq_zero_iff c.2).1 h3
    have h4 : algebraMap B KB e = 0 := by rw [← hψCB, h2, map_zero]
    rw [IsLocalization.mk'_eq_mul_mk'_one, h4, zero_mul]
  let θ : FractionRing C →+* KB := IsLocalization.lift (M := nonZeroDivisors C) hU
  have hθ : Function.Injective θ := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    constructor
    · intro h; rw [IsLocalization.injective (FractionRing C) (le_refl _) h]
    · intro h; rw [hψC h]
  have hθC : ∀ c : C, θ (algebraMap C (FractionRing C) c) = ψC c := fun c => IsLocalization.lift_eq hU c
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors B) y
  have hs : algebraMap B C s ∈ nonZeroDivisors C := by
    rw [mem_nonZeroDivisors_iff_right]
    intro c hc
    apply hψC
    have := congrArg ψC hc
    rw [map_mul, hψCB, map_zero] at this
    rw [map_zero]
    exact ((IsLocalization.map_units KB s).mul_left_eq_zero).1 this
  let w : FractionRing C := IsLocalization.mk' (FractionRing C) (algebraMap B C b) ⟨algebraMap B C s, hs⟩
  have hθw : θ w = IsLocalization.mk' KB b s := by
    rw [IsLocalization.lift_mk'_spec]
    show ψC (algebraMap B C b) = ψC (algebraMap B C s) * _
    rw [hψCB, hψCB, IsLocalization.mk'_spec']
  obtain ⟨p, hpm, hpe⟩ := hy
  have hwi : IsIntegral C w := by
    refine ⟨p.map (algebraMap B C), hpm.map _, hθ ?_⟩
    rw [map_zero, hom_eval₂, eval₂_map, hθw, ← hpe]
    congr 1
    ext x
    simp [hθC, hψCB]
  obtain ⟨c, hc⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := C) (A := FractionRing C)).1 hwi
  have hy : ψC c = IsLocalization.mk' KB b s := by rw [← hθC, hc, hθw]
  obtain ⟨d, hd, e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.tensor_localization_exists_clear_denominator (B := B) (ι c)
  refine ⟨d, hd, e, ?_⟩
  have := congrArg ψF he
  rw [map_mul] at this
  have h1 : ψF ((1 : B) ⊗ₜ[A] algebraMap A (FractionRing A) d) = algebraMap B KB (algebraMap A B d) := by
    rw [Algebra.TensorProduct.lift_tmul]
    simp [φF, ← IsScalarTower.algebraMap_apply]
  have h2 : ψF (e ⊗ₜ[A] (1 : FractionRing A)) = algebraMap B KB e := by
    rw [Algebra.TensorProduct.lift_tmul]; simp
  rw [h1, h2] at this
  rw [← hy, ← this]
  rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.BaseChange
