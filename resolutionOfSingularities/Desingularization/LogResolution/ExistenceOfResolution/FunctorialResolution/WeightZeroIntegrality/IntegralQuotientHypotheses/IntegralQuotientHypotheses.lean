import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.Projections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IntegralQuotientHypotheses.IntegralQuotientHypotheses
universe u

section

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] (𝒜 : ℤ → AddSubgroup S) [GradedRing 𝒜]
  (ℬ : ℤ → AddSubgroup A) [GradedRing ℬ] (r : ℕ) (π : A →+* S) (wA : Aˣ) (I : Ideal A) (h : A) (d : ℤ)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IntegralQuotientHypotheses : Prop where
  exponent_ne_zero : r ≠ 0
  map_mem_grade : ∀ j, ∀ x ∈ ℬ j, π x ∈ 𝒜 j
  unit_mem_grade : (wA : A) ∈ ℬ (-(r : ℤ))
  ideal_le_span_homogeneous : I ≤ Ideal.span {g | g ∈ I ∧ ∃ l : ℤ, g ∈ ℬ l}
  generator_mem_grade : h ∈ ℬ d
  map_generator_mem_nonZeroDivisors : π h ∈ nonZeroDivisors S
  map_generator_dvd : ∀ g ∈ I, ∃ e, π h * e = π g
  map_degreeZero_isIntegral : ∀ a ∈ ℬ 0, IsIntegral R (π a)
  quotient_isIntegral : ∀ g ∈ I, ∀ dg : ℤ, g ∈ ℬ dg → ∀ e, π h * e = π g →
    IsIntegral R (e ^ r * ((Units.map π.toMonoidHom wA ^ (dg - d) : Sˣ) : S))

variable {𝒜 ℬ r π wA I h d}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_zero (hr : r ≠ 0) (Uu : Sˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu 0 := by
  intro m
  rw [map_zero]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_zero_pow_mul_unit hr m

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_sum (hr : r ≠ 0) (Uu : Sˣ) {ι : Type*} (s : Finset ι) (x : ι → S)
    (hx : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu (x i)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r Uu (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_zero hr Uu
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_add hr (hx j (Finset.mem_insert_self _ _)) (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_map (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IntegralQuotientHypotheses (R := R) 𝒜 ℬ r π wA I h d) (a : A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r (Units.map π.toMonoidHom wA) (π a) := by
  classical
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.sum_proj ℬ a, map_sum]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_sum H.exponent_ne_zero _ _ _ fun j _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_of_homogeneous H.exponent_ne_zero (H.map_mem_grade j _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem ℬ a j)) ?_
  have hmem : GradedRing.proj ℬ j a ^ r * ((wA ^ j : Aˣ) : A) ∈ ℬ 0 := by
    have h1 := SetLike.pow_mem_graded r (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mem ℬ a j)
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.zpow_mem_grade ℬ wA H.unit_mem_grade (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inv_mem_of_mem_of_mul_eq_one ℬ (DirectSum.Decomposition.isInternal ℬ)
      inferInstance H.unit_mem_grade (Units.mul_inv wA)) j
    have := SetLike.mul_mem_graded h1 h2
    convert this using 2
    rw [nsmul_eq_mul]; ring
  have e : π (GradedRing.proj ℬ j a) ^ r * ((Units.map π.toMonoidHom wA ^ j : Sˣ) : S) =
      π (GradedRing.proj ℬ j a ^ r * ((wA ^ j : Aˣ) : A)) := by
    rw [map_mul, map_pow, ← map_zpow, Units.coe_map]
    rfl
  rw [e]
  exact H.map_degreeZero_isIntegral _ hmem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.cancel_generator_pow (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IntegralQuotientHypotheses (R := R) 𝒜 ℬ r π wA I h d) (n : ℕ) {x y : S}
    (he : π h ^ n * x = π h ^ n * y) : x = y :=
  (mul_cancel_left_mem_nonZeroDivisors (pow_mem H.map_generator_mem_nonZeroDivisors n)).mp he

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_quotient_componentsIntegral (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IntegralQuotientHypotheses (R := R) 𝒜 ℬ r π wA I h d) : ∀ k ∈ I,
    (∃ e, π h * e = π k) ∧ ∀ e, π h * e = π k → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r (Units.map π.toMonoidHom wA) e := by
  have hIspan : I = Ideal.span {g | g ∈ I ∧ ∃ l : ℤ, g ∈ ℬ l} :=
    le_antisymm H.ideal_le_span_homogeneous (Ideal.span_le.mpr fun g hg => hg.1)
  have hu : ∀ {e e' : S}, π h * e = π h * e' → e = e' := fun he => by
    simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.cancel_generator_pow H 1 (by simpa using he)
  intro k hk
  rw [hIspan] at hk
  induction hk using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨hgI, dg, hgd⟩ := hg
    refine ⟨H.map_generator_dvd g hgI, fun e he => ?_⟩
    have hed : e ∈ 𝒜 (dg - d) := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_grade_of_mul_mem 𝒜 (H.map_mem_grade d h H.generator_mem_grade) H.map_generator_mem_nonZeroDivisors ?_
      rw [he, add_sub_cancel]
      exact H.map_mem_grade dg g hgd
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_of_homogeneous H.exponent_ne_zero hed (H.quotient_isIntegral g hgI dg hgd e he)
  | zero =>
    refine ⟨⟨0, by rw [mul_zero, map_zero]⟩, fun e he => ?_⟩
    rw [map_zero, ← mul_zero (π h)] at he
    rw [hu he]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_zero H.exponent_ne_zero _
  | add x y _ _ hx hy =>
    obtain ⟨⟨ex, hex⟩, hax⟩ := hx
    obtain ⟨⟨ey, hey⟩, hay⟩ := hy
    refine ⟨⟨ex + ey, by rw [mul_add, hex, hey, map_add]⟩, fun e he => ?_⟩
    rw [hu (he.trans (by rw [mul_add, hex, hey, map_add]) : π h * e = π h * (ex + ey))]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_add H.exponent_ne_zero (hax ex hex) (hay ey hey)
  | smul a x _ hx =>
    obtain ⟨⟨ex, hex⟩, hax⟩ := hx
    have e1 : π h * (π a * ex) = π (a • x) := by rw [mul_left_comm, hex, smul_eq_mul, map_mul]
    refine ⟨⟨π a * ex, e1⟩, fun e he => ?_⟩
    rw [hu (he.trans e1.symm)]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_mul H.exponent_ne_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_map H a) (hax ex hex)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_quotient_componentsIntegral_pow (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IntegralQuotientHypotheses (R := R) 𝒜 ℬ r π wA I h d) : ∀ n : ℕ, ∀ k ∈ I ^ n,
    (∃ x, π h ^ n * x = π k) ∧ ∀ x, π h ^ n * x = π k → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.ComponentsIntegral (R := R) 𝒜 r (Units.map π.toMonoidHom wA) x := by
  intro n
  induction n with
  | zero =>
    intro k _
    refine ⟨⟨π k, by rw [pow_zero, one_mul]⟩, fun x hx => ?_⟩
    rw [pow_zero, one_mul] at hx
    rw [hx]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_map H k
  | succ n ih =>
    intro k hk
    rw [pow_succ] at hk
    refine Submodule.mul_induction_on hk ?_ ?_
    · intro k1 hk1 k2 hk2
      obtain ⟨⟨x1, hx1⟩, ha1⟩ := ih k1 hk1
      obtain ⟨⟨e2, he2⟩, ha2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_quotient_componentsIntegral H k2 hk2
      have e1 : π h ^ (n + 1) * (x1 * e2) = π (k1 * k2) := by
        rw [map_mul, ← hx1, ← he2, pow_succ]; ring
      refine ⟨⟨x1 * e2, e1⟩, fun x hx => ?_⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.cancel_generator_pow H (n + 1) (hx.trans e1.symm)]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_mul H.exponent_ne_zero (ha1 x1 hx1) (ha2 e2 he2)
    · rintro a b ⟨⟨xa, hxa⟩, haa⟩ ⟨⟨xb, hxb⟩, hab⟩
      have e1 : π h ^ (n + 1) * (xa + xb) = π (a + b) := by rw [mul_add, hxa, hxb, map_add]
      refine ⟨⟨xa + xb, e1⟩, fun x hx => ?_⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.cancel_generator_pow H (n + 1) (hx.trans e1.symm)]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.componentsIntegral_add H.exponent_ne_zero (haa xa hxa) (hab xb hxb)

open Polynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_of_isIntegralElem (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IntegralQuotientHypotheses (R := R) 𝒜 ℬ r π wA I h d) {Cr : Type u} [CommRing Cr] (ψ : Cr →+* S)
    (hC : ∀ c, ∃ n : ℕ, ∃ k ∈ I ^ n, π h ^ n * ψ c = π k) {x : S} (hx : x ∈ 𝒜 0)
    (hint : ψ.IsIntegralElem x) : IsIntegral R x := by
  classical
  have hag : ∀ c, IsIntegral R (GradedRing.proj 𝒜 0 (ψ c)) := fun c => by
    obtain ⟨n, k, hk, he⟩ := hC c
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.isIntegral_proj_zero_of_componentsIntegral H.exponent_ne_zero ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_quotient_componentsIntegral_pow H n k hk).2 _ he)
  obtain ⟨Q, hQm, hQx⟩ := hint
  have hxp : ∀ i : ℕ, x ^ i ∈ 𝒜 0 := fun i => by
    have := SetLike.pow_mem_graded i hx
    rwa [smul_zero] at this
  let a : Fin Q.natDegree → integralClosure R S := fun i => ⟨GradedRing.proj 𝒜 0 (ψ (Q.coeff i)), hag _⟩
  let Q0 : (integralClosure R S)[X] := X ^ Q.natDegree + ∑ i : Fin Q.natDegree, C (a i) * X ^ (i : ℕ)
  have hQ0 : Q0.Monic := monic_X_pow_add (degree_sum_fin_lt a)
  have h1 : Q.eval₂ ψ x = 0 := hQx
  rw [hQm.as_sum] at h1
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C] at h1
  have h2 := congrArg (GradedRing.proj 𝒜 0) h1
  rw [map_add, map_sum, map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_of_mem 𝒜 (hxp _) 0, if_pos rfl] at h2
  have h3 : ∀ i ∈ Finset.range Q.natDegree, GradedRing.proj 𝒜 0 (ψ (Q.coeff i) * x ^ i) =
      GradedRing.proj 𝒜 0 (ψ (Q.coeff i)) * x ^ i := fun i _ => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.proj_mul_right 𝒜 (hxp i), sub_zero]
  rw [Finset.sum_congr rfl h3, ← Fin.sum_univ_eq_sum_range (fun i => GradedRing.proj 𝒜 0 (ψ (Q.coeff i)) * x ^ i)]
    at h2
  refine isIntegral_trans (A := integralClosure R S) x ⟨Q0, hQ0, ?_⟩
  simp only [Q0, eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C]
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.IntegralQuotientHypotheses.IntegralQuotientHypotheses
