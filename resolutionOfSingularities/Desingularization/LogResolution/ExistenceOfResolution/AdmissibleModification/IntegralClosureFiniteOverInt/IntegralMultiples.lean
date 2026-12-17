import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.RationalToIntegralAdjoin
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.IntegralMultiples
section

open Polynomial

universe u

variable {L : Type u} [Field L] [CharZero L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_pow_mul_mem_integralClosure_of_mem_adjoin {P : Type*} [CommRing P] [Algebra P L] (Gs : Finset L) (n : ℕ)
    (hGs : ∀ a ∈ Gs, IsIntegral P ((n : L) * a)) {c : L} (hc : c ∈ Algebra.adjoin ℤ (Gs : Set L)) :
    ∃ e : ℕ, (n : L) ^ e * c ∈ integralClosure P L := by
  have hn : ∀ k : ℕ, (n : L) ^ k ∈ integralClosure P L := fun k =>
    pow_mem (natCast_mem _ _) k
  induction hc using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by rw [pow_one]; exact hGs x hx⟩
  | algebraMap k => exact ⟨0, by rw [pow_zero, one_mul, eq_intCast]; exact intCast_mem _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨e₁, h₁⟩ := hx
    obtain ⟨e₂, h₂⟩ := hy
    refine ⟨e₁ + e₂, ?_⟩
    rw [show (n : L) ^ (e₁ + e₂) * (x + y) = (n : L) ^ e₂ * ((n : L) ^ e₁ * x) +
      (n : L) ^ e₁ * ((n : L) ^ e₂ * y) by ring]
    exact add_mem (mul_mem (hn e₂) h₁) (mul_mem (hn e₁) h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨e₁, h₁⟩ := hx
    obtain ⟨e₂, h₂⟩ := hy
    refine ⟨e₁ + e₂, ?_⟩
    rw [show (n : L) ^ (e₁ + e₂) * (x * y) = ((n : L) ^ e₁ * x) * ((n : L) ^ e₂ * y) by ring]
    exact mul_mem h₁ h₂

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_of_isIntegral_integralClosure {P : Type*} [CommRing P] [Algebra P L] {y : L}
    (hy : IsIntegral (integralClosure P L).toSubring y) : IsIntegral P y :=
  isIntegral_trans (A := integralClosure P L) y hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_pow_mul_mem_integralClosure_of_isIntegral {P : Type*} [CommRing P] [Algebra P L] (Gs : Finset L) (n : ℕ)
    (hGs : ∀ a ∈ Gs, IsIntegral P ((n : L) * a)) {x : L}
    (hx : IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) x) :
    ∃ e : ℕ, (n : L) ^ e * x ∈ integralClosure P L := by
  classical
  set A := Algebra.adjoin ℤ (Gs : Set L)
  obtain ⟨q, hqm, hq⟩ := hx
  set p := q.map (algebraMap A L)
  have hcA : ∀ i, p.coeff i ∈ A := fun i => by
    rw [coeff_map]; exact (q.coeff i).2
  choose e he using fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_pow_mul_mem_integralClosure_of_mem_adjoin (P := P) Gs n hGs (hcA i)
  set E := ∑ i ∈ Finset.range (p.natDegree + 1), e i
  have hn : ∀ k : ℕ, (n : L) ^ k ∈ integralClosure P L := fun k =>
    pow_mem (natCast_mem _ _) k
  refine ⟨E, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_of_isIntegral_integralClosure ?_⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_mul_of_coeff_mul_mem (integralClosure P L).toSubring p (hqm.map _) ?_ (hn E) fun i => ?_
  · rw [eval_map, ← aeval_def]; exact hq
  · by_cases hi : i ∈ Finset.range (p.natDegree + 1)
    · have hle : e i ≤ E := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      rw [show (n : L) ^ E * p.coeff i = (n : L) ^ (E - e i) * ((n : L) ^ e i * p.coeff i) by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]]
      exact mul_mem (hn _) (he i)
    · rw [Finset.mem_range, not_lt] at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.finite_integralClosure_of_integral_multiples {P : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [IsNoetherianRing P]
    [Algebra P L] [FaithfulSMul P L] (Gs : Finset L)
    (hF : ∀ x : L, ∃ a ∈ Algebra.adjoin ℤ (Gs : Set L), ∃ b ∈ Algebra.adjoin ℤ (Gs : Set L),
      b ≠ 0 ∧ x = a / b)
    (n : ℕ) (hn : 0 < n) (hGs : ∀ a ∈ Gs, IsIntegral P ((n : L) * a)) :
    Module.Finite P (integralClosure P L) := by
  classical
  let K := FractionRing P
  letI : Algebra K L := FractionRing.liftAlgebra P L
  haveI : CharZero K := (RingHom.charZero_iff (algebraMap K L).injective).2 inferInstance
  have hnK : (n : L) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hint : ∀ a ∈ Gs, IsIntegral K a := by
    intro a ha
    have h1 : IsIntegral K ((n : L) * a) := (hGs a ha).tower_top
    have h2 : IsIntegral K (algebraMap K L ((n : K)⁻¹)) := isIntegral_algebraMap
    have := h2.mul h1
    rwa [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ hnK, one_mul] at this
  set F := IntermediateField.adjoin K (Gs : Set L)
  haveI : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin hint
  have hAF : ∀ c ∈ Algebra.adjoin ℤ (Gs : Set L), c ∈ F := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K _ hx
    | algebraMap k => rw [eq_intCast]; exact intCast_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have htop : F = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hF x
    exact div_mem (hAF a ha) (hAF b hb)
  haveI : FiniteDimensional K (⊤ : IntermediateField K L) := htop ▸ inferInstance
  haveI : FiniteDimensional K L :=
    LinearEquiv.finiteDimensional IntermediateField.topEquiv.toLinearEquiv
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  haveI : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact IsIntegralClosure.finite P K L (integralClosure P L)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.IntegralMultiples
