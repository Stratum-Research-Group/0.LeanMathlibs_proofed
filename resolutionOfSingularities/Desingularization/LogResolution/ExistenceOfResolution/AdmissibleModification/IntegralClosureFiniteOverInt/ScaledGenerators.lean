import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.IntegralMultiples
import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.RationalToIntegralAdjoin
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.ScaledGenerators
section

open Polynomial

universe u

variable {L : Type u} [Field L] [CharZero L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.coeff_mul_mem_of_scaled_generators {s : ℕ} {P : Type*} [CommRing P] [Algebra P L] (AQ : Subalgebra ℚ L)
    (g : MvPolynomial (Fin s) ℚ →ₐ[ℚ] AQ) (m : Fin s → ℕ) (hm : ∀ i, 0 < m i)
    (hX : ∀ i, (m i : L) * (g (MvPolynomial.X i) : L) ∈ integralClosure P L)
    (Q : MvPolynomial (Fin s) ℚ) : ∃ k : ℕ, 0 < k ∧ (k : L) * (g Q : L) ∈ integralClosure P L := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    refine ⟨r.den, r.den_pos, ?_⟩
    have hd : (r.den : L) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
    have : ((g (MvPolynomial.C r) : AQ) : L) = (r : L) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
    rw [this, Rat.cast_def, mul_div_cancel₀ _ hd]
    exact intCast_mem _ _
  | add p q hp hq =>
    obtain ⟨k₁, h₁, e₁⟩ := hp
    obtain ⟨k₂, h₂, e₂⟩ := hq
    refine ⟨k₁ * k₂, Nat.mul_pos h₁ h₂, ?_⟩
    rw [map_add, Subalgebra.coe_add, show ((k₁ * k₂ : ℕ) : L) * ((g p : L) + (g q : L)) =
      (k₂ : L) * ((k₁ : L) * (g p : L)) + (k₁ : L) * ((k₂ : L) * (g q : L)) by push_cast; ring]
    exact add_mem (mul_mem (natCast_mem _ _) e₁) (mul_mem (natCast_mem _ _) e₂)
  | mul_X p i hp =>
    obtain ⟨k, hk, e⟩ := hp
    refine ⟨k * m i, ?_, ?_⟩
    · exact Nat.mul_pos hk (hm i)
    · rw [map_mul, Subalgebra.coe_mul, show ((k * m i : ℕ) : L) * ((g p : L) * (g (MvPolynomial.X i) : L)) =
        ((k : L) * (g p : L)) * ((m i : L) * (g (MvPolynomial.X i) : L)) by push_cast; ring]
      exact mul_mem e (hX i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_of_scaled_generators {s : ℕ} {P : Type*} [CommRing P] [Algebra P L] (AQ : Subalgebra ℚ L)
    (g : MvPolynomial (Fin s) ℚ →ₐ[ℚ] AQ) (hgint : g.IsIntegral) (m : Fin s → ℕ) (hm : ∀ i, 0 < m i)
    (hX : ∀ i, (m i : L) * (g (MvPolynomial.X i) : L) ∈ integralClosure P L) (a : AQ) :
    ∃ f : ℕ, 0 < f ∧ IsIntegral P ((f : L) * (a : L)) := by
  classical
  obtain ⟨q, hqm, hq⟩ := hgint a
  set p := q.map (AQ.val.toRingHom.comp g.toRingHom)
  have hcoef : ∀ i, p.coeff i = (g (q.coeff i) : L) := fun i => by
    rw [coeff_map]; rfl
  choose k hk0 hk using fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.coeff_mul_mem_of_scaled_generators (P := P) AQ g m hm hX (q.coeff i)
  set f := ∏ i ∈ Finset.range (p.natDegree + 1), k i
  have hf0 : 0 < f := Finset.prod_pos fun i _ => hk0 i
  refine ⟨f, hf0, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_of_isIntegral_integralClosure ?_⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_mul_of_coeff_mul_mem (integralClosure P L).toSubring p (hqm.map _) ?_ (natCast_mem _ _) fun i => ?_
  · rw [eval_map]
    have := congrArg AQ.val.toRingHom hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  · by_cases hi : i ∈ Finset.range (p.natDegree + 1)
    · have hfe : f = (∏ j ∈ (Finset.range (p.natDegree + 1)).erase i, k j) * k i :=
        (Finset.prod_erase_mul _ _ hi).symm
      rw [hfe, Nat.cast_mul, mul_assoc, hcoef]
      exact mul_mem (natCast_mem _ _) (hk i)
    · rw [Finset.mem_range, not_lt] at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_pow_mul_mem_span_of_isIntegral_of_base {P : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [IsNoetherianRing P]
    [Algebra P L] [FaithfulSMul P L] (Gs : Finset L)
    (hF : ∀ x : L, ∃ a ∈ Algebra.adjoin ℤ (Gs : Set L), ∃ b ∈ Algebra.adjoin ℤ (Gs : Set L),
      b ≠ 0 ∧ x = a / b)
    (n : ℕ) (hn : 0 < n) (hGs : ∀ a ∈ Gs, IsIntegral P ((n : L) * a))
    (hPA : ∀ r : P, algebraMap P L r ∈ Algebra.adjoin ℤ (Gs : Set L)) :
    ∃ T : Finset L, (∀ t ∈ T, IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) t) ∧
      ∀ x : L, IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) x →
        ∃ e : ℕ, (n : L) ^ e * x ∈ Submodule.span (Algebra.adjoin ℤ (Gs : Set L)) (T : Set L) := by
  classical
  set A := Algebra.adjoin ℤ (Gs : Set L)
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.finite_integralClosure_of_integral_multiples (P := P) Gs hF n hn hGs
  obtain ⟨U, hU⟩ := (Module.Finite.fg_top : (⊤ : Submodule P (integralClosure P L)).FG)
  letI : Algebra P A := ((algebraMap P L).codRestrict A hPA).toAlgebra
  haveI : IsScalarTower P A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨U.image Subtype.val, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ht
    exact (u.2 : IsIntegral P (u : L)).tower_top
  · intro x hx
    obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_pow_mul_mem_integralClosure_of_isIntegral (P := P) Gs n hGs hx
    refine ⟨e, ?_⟩
    have h1 : (⟨_, he⟩ : integralClosure P L) ∈ Submodule.span P (U : Set (integralClosure P L)) := by
      rw [hU]; trivial
    have h2 := Submodule.apply_mem_span_image_of_mem_span
      ((integralClosure P L).val.toLinearMap) h1
    rw [← Finset.coe_image] at h2
    exact Submodule.span_le_restrictScalars P A _ h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_pow_mul_mem_span_of_isIntegral (Gs : Finset L)
    (hF : ∀ x : L, ∃ a ∈ Algebra.adjoin ℤ (Gs : Set L), ∃ b ∈ Algebra.adjoin ℤ (Gs : Set L),
      b ≠ 0 ∧ x = a / b) :
    ∃ n : ℕ, 0 < n ∧ ∃ T : Finset L, (∀ t ∈ T, IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) t) ∧
      ∀ x : L, IsIntegral (Algebra.adjoin ℤ (Gs : Set L)) x →
        ∃ e : ℕ, (n : L) ^ e * x ∈ Submodule.span (Algebra.adjoin ℤ (Gs : Set L)) (T : Set L) := by
  classical
  set A := Algebra.adjoin ℤ (Gs : Set L)
  set AQ := Algebra.adjoin ℚ (Gs : Set L)
  haveI : Algebra.FiniteType ℚ AQ := (Subalgebra.fg_iff_finiteType AQ).1 ⟨Gs, rfl⟩
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg ℚ AQ
  have hy : ∀ i, ∃ m : ℕ, 0 < m ∧ (m : L) * (g (MvPolynomial.X i) : L) ∈ A :=
    fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_nat_mul_mem_adjoin_int_of_mem_adjoin_rat _ (g (MvPolynomial.X i)).2
  choose m hm0 hmA using hy
  let z : Fin s → L := fun i => (m i : L) * (g (MvPolynomial.X i) : L)
  let φ : MvPolynomial (Fin s) ℤ →ₐ[ℤ] L := MvPolynomial.aeval z
  let ψ : MvPolynomial (Fin s) ℚ →ₐ[ℚ] MvPolynomial (Fin s) ℚ :=
    MvPolynomial.aeval fun i => MvPolynomial.C (m i : ℚ) * MvPolynomial.X i
  let ψ' : MvPolynomial (Fin s) ℚ →ₐ[ℚ] MvPolynomial (Fin s) ℚ :=
    MvPolynomial.aeval fun i => MvPolynomial.C ((m i : ℚ)⁻¹) * MvPolynomial.X i
  have hψ : ∀ Q, ψ' (ψ Q) = Q := by
    intro Q
    change (ψ'.comp ψ) Q = AlgHom.id ℚ _ Q
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    have hmi : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hm0 i).ne'
    simp only [ψ, ψ', AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, AlgHom.id_apply, ← mul_assoc, ← MvPolynomial.C_mul,
      mul_inv_cancel₀ hmi, MvPolynomial.C_1, one_mul]
  have hφ : ∀ Q, φ Q = (g (ψ (MvPolynomial.map (Int.castRingHom ℚ) Q)) : L) := by
    intro Q
    have : (φ : MvPolynomial (Fin s) ℤ →+* L) = ((AQ.val.comp g).comp ψ).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro k; simp [φ]
      · intro i; simp [φ, ψ, z]
    exact RingHom.congr_fun this Q
  have hinj : Function.Injective φ := by
    intro a b hab
    rw [hφ, hφ] at hab
    have h1 := hginj (Subtype.val_injective hab)
    have h2 : ψ' (ψ _) = ψ' (ψ _) := congrArg ψ' h1
    rw [hψ, hψ] at h2
    exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int h2
  letI : Algebra (MvPolynomial (Fin s) ℤ) L := φ.toRingHom.toAlgebra
  haveI : FaithfulSMul (MvPolynomial (Fin s) ℤ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hX : ∀ i, (m i : L) * (g (MvPolynomial.X i) : L) ∈
      integralClosure (MvPolynomial (Fin s) ℤ) L := by
    intro i
    have : algebraMap (MvPolynomial (Fin s) ℤ) L (MvPolynomial.X i) = z i := MvPolynomial.aeval_X z i
    show z i ∈ _
    rw [← this]; exact isIntegral_algebraMap
  have hf : ∀ a ∈ Gs, ∃ f : ℕ, 0 < f ∧ IsIntegral (MvPolynomial (Fin s) ℤ) ((f : L) * a) :=
    fun a ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.isIntegral_of_scaled_generators AQ g hgint m hm0 hX ⟨a, Algebra.subset_adjoin ha⟩
  choose! f hf0 hfi using hf
  set n := ∏ a ∈ Gs, f a
  have hn : 0 < n := Finset.prod_pos fun a ha => hf0 a ha
  have hGs : ∀ a ∈ Gs, IsIntegral (MvPolynomial (Fin s) ℤ) ((n : L) * a) := by
    intro a ha
    have : (n : L) * a = ((∏ b ∈ Gs.erase a, f b : ℕ) : L) * ((f a : L) * a) := by
      rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ ha]
    rw [this]
    exact (show ((∏ b ∈ Gs.erase a, f b : ℕ) : L) ∈ integralClosure (MvPolynomial (Fin s) ℤ) L from
      natCast_mem _ _).mul (hfi a ha)
  have hPA : ∀ r, algebraMap (MvPolynomial (Fin s) ℤ) L r ∈ A := by
    have : φ.range ≤ A := by
      rw [MvPolynomial.aeval_range]
      exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hmA i)
    exact fun r => this ⟨r, rfl⟩
  exact ⟨n, hn, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.exists_pow_mul_mem_span_of_isIntegral_of_base Gs hF n hn hGs hPA⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IntegralClosureFiniteOverInt.ScaledGenerators
