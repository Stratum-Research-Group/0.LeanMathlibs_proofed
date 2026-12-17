import Desingularization.SemistableReduction.AbhyankarInequality.DerivationExtension

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem aeval_mem_of_le (C E : IntermediateField k Ω) (hCE : C ≤ E) (T : Ω) (hT : T ∈ E)
    (P : Polynomial C) : aeval T P ∈ E := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]; exact mul_mem (hCE c.2) (pow_mem hT n)

theorem exists_eq_aeval_div_aeval_of_mem_sup_adjoin (C : IntermediateField k Ω) (T x : Ω) (hx : x ∈ C ⊔ k⟮T⟯) :
    ∃ P Q : Polynomial C, x = aeval T P / aeval T Q := by
  rw [← restrictScalars_adjoin_eq_sup] at hx
  exact (mem_adjoin_simple_iff C x).1 hx

theorem transcendental_of_not_mem (C : IntermediateField k Ω) [IsAlgClosed C] (T : Ω) (hT : T ∉ C) :
    Transcendental C T := by
  intro halg
  have hi := halg.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C T h1
  exact hT (hc ▸ c.2)

theorem valuation_aeval_derivative_mul_le (w : Valuation Ω ℝ≥0) (C : IntermediateField k Ω) [IsAlgClosed C] (T : Ω)
    (ρ : ℝ≥0) (hρ : ∀ c ∈ C, ρ ≤ w (T - c)) (P : Polynomial C) :
    w (aeval T (derivative P)) * ρ ≤ w (aeval T P) := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases h0 : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0]; simp
  have hdeg : P.degree ≠ 0 := by
    intro hd; exact h0 (natDegree_eq_of_degree_eq_some hd)
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root P hdeg
  set Q := P /ₘ (X - Polynomial.C τ)
  have hPQ : (X - Polynomial.C τ) * Q = P := mul_divByMonic_eq_iff_isRoot.2 hτ
  have hQd : Q.natDegree < n := by
    rw [natDegree_divByMonic P (monic_X_sub_C τ), natDegree_X_sub_C]; omega
  have ihQ := ih _ hQd Q rfl
  rw [← hPQ, derivative_mul]
  simp only [derivative_X, derivative_C, sub_zero, one_mul, map_add, map_mul,
    map_sub, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
  have hτρ := hρ τ τ.2
  set A := aeval T Q
  set B := (T - (τ : Ω)) * aeval T (derivative Q)
  have hA : w A * ρ ≤ w (T - τ) * w A := by rw [mul_comm]; exact mul_le_mul' hτρ le_rfl
  have hB : w B * ρ ≤ w (T - τ) * w A := by
    simp only [B, map_mul, mul_assoc]; exact mul_le_mul' le_rfl ihQ
  calc w (A + B) * ρ ≤ max (w A) (w B) * ρ := mul_le_mul' (w.map_add _ _) le_rfl
    _ ≤ w (T - τ) * w A := by
      rcases le_total (w A) (w B) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA

theorem valuation_apply_mul_le_of_eq_aeval_div (w : Valuation Ω ℝ≥0) (C K : IntermediateField k Ω) [IsAlgClosed C]
    (hCK : C ≤ K) (T : Ω) (hTK : T ∈ K) (ρ : ℝ≥0) (hρ : ∀ c ∈ C, ρ ≤ w (T - c))
    (hgen : ∀ x ∈ K, ∃ P Q : Polynomial C, x = aeval T P / aeval T Q)
    (δ : Derivation k K Ω)
    (hδ : ∀ (x : K) (P : Polynomial C), (x : Ω) = aeval T P → δ x = aeval T (derivative P))
    (a : K) : w (δ a) * ρ ≤ w (a : Ω) := by
  obtain ⟨P, Q, ha⟩ := hgen a a.2
  by_cases hq : aeval T Q = 0
  · have : a = 0 := Subtype.ext (by rw [ha, hq, div_zero]; rfl)
    subst this; simp
  let pK : K := ⟨aeval T P, aeval_mem_of_le C K hCK T hTK P⟩
  let qK : K := ⟨aeval T Q, aeval_mem_of_le C K hCK T hTK Q⟩
  have hapq : a * qK = pK := Subtype.ext (by
    simp only [MulMemClass.coe_mul, pK, qK]; rw [ha]; field_simp)
  have e := congrArg δ hapq
  rw [δ.leibniz, hδ qK Q rfl, hδ pK P rfl] at e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e
  have hPa : aeval T P = (a : Ω) * aeval T Q := by rw [ha]; field_simp
  have key : aeval T Q * δ a = aeval T (derivative P) - a * aeval T (derivative Q) := by
    simp only [qK] at e; linear_combination e
  have hqpos : 0 < w (aeval T Q) := pos_iff_ne_zero.2 ((w.ne_zero_iff).2 hq)
  refine le_of_mul_le_mul_left ?_ hqpos
  calc w (aeval T Q) * (w (δ a) * ρ) = w (aeval T Q * δ a) * ρ := by rw [map_mul]; ring
    _ = w (aeval T (derivative P) - a * aeval T (derivative Q)) * ρ := by rw [key]
    _ ≤ max (w (aeval T (derivative P))) (w (a * aeval T (derivative Q))) * ρ :=
        mul_le_mul' (w.map_sub _ _) le_rfl
    _ ≤ w (aeval T Q) * w (a : Ω) := by
      have h1 := valuation_aeval_derivative_mul_le w C T ρ hρ P
      have h2 := valuation_aeval_derivative_mul_le w C T ρ hρ Q
      rw [hPa, map_mul] at h1
      rcases le_total (w (aeval T (derivative P))) (w (a * aeval T (derivative Q))) with h | h
      · rw [max_eq_right h, map_mul, mul_assoc, mul_comm (w (aeval T Q))]
        exact mul_le_mul' le_rfl h2
      · rw [max_eq_left h, mul_comm (w (aeval T Q))]; exact h1

theorem exists_derivation_eq_aeval_derivative (C K : IntermediateField k Ω) (hCK : C ≤ K) (T : Ω) (hTK : T ∈ K)
    (hT : Transcendental C T) (hgen : ∀ x ∈ K, ∃ P Q : Polynomial C, x = aeval T P / aeval T Q) :
    ∃ δ : Derivation k K Ω, (∀ c : K, (c : Ω) ∈ C → δ c = 0) ∧ (∀ x : K, δ x ∈ K) ∧
      (∀ (x : K) (P : Polynomial C), (x : Ω) = aeval T P → δ x = aeval T (derivative P)) := by
  let _ : Algebra C K := (inclusion hCK).toRingHom.toAlgebra
  have tkCK : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have tCKΩ : IsScalarTower C K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let T' : K := ⟨T, hTK⟩
  have hcoe : ∀ P : Polynomial C, ((aeval T' P : K) : Ω) = aeval T P := fun P => by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply]; rfl
  let _ : Algebra (Polynomial C) K := (aeval T' : Polynomial C →ₐ[C] K).toRingHom.toAlgebra
  have hpol : ∀ P : Polynomial C, algebraMap (Polynomial C) K P = aeval T' P := fun _ => rfl
  have tCPK : IsScalarTower C (Polynomial C) K :=
    IsScalarTower.of_algebraMap_eq fun c => by rw [hpol]; exact ((aeval T').commutes c).symm
  have hinj : Function.Injective (algebraMap (Polynomial C) K) := by
    intro P Q hPQ
    apply (transcendental_iff_injective.1 hT)
    rw [← hcoe, ← hcoe]; exact congrArg Subtype.val hPQ
  have : FaithfulSMul (Polynomial C) K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsFractionRing (Polynomial C) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨P, Q, h⟩ := hgen z z.2
    exact ⟨P, Q, Subtype.ext (by rw [IntermediateField.coe_div, hpol, hpol, hcoe, hcoe]; exact h)⟩
  have : Algebra.FormallyEtale (Polynomial C) K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial C))
  let D₀ : Derivation C (Polynomial C) K := Polynomial.mkDerivation C (1 : K)
  obtain ⟨D₁, hD₁⟩ := exists_comp_algebraMap_eq_of_formallyEtale (R := C) (S := Polynomial C) (T := K) (M := K) D₀
  let δ : Derivation k K Ω := (Algebra.linearMap K Ω).compDer (D₁.restrictScalars k)
  have hδ : ∀ x, δ x = ((D₁ x : K) : Ω) := fun _ => rfl
  have hval : ∀ P : Polynomial C, D₁ (aeval T' P) = aeval T' (derivative P) := fun P => by
    rw [← hpol, hD₁, Polynomial.mkDerivation_apply, Algebra.smul_def, mul_one]; rfl
  refine ⟨δ, fun c hc => ?_, fun x => by rw [hδ]; exact (D₁ x).2, fun x P hx => ?_⟩
  · have : c = algebraMap C K ⟨c, hc⟩ := Subtype.ext rfl
    rw [hδ, this, D₁.map_algebraMap]; rfl
  · have : x = aeval T' P := Subtype.ext (by rw [hcoe]; exact hx)
    rw [hδ, this, hval, hcoe]

end Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound
