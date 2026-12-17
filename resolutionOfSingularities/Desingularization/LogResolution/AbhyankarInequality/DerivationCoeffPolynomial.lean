import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.DerivationExtension

section
variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [AddCommGroup M] [Module T M] [Module S M] [Module R M]
  [IsScalarTower S T M] [IsScalarTower R T M] [IsScalarTower R S M]

theorem exists_derivation_extend_of_formallyEtale [Algebra.FormallyEtale S T] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  let L₀ : KaehlerDifferential R S →ₗ[S] M := D.liftKaehlerDifferential
  let L₁ : TensorProduct S T (KaehlerDifferential R S) →ₗ[T] M := L₀.liftBaseChange T
  let L₂ : KaehlerDifferential R T →ₗ[T] M := L₁ ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap
  refine ⟨L₂.compDer (KaehlerDifferential.D R T), fun s => ?_⟩
  simp [L₂, L₁, L₀, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem derivation_ext_of_formallyUnramified [Algebra.FormallyUnramified S T] (D₁ D₂ : Derivation R T M)
    (h : ∀ s, D₁ (algebraMap S T s) = D₂ (algebraMap S T s)) : D₁ = D₂ := by
  let E := D₁ - D₂
  have hE : ∀ s, E (algebraMap S T s) = 0 := fun s => by simp [E, h]
  let E' : Derivation S T M :=
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun s t => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, E.leibniz, hE, smul_zero, add_zero, algebraMap_smul]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  have h0 : E'.liftKaehlerDifferential = 0 :=
    LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  ext t
  have h1 := E'.liftKaehlerDifferential_comp_D t
  rw [h0] at h1
  have h2 : E t = 0 := (by simpa using h1.symm : E' t = 0)
  simpa [E, sub_eq_zero] using h2

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem max_le_add (a b : ℝ≥0) : max a b ≤ a + b := max_le le_self_add le_add_self

theorem exists_lipschitz_eval (P : Polynomial Ω) (a : Ω) : ∃ B : ℝ≥0, ∀ h : Ω, w (h - a) ≤ 1 →
    w (P.eval h - P.eval a) ≤ B * w (h - a) := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨0, fun h _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨B₁, h₁⟩ := hP
    obtain ⟨B₂, h₂⟩ := hQ
    refine ⟨B₁ + B₂, fun h hh => ?_⟩
    have e : (P + Q).eval h - (P + Q).eval a = (P.eval h - P.eval a) + (Q.eval h - Q.eval a) := by
      simp only [eval_add]; ring
    rw [e]
    calc _ ≤ max _ _ := w.map_add _ _
      _ ≤ _ + _ := max_le_add _ _
      _ ≤ B₁ * w (h - a) + B₂ * w (h - a) := add_le_add (h₁ h hh) (h₂ h hh)
      _ = _ := by ring
  | monomial n c hP =>
    obtain ⟨B, hB⟩ := hP
    refine ⟨B * (w a + 1) + w (eval a (C c * X ^ n)), fun h hh => ?_⟩
    have e : eval h (C c * X ^ (n + 1)) - eval a (C c * X ^ (n + 1)) =
        (eval h (C c * X ^ n) - eval a (C c * X ^ n)) * h + eval a (C c * X ^ n) * (h - a) := by
      simp only [eval_mul, eval_C, eval_pow, eval_X]; ring
    have hwh : w h ≤ w a + 1 := by
      have : h = a + (h - a) := by ring
      calc w h = w (a + (h - a)) := by rw [← this]
        _ ≤ max _ _ := w.map_add _ _
        _ ≤ w a + w (h - a) := max_le_add _ _
        _ ≤ w a + 1 := add_le_add le_rfl hh
    rw [e]
    calc _ ≤ max _ _ := w.map_add _ _
      _ ≤ _ + _ := max_le_add _ _
      _ = w (eval h (C c * X ^ n) - eval a (C c * X ^ n)) * w h +
          w (eval a (C c * X ^ n)) * w (h - a) := by rw [map_mul, map_mul]
      _ ≤ (B * w (h - a)) * (w a + 1) + w (eval a (C c * X ^ n)) * w (h - a) :=
          add_le_add (mul_le_mul' (hB h hh) hwh) le_rfl
      _ = _ := by ring

theorem valuation_le_of_approx_bound (a Da : Ω) (M B c : ℝ≥0) (hc : 0 < c)
    (H : ∀ ε : ℝ≥0, 0 < ε → ∃ h Dh : Ω, w (h - a) < ε ∧ w Dh ≤ M * w h ∧
      c * w (Dh - Da) ≤ B * w (h - a)) : w Da ≤ M * w a := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K₀ : ℝ≥0 := M + B / c
  set ε : ℝ≥0 := η / (K₀ + 1)
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨h, Dh, h1, h2, h3⟩ := H ε hε
  have hwh : w h ≤ w a + ε := by
    have : h = a + (h - a) := by ring
    calc w h = w (a + (h - a)) := by rw [← this]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ w a + w (h - a) := max_le_add _ _
      _ ≤ w a + ε := add_le_add le_rfl h1.le
  have h4 : w (Dh - Da) ≤ B * ε / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact h3.trans (mul_le_mul' le_rfl h1.le)
  have hK : K₀ * ε ≤ η := by
    calc K₀ * ε ≤ (K₀ + 1) * ε := mul_le_mul' le_self_add le_rfl
      _ = η := by simp only [ε]; rw [mul_div_cancel₀ _ (by positivity)]
  have e : Da = Dh - (Dh - Da) := by ring
  calc w Da = w (Dh - (Dh - Da)) := by rw [← e]
    _ ≤ max (w Dh) (w (Dh - Da)) := w.map_sub _ _
    _ ≤ w Dh + w (Dh - Da) := max_le_add _ _
    _ ≤ M * (w a + ε) + B * ε / c := add_le_add (h2.trans (mul_le_mul' le_rfl hwh)) h4
    _ = M * w a + K₀ * ε := by simp only [K₀]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ ≤ M * w a + η := add_le_add le_rfl hK

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem valuation_sub_le_add (w : Valuation Ω ℝ≥0) (x y : Ω) : w (x - y) ≤ w x + w y :=
  (w.map_sub _ _).trans (max_le_add _ _)

noncomputable def derivationCoeffPolynomial {F : IntermediateField k Ω} (D : Derivation k F Ω) (p : Polynomial F) :
    Polynomial Ω :=
  p.sum fun n c => monomial n (D c)

theorem derivationCoeffPolynomial_add {F : IntermediateField k Ω} (D : Derivation k F Ω) (p q : Polynomial F) :
    derivationCoeffPolynomial D (p + q) = derivationCoeffPolynomial D p + derivationCoeffPolynomial D q := by
  unfold derivationCoeffPolynomial; exact sum_add_index p q _ (fun n => by simp) (fun n a b => by simp [map_add])

theorem derivationCoeffPolynomial_monomial {F : IntermediateField k Ω} (D : Derivation k F Ω) (n : ℕ) (c : F) :
    derivationCoeffPolynomial D (monomial n c) = monomial n (D c) := by
  unfold derivationCoeffPolynomial; exact sum_monomial_index _ _ (by simp)

theorem derivation_apply_eval {F : IntermediateField k Ω} (D : Derivation k F Ω) (p : Polynomial F) (x : F) :
    D (eval x p) = eval (x : Ω) (derivationCoeffPolynomial D p) + ((eval x (derivative p) : F) : Ω) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivationCoeffPolynomial_add, eval_add, derivative_add, eval_add]; push_cast; ring
  | monomial n c =>
    rw [eval_monomial, derivationCoeffPolynomial_monomial, eval_monomial, derivative_monomial, eval_monomial, D.leibniz,
      D.leibniz_pow]
    rcases n with _ | n
    · simp [Algebra.smul_def]
    · simp only [nsmul_eq_mul]
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
      push_cast
      ring

theorem coe_eval_map_inclusion {K F : IntermediateField k Ω} (h : K ≤ F) (f : Polynomial K) (x : F) :
    ((eval x (f.map (inclusion h).toRingHom) : F) : Ω) = aeval (x : Ω) f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, map_add]; push_cast; rw [hp, hq]
  | monomial n c => simp [map_monomial, eval_monomial, aeval_monomial]

theorem valuation_apply_le_of_isSeparable (w : Valuation Ω ℝ≥0) {K F : IntermediateField k Ω} (h : K ≤ F)
    (D : Derivation k F Ω) (M : ℝ≥0) (hM : ∀ a : K, w (D ⟨a, h a.2⟩) ≤ M * w (a : Ω)) (a : F)
    (hsep : IsSeparable K (a : Ω))
    (hcl : ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K, w ((a : Ω) - c) < ε) : w (D a) ≤ M * w (a : Ω) := by
  set f := minpoly K (a : Ω)
  set φ : K →+* F := (inclusion h).toRingHom
  set p : Polynomial F := f.map φ
  have hev : ∀ x : F, ((eval x p : F) : Ω) = aeval (x : Ω) f := fun x => coe_eval_map_inclusion h f x
  have hevd : ∀ x : F, ((eval x (derivative p) : F) : Ω) = aeval (x : Ω) (derivative f) := by
    intro x
    rw [show derivative p = (derivative f).map φ from derivative_map f φ]
    exact coe_eval_map_inclusion h _ x
  have hpa : eval a p = 0 := Subtype.ext (by rw [hev]; simp [f])
  set u : Ω := aeval (a : Ω) (derivative f)
  have hu : u ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval K _)
  have hida : eval (a : Ω) (derivationCoeffPolynomial D p) + u * D a = 0 := by
    have := derivation_apply_eval D p a; rw [hpa, map_zero, hevd] at this; exact this.symm
  obtain ⟨B₁, hB₁⟩ := exists_lipschitz_eval w (f.map (algebraMap K Ω)) a
  obtain ⟨B₂, hB₂⟩ := exists_lipschitz_eval w ((derivative f).map (algebraMap K Ω)) a
  obtain ⟨B₃, hB₃⟩ := exists_lipschitz_eval w (derivationCoeffPolynomial D p) a
  refine valuation_le_of_approx_bound w (a : Ω) (D a) M (M * B₁ + B₃ + B₂ * (M * (w (a : Ω) + 1))) (w u)
    (pos_iff_ne_zero.2 ((w.ne_zero_iff).2 hu)) fun ε hε => ?_
  obtain ⟨c, hcK, hc⟩ := hcl (min ε 1) (lt_min hε one_pos)
  let hK : K := ⟨c, hcK⟩
  let hF : F := ⟨c, h hcK⟩
  have hc1 : w (c - (a : Ω)) ≤ 1 := by
    rw [w.map_sub_swap]; exact hc.le.trans (min_le_right _ _)
  refine ⟨c, D hF, ?_, hM hK, ?_⟩
  · rw [w.map_sub_swap]; exact hc.trans_le (min_le_left _ _)
  have idh := derivation_apply_eval D p hF
  rw [hevd] at idh
  have e1 : eval hF p = ⟨((eval hK f : K) : Ω), h (eval hK f).2⟩ := by
    rw [show hF = φ hK from rfl, eval_map, eval₂_at_apply]; rfl
  have e2 : ((eval hK f : K) : Ω) = aeval c f := by
    have := hev hF; rw [e1] at this; exact this
  have hD1 : w (D (eval hF p)) ≤ M * w (aeval c f) := by
    rw [e1, ← e2]; exact hM _
  have hf1 : w (aeval c f) ≤ B₁ * w (c - a) := by
    have := hB₁ c hc1
    rwa [eval_map_algebraMap, eval_map_algebraMap, minpoly.aeval, sub_zero] at this
  have hf2 : w (aeval c (derivative f) - u) ≤ B₂ * w (c - a) := by
    have := hB₂ c hc1
    rwa [eval_map_algebraMap, eval_map_algebraMap] at this
  have hP := hB₃ c hc1
  have hwc : w c ≤ w (a : Ω) + 1 := by
    have : c = (a : Ω) + (c - a) := by ring
    calc w c = w ((a : Ω) + (c - a)) := by rw [← this]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ _ := max_le_add _ _
      _ ≤ _ := add_le_add le_rfl hc1
  have hDh : w (D hF) ≤ M * (w (a : Ω) + 1) := (hM hK).trans (mul_le_mul' le_rfl hwc)
  have key : u * (D hF - D a) = D (eval hF p) - (eval c (derivationCoeffPolynomial D p) - eval (a : Ω) (derivationCoeffPolynomial D p)) -
      (aeval c (derivative f) - u) * D hF := by
    linear_combination (-1 : Ω) * idh + (-1 : Ω) * hida
  rw [← map_mul, key]
  calc _ ≤ w (D (eval hF p) - (eval c (derivationCoeffPolynomial D p) - eval (a : Ω) (derivationCoeffPolynomial D p))) +
        w ((aeval c (derivative f) - u) * D hF) := valuation_sub_le_add w _ _
    _ ≤ (w (D (eval hF p)) + w (eval c (derivationCoeffPolynomial D p) - eval (a : Ω) (derivationCoeffPolynomial D p))) +
        w ((aeval c (derivative f) - u) * D hF) := add_le_add (valuation_sub_le_add w _ _) le_rfl
    _ ≤ (M * (B₁ * w (c - a)) + B₃ * w (c - a)) + (B₂ * w (c - a)) * (M * (w (a : Ω) + 1)) := by
        rw [map_mul]
        exact add_le_add (add_le_add (hD1.trans (mul_le_mul' le_rfl hf1)) hP)
          (mul_le_mul' hf2 hDh)
    _ = _ := by ring

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem derivation_extends_unique_of_isSeparable {K F : IntermediateField k Ω} (h : K ≤ F) (hs : ∀ a ∈ F, IsSeparable K a) :
    (∀ D : Derivation k K Ω, ∃ D' : Derivation k F Ω, ∀ a : K, D' ⟨a, h a.2⟩ = D a) ∧
    (∀ D₁ D₂ : Derivation k F Ω, (∀ a : K, D₁ ⟨a, h a.2⟩ = D₂ ⟨a, h a.2⟩) → D₁ = D₂) := by
  letI : Algebra K F := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable K F := ⟨fun x =>
    IsSeparable.of_algHom _ (IsScalarTower.toAlgHom K F Ω) (hs x x.2)⟩
  haveI : Algebra.FormallyEtale K F := Algebra.FormallyEtale.of_isSeparable K F
  refine ⟨fun D => ?_, fun D₁ D₂ hD => ?_⟩
  · obtain ⟨D', hD'⟩ := exists_derivation_extend_of_formallyEtale (R := k) (S := K) (T := F) (M := Ω) D
    exact ⟨D', fun a => hD' a⟩
  · exact derivation_ext_of_formallyUnramified (R := k) (S := K) (T := F) (M := Ω) D₁ D₂ fun a => hD a

theorem eval_derivationCoeffPolynomial_mem {F : IntermediateField k Ω} (D : Derivation k F Ω) (p : Polynomial F) (x : Ω)
    (E : IntermediateField k Ω) (hx : x ∈ E) (hc : ∀ n, D (p.coeff n) ∈ E) :
    eval x (derivationCoeffPolynomial D p) ∈ E := by
  unfold derivationCoeffPolynomial
  rw [Polynomial.sum_def, eval_finsetSum]
  exact sum_mem fun n _ => by rw [eval_monomial]; exact mul_mem (hc n) (pow_mem hx n)

theorem derivation_apply_mem_of_isSeparable {K F : IntermediateField k Ω} (h : K ≤ F) (D : Derivation k F Ω) (a : F)
    (hsep : IsSeparable K (a : Ω)) (E : IntermediateField k Ω) (hFE : F ≤ E)
    (hc : ∀ b : K, D ⟨b, h b.2⟩ ∈ E) : D a ∈ E := by
  set f := minpoly K (a : Ω)
  set φ : K →+* F := (inclusion h).toRingHom
  set p : Polynomial F := f.map φ
  have hpa : eval a p = 0 := Subtype.ext (by rw [coe_eval_map_inclusion]; simp [f])
  have hevd : ((eval a (derivative p) : F) : Ω) = aeval (a : Ω) (derivative f) := by
    rw [show derivative p = (derivative f).map φ from derivative_map f φ]
    exact coe_eval_map_inclusion h _ a
  have hu : ((eval a (derivative p) : F) : Ω) ≠ 0 := by
    rw [hevd]; exact hsep.aeval_derivative_ne_zero (minpoly.aeval K _)
  have hida := derivation_apply_eval D p a
  rw [hpa, map_zero] at hida
  have e : D a = -eval (a : Ω) (derivationCoeffPolynomial D p) / ((eval a (derivative p) : F) : Ω) := by
    rw [eq_div_iff hu]; linear_combination (-1 : Ω) * hida
  rw [e]
  refine div_mem (neg_mem (eval_derivationCoeffPolynomial_mem D p a E (hFE a.2) fun n => ?_)) (hFE (eval a _).2)
  rw [show p.coeff n = φ (f.coeff n) from coeff_map φ n]
  exact hc _

end

end Desingularization.LogResolution.Henselization.DerivationExtension
