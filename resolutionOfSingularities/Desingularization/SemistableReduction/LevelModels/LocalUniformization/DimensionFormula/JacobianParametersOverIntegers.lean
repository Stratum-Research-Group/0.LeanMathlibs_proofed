import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersAtPrimesOverIntegers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteTypeDimensionFormula
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersAtPrime
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ScaledVariables
open MvPolynomial
universe u

section
variable {F : Type*} [Field F] {τ : Type*}

def scaleVariables (u : τ → F) : MvPolynomial τ F →ₐ[F] MvPolynomial τ F := aeval fun i => C (u i) * X i

theorem scaleVariables_C (u : τ → F) (x : F) : scaleVariables u (C x) = C x := by
  rw [scaleVariables, aeval_C, algebraMap_eq]

theorem scaleVariables_X (u : τ → F) (j : τ) : scaleVariables u (X j) = C (u j) * X j := by
  rw [scaleVariables, aeval_X]

theorem aeval_scaleVariables {A : Type*} [CommRing A] [Algebra F A] (u : τ → F) (w : τ → A) (p : MvPolynomial τ F) :
    aeval w (scaleVariables u p) = aeval (fun i => algebraMap F A (u i) * w i) p := by
  have h : (fun i => aeval w (C (u i) * X i)) = fun i => algebraMap F A (u i) * w i := by
    funext i; rw [_root_.map_mul, aeval_C, aeval_X]
  rw [scaleVariables, ← AlgHom.comp_apply, comp_aeval, h]

theorem scaleVariables_scaleVariables_of_mul_eq_one (u u' : τ → F) (h : ∀ i, u' i * u i = 1) (p : MvPolynomial τ F) : scaleVariables u (scaleVariables u' p) = p := by
  have h1 : (fun i => algebraMap F (MvPolynomial τ F) (u' i) * (C (u i) * X i)) = X := by
    funext i; rw [algebraMap_eq, ← mul_assoc, ← C_mul, h, C_1, one_mul]
  show aeval (fun i => C (u i) * X i) (scaleVariables u' p) = p
  rw [aeval_scaleVariables, h1, aeval_X_left_apply]

theorem pderiv_scaleVariables (u : τ → F) (i : τ) (p : MvPolynomial τ F) :
    pderiv i (scaleVariables u p) = C (u i) * scaleVariables u (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [scaleVariables_C, pderiv_C, _root_.map_zero, mul_zero]
  | add p q hp hq => rw [_root_.map_add, _root_.map_add, hp, hq, _root_.map_add, _root_.map_add, mul_add]
  | mul_X p j hp =>
    have e1 : pderiv i (scaleVariables u (p * X j)) =
        C (u i) * scaleVariables u (pderiv i p) * (C (u j) * X j) + scaleVariables u p * (C (u j) * pderiv i (X j)) := by
      rw [_root_.map_mul, scaleVariables_X, pderiv_mul, hp, pderiv_C_mul]
    have e2 : scaleVariables u (pderiv i (p * X j)) =
        scaleVariables u (pderiv i p) * (C (u j) * X j) + scaleVariables u p * scaleVariables u (pderiv i (X j)) := by
      rw [pderiv_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, scaleVariables_X]
    rw [e1, e2]
    by_cases hij : j = i
    · subst hij; rw [pderiv_X_self, _root_.map_one]; ring
    · rw [pderiv_X_of_ne hij, _root_.map_zero]; ring
end

section
variable {O F : Type*} [CommRing O] [Field F] (φ : O →+* F)

theorem map_aeval_eq {σ τ : Type*} (g : τ → MvPolynomial σ O) (P : MvPolynomial τ O) :
    map φ (aeval g P) = aeval (fun i => map φ (g i)) (map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, map_C, map_C, aeval_C, algebraMap_eq]
  | add p q hp hq => rw [_root_.map_add, _root_.map_add, hp, hq, _root_.map_add, _root_.map_add]
  | mul_X p i hp => rw [_root_.map_mul, _root_.map_mul, hp, aeval_X, _root_.map_mul, _root_.map_mul, map_X, aeval_X]

theorem C_mul_mem_iff {σ : Type*} (Q : Ideal (MvPolynomial σ F)) {c : F} (hc : c ≠ 0) (x : MvPolynomial σ F) :
    C c * x ∈ Q ↔ x ∈ Q :=
  ⟨fun h => by
    have h1 := Q.mul_mem_left (C c⁻¹) h
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h1, fun h => Q.mul_mem_left _ h⟩

theorem exists_denominator (hfr : ∀ x : F, ∃ a b : O, φ b ≠ 0 ∧ x * φ b = φ a) {τ : Type*} (p : MvPolynomial τ F) :
    ∃ b : O, φ b ≠ 0 ∧ ∃ p₀ : MvPolynomial τ O, map φ p₀ = C (φ b) * p := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨a, b, hb, h⟩ := hfr x
    exact ⟨b, hb, C a, by rw [map_C, ← h, ← C_mul, mul_comm]⟩
  | add p q hp hq =>
    obtain ⟨b, hb, p₀, h⟩ := hp
    obtain ⟨b', hb', q₀, h'⟩ := hq
    refine ⟨b * b', by rw [_root_.map_mul]; exact mul_ne_zero hb hb', C b' * p₀ + C b * q₀, ?_⟩
    rw [_root_.map_add, _root_.map_mul, _root_.map_mul, h, h', map_C, map_C, _root_.map_mul φ, C_mul]; ring
  | mul_X p i hp =>
    obtain ⟨b, hb, p₀, h⟩ := hp
    exact ⟨b, hb, p₀ * X i, by rw [_root_.map_mul, h, map_X, mul_assoc]⟩

theorem exists_common_denominator (hfr : ∀ x : F, ∃ a b : O, φ b ≠ 0 ∧ x * φ b = φ a) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {τ : Type*} (p : ι → MvPolynomial τ F) :
    ∃ b : O, φ b ≠ 0 ∧ ∀ i, ∃ p₀ : MvPolynomial τ O, map φ p₀ = C (φ b) * p i := by
  choose b hb p₀ h using fun i => exists_denominator φ hfr (p i)
  refine ⟨∏ i, b i, by rw [_root_.map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hb i,
    fun i => ⟨C (∏ j ∈ Finset.univ.erase i, b j) * p₀ i, ?_⟩⟩
  rw [_root_.map_mul, h, map_C, ← mul_assoc, ← C_mul, ← _root_.map_mul φ, mul_comm _ (b i),
    Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

theorem mem_span_C_of_map_eq_zero {σ : Type*} (q : Ideal (MvPolynomial σ O)) (hq : ∀ a : O, φ a = 0 → C a ∈ q)
    (r : MvPolynomial σ O) (hr : map φ r = 0) : r ∈ Ideal.span {x | x ∈ q ∧ ∃ a : O, x = C a} := by
  rw [← r.support_sum_monomial_coeff]
  refine Ideal.sum_mem _ fun n _ => ?_
  have h1 : monomial n (coeff n r) = monomial n 1 * C (coeff n r) := by
    rw [mul_comm, C_mul_monomial, mul_one]
  rw [h1]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨hq _ (by rw [← coeff_map, hr, MvPolynomial.coeff_zero_apply]), _, rfl⟩)
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal}

theorem map_ne_zero_of_valuation_eq_one {F : Type*} [Field F] (φ : vk.integer →+* F) {a : vk.integer} (ha : vk (a : k) = 1) : φ a ≠ 0 := by
  intro h0
  have ha0 : (a : k) ≠ 0 := fun h => by rw [h, _root_.map_zero] at ha; exact zero_ne_one ha
  have h1 : a * (⟨(a : k)⁻¹, by show vk _ ≤ 1; rw [map_inv₀, ha, inv_one]⟩ : vk.integer) = 1 :=
    Subtype.ext (mul_inv_cancel₀ ha0)
  have h2 := congrArg φ h1
  rw [_root_.map_mul, h0, zero_mul, _root_.map_one] at h2
  exact zero_ne_one h2

theorem exists_jacobianParameters_of_isPrime_map {F : Type u} [Field F] (φ : vk.integer →+* F)
    (hfr : ∀ x : F, ∃ a b : vk.integer, φ b ≠ 0 ∧ x * φ b = φ a) (hF : JacobianParameters.ExistsJacobianParametersAtPrime F)
    (σ : Type) [Fintype σ] [DecidableEq σ] (q : Ideal (MvPolynomial σ vk.integer)) (Q : Ideal (MvPolynomial σ F))
    (hQ : Q.IsPrime) (hqQ : ∀ x, x ∈ q ↔ map φ x ∈ Q) :
    ∃ (c' d' : ℕ) (y'' : Fin c' → MvPolynomial σ vk.integer) (W'' : Fin d' → MvPolynomial σ vk.integer)
      (h : σ ≃ (Fin c' ⊕ Fin d')),
    (∀ j, y'' j ∈ q) ∧
    (∀ f ∈ q, ∃ t ∉ q, t * f ∈ Ideal.span (Set.range y'' ∪ {x | x ∈ q ∧ ∃ a : vk.integer, x = MvPolynomial.C a})) ∧
    (∀ P : MvPolynomial (Fin d') vk.integer, (∃ n, vk ((P.coeff n : vk.integer) : k) = 1) → MvPolynomial.aeval W'' P ∉ q) ∧
    (∀ G : MvPolynomial σ vk.integer, ∃ P : MvPolynomial (Option (Fin d')) vk.integer,
      MvPolynomial.aeval (fun o => Option.elim o G W'') P ∈ q ∧
      MvPolynomial.aeval (fun o => Option.elim o G W'') (MvPolynomial.pderiv none P) ∉ q) ∧
    Matrix.det (Matrix.of fun (i l : Fin c' ⊕ Fin d') =>
      MvPolynomial.pderiv (h.symm l) (Sum.elim y'' W'' i)) ∉ q := by
  classical
  obtain ⟨c', d', yF, WF, h, p1, p2, p3, p4, p5⟩ := hF σ Q hQ
  choose a ha y'' hy using fun j => exists_denominator φ hfr (yF j)
  choose b hb W'' hW using fun i => exists_denominator φ hfr (WF i)
  have hq0 : ∀ x : vk.integer, φ x = 0 → C x ∈ q := fun x h0 =>
    (hqQ _).2 (by rw [map_C, h0, C_0]; exact Q.zero_mem)
  refine ⟨c', d', y'', W'', h, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hqQ, hy]; exact Q.mul_mem_left _ (p1 j)
  · intro f hf
    obtain ⟨tF, htF, hspan⟩ := p2 _ ((hqQ f).1 hf)
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 hspan
    obtain ⟨β, hβ, hfam⟩ := exists_common_denominator φ hfr
      (fun o : Option (Fin c') => o.elim tF fun j => g j * C (φ (a j))⁻¹)
    obtain ⟨t, ht⟩ := hfam none
    choose G hG using fun j => hfam (some j)
    have ht' : map φ t = C (φ β) * tF := ht
    have hG' : ∀ j, map φ (G j) = C (φ β) * (g j * C (φ (a j))⁻¹) := hG
    refine ⟨t, ?_, ?_⟩
    · rw [hqQ, ht']; exact fun hh => htF ((C_mul_mem_iff Q hβ _).1 hh)
    · have hterm : ∀ j, map φ (G j * y'' j) = C (φ β) * (g j * yF j) := by
        intro j
        have h1 : C (φ (a j))⁻¹ * C (φ (a j)) = (1 : MvPolynomial σ F) := by
          rw [← C_mul, inv_mul_cancel₀ (ha j), C_1]
        rw [_root_.map_mul, hG', hy]
        linear_combination (C (φ β) * g j * yF j) * h1
      have hr : map φ (t * f - ∑ j, G j * y'' j) = 0 := by
        rw [_root_.map_sub, _root_.map_mul, _root_.map_sum, ht']
        simp only [hterm]
        rw [← Finset.mul_sum, hg, mul_assoc, sub_self]
      have h1 : t * f = (t * f - ∑ j, G j * y'' j) + ∑ j, G j * y'' j := by ring
      rw [h1]
      exact Ideal.add_mem _ (Ideal.span_mono Set.subset_union_right (mem_span_C_of_map_eq_zero φ q hq0 _ hr))
        (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨j, rfl⟩)))
  · rintro P ⟨n, hn⟩ hmem
    rw [hqQ, map_aeval_eq] at hmem
    have e : (fun i => map φ (W'' i)) = fun i => algebraMap F (MvPolynomial σ F) (φ (b i)) * WF i :=
      funext fun i => by rw [hW, algebraMap_eq]
    rw [e, ← aeval_scaleVariables] at hmem
    refine p3 _ (fun h0 => ?_) hmem
    have h1 : map φ P = 0 := by
      rw [← scaleVariables_scaleVariables_of_mul_eq_one (fun i => (φ (b i))⁻¹) (fun i => φ (b i)) (fun i => mul_inv_cancel₀ (hb i)) (map φ P), h0,
        _root_.map_zero]
    have h2 := congrArg (coeff n) h1
    rw [coeff_map, MvPolynomial.coeff_zero_apply] at h2
    exact map_ne_zero_of_valuation_eq_one φ hn h2
  · intro G
    obtain ⟨PF, h1, h2⟩ := p4 (map φ G)
    set ũ : Option (Fin d') → F := fun o => o.elim 1 fun i => φ (b i) with hũ
    have hũ0 : ∀ o, ũ o ≠ 0 := fun o => by
      cases o with
      | none => exact one_ne_zero
      | some i => exact hb i
    obtain ⟨β, hβ, P, hP⟩ := exists_denominator φ hfr (scaleVariables (fun o => (ũ o)⁻¹) PF)
    have hsc : scaleVariables ũ (map φ P) = C (φ β) * PF := by
      rw [hP, _root_.map_mul, scaleVariables_C, scaleVariables_scaleVariables_of_mul_eq_one ũ (fun o => (ũ o)⁻¹) fun o => inv_mul_cancel₀ (hũ0 o)]
    have e : (fun o => map φ (Option.elim o G W'')) =
        fun o => algebraMap F (MvPolynomial σ F) (ũ o) * Option.elim o (map φ G) WF := by
      funext o
      cases o with
      | none => show map φ G = algebraMap F (MvPolynomial σ F) 1 * map φ G; rw [_root_.map_one, one_mul]
      | some i => show map φ (W'' i) = algebraMap F (MvPolynomial σ F) (φ (b i)) * WF i; rw [hW, algebraMap_eq]
    refine ⟨P, ?_, ?_⟩
    · rw [hqQ, map_aeval_eq, e, ← aeval_scaleVariables, hsc, _root_.map_mul]
      exact Q.mul_mem_left _ h1
    · have hd : scaleVariables ũ (map φ (pderiv none P)) = C (φ β) * pderiv none PF := by
        have h3 := pderiv_scaleVariables ũ none (map φ P)
        rw [hsc, pderiv_C_mul, show ũ none = 1 from rfl, C_1, one_mul, pderiv_map] at h3
        exact h3.symm
      rw [hqQ, map_aeval_eq, e, ← aeval_scaleVariables, hd, _root_.map_mul, aeval_C, algebraMap_eq, C_mul_mem_iff Q hβ]
      exact h2
  · rw [hqQ, RingHom.map_det]
    set s : Fin c' ⊕ Fin d' → F := Sum.elim (fun j => φ (a j)) fun i => φ (b i) with hs
    have hs0 : ∀ i, s i ≠ 0 := fun i => by
      cases i with
      | inl j => exact ha j
      | inr i => exact hb i
    have hrow : ∀ i, map φ (Sum.elim y'' W'' i) = C (s i) * Sum.elim yF WF i := fun i => by
      cases i with
      | inl j => exact hy j
      | inr i => exact hW i
    have hM : (map φ).mapMatrix (Matrix.of fun (i l : Fin c' ⊕ Fin d') => pderiv (h.symm l) (Sum.elim y'' W'' i)) =
        Matrix.of fun i l => C (s i) *
          (Matrix.of fun (i l : Fin c' ⊕ Fin d') => pderiv (h.symm l) (Sum.elim yF WF i)) i l := by
      ext i l : 2
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [← pderiv_map, hrow, pderiv_C_mul]
    rw [hM, Matrix.det_mul_column, ← _root_.map_prod, C_mul_mem_iff Q (Finset.prod_ne_zero_iff.2 fun i _ => hs0 i)]
    exact p5

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem existsJacobianParametersAtPrimeOverIntegers_of_residueField (κ : Type u) [Field κ] (ρ : vk.integer →+* κ) (hρ : Function.Surjective ρ)
    (hker : ∀ a : vk.integer, ρ a = 0 ↔ vk (a : k) < 1) (hκ : JacobianParameters.ExistsJacobianParametersAtPrime κ) (hk : JacobianParameters.ExistsJacobianParametersAtPrime k) : JacobianParameters.ExistsJacobianParametersAtPrimeOverIntegers vk := by
  intro σ _ _ q hq
  by_cases hv : ∃ a : vk.integer, a ≠ 0 ∧ C a ∈ q
  · obtain ⟨a, ha0, haq⟩ := hv
    have ha0' : (a : k) ≠ 0 := fun h => ha0 (Subtype.ext h)
    have hpos : 0 < vk (a : k) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0')
    have hm : ∀ b : vk.integer, vk (b : k) < 1 → C b ∈ q := by
      intro b hb
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hb
      have hc : vk ((b : k) ^ n / a) ≤ 1 := by
        rw [map_div₀, _root_.map_pow]; exact (div_le_one₀ hpos).2 hn.le
      have h1 : (C (b ^ n) : MvPolynomial σ vk.integer) = C a * C (⟨(b : k) ^ n / a, hc⟩ : vk.integer) := by
        rw [← C_mul]
        congr 1
        exact Subtype.ext (mul_div_cancel₀ _ ha0').symm
      exact hq.mem_of_pow_mem n (by rw [← C_pow, h1]; exact q.mul_mem_right _ haq)
    have hker' : RingHom.ker (map ρ : MvPolynomial σ vk.integer →+* MvPolynomial σ κ) ≤ q := fun r hr =>
      by
        have hsub : {x | x ∈ q ∧ ∃ a : vk.integer, x = C a} ⊆ (q : Set (MvPolynomial σ vk.integer)) := fun x hx => hx.1
        exact (Ideal.span_le.2 hsub) (mem_span_C_of_map_eq_zero ρ q (fun x h0 => hm x ((hker x).1 h0)) r hr)
    have hsurj : Function.Surjective (map ρ : MvPolynomial σ vk.integer →+* MvPolynomial σ κ) := map_surjective ρ hρ
    refine exists_jacobianParameters_of_isPrime_map ρ (fun x => ?_) hκ σ q (Ideal.map (map ρ) q) (Ideal.map_isPrime_of_surjective hsurj hker')
      (fun x => ⟨Ideal.mem_map_of_mem _, fun hx => ?_⟩)
    · obtain ⟨y, rfl⟩ := hρ x
      exact ⟨y, 1, by rw [_root_.map_one]; exact one_ne_zero, by rw [_root_.map_one, mul_one]⟩
    · have h1 : x ∈ Ideal.comap (map ρ) (Ideal.map (map ρ) q) := hx
      rw [Ideal.comap_map_of_surjective _ hsurj] at h1
      exact (sup_le le_rfl hker') h1
  · have hv' : ∀ a : vk.integer, C a ∈ q → a = 0 := fun a ha => by
      by_contra h0; exact hv ⟨a, h0, ha⟩
    have hfr : ∀ x : k, ∃ a b : vk.integer, algebraMap vk.integer k b ≠ 0 ∧
        x * algebraMap vk.integer k b = algebraMap vk.integer k a := by
      intro x
      rcases le_total (vk x) 1 with h1 | h1
      · exact ⟨⟨x, h1⟩, 1, by rw [_root_.map_one]; exact one_ne_zero, by rw [_root_.map_one, mul_one]; rfl⟩
      · have h0 : x ≠ 0 := fun h0 => by rw [h0, _root_.map_zero] at h1; exact absurd h1 (by simp)
        have h2 : vk x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
        refine ⟨1, ⟨x⁻¹, h2⟩, inv_ne_zero h0, ?_⟩
        rw [_root_.map_one]; exact mul_inv_cancel₀ h0
    haveI : IsFractionRing vk.integer k := IsFractionRing.of_field vk.integer k fun z => by
      obtain ⟨a, b, hb, h⟩ := hfr z
      exact ⟨a, b, eq_div_of_mul_eq hb h⟩
    haveI := MvPolynomial.isLocalization (σ := σ) (nonZeroDivisors vk.integer) k
    have hdis : Disjoint ((Submonoid.map (C : vk.integer →+* MvPolynomial σ vk.integer) (nonZeroDivisors vk.integer) :
        Submonoid (MvPolynomial σ vk.integer)) : Set (MvPolynomial σ vk.integer)) (q : Set (MvPolynomial σ vk.integer)) :=
      Set.disjoint_left.2 (by
        rintro _ ⟨a, ha, rfl⟩ hq'
        exact nonZeroDivisors.ne_zero ha (hv' a hq'))
    have hcm := IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.map (C : vk.integer →+* MvPolynomial σ vk.integer) (nonZeroDivisors vk.integer)) (MvPolynomial σ k) hq hdis
    refine exists_jacobianParameters_of_isPrime_map (algebraMap vk.integer k) hfr hk σ q
      (Ideal.map (algebraMap (MvPolynomial σ vk.integer) (MvPolynomial σ k)) q)
      (IsLocalization.isPrime_of_isPrime_disjoint _ _ q hq hdis)
      (fun x => ⟨fun hx => Ideal.mem_map_of_mem _ hx, fun hx => ?_⟩)
    rw [← hcm]
    exact hx

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ScaledVariables

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
theorem existsJacobianParametersAtPrimeOverIntegers_of_perfect (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (κ : Type u) [Field κ] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField κ]
    (ρ : vk.integer →+* κ) (hρ : Function.Surjective ρ) (hker : ∀ a : vk.integer, ρ a = 0 ↔ vk (a : k) < 1) : JacobianParameters.ExistsJacobianParametersAtPrimeOverIntegers vk :=
  ScaledVariables.existsJacobianParametersAtPrimeOverIntegers_of_residueField κ ρ hρ hker (existsJacobianParametersAtPrime_of_dimensionFormula κ (dimensionFormulaFiniteType κ)) (existsJacobianParametersAtPrime_of_dimensionFormula k (dimensionFormulaFiniteType k))
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
