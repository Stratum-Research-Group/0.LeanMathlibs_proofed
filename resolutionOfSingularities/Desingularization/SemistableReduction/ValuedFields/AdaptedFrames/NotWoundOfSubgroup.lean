import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AdaptedBasis
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

variable {κ : Type u} [Field κ]

lemma span_eq_top_of_injective {m n : ℕ} {B : Type u} [CommRing B] [Algebra κ B] (J : Set (MvPolynomial (Fin m) κ))
    (Ψ : MvPolynomial (Fin n) κ →ₐ[κ] B) (hΨ : Function.Injective Ψ)
    (F : MvPolynomial (Fin m) (MvPolynomial (Fin n) κ))
    (hF : map (Ψ : MvPolynomial (Fin n) κ →+* B) F ∈ Submodule.span B (map (algebraMap κ B) '' J)) :
    F ∈ Submodule.span (MvPolynomial (Fin n) κ) (map (C : κ →+* MvPolynomial (Fin n) κ) '' J) := by
  classical
  set Φ := commAlgEquiv κ (Fin n) (Fin m)
  set G := Φ.symm F
  have hFG : F = Φ G := by simp [G]
  have hX : ∀ β : Fin n →₀ ℕ, Φ (β.prod fun j e => X j ^ e) = C (β.prod fun j e => X j ^ e) := by
    intro β
    rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, map_pow]; simp only [Φ, commAlgEquiv_X]
  have hdec : F = ∑ β ∈ G.support, C (MvPolynomial.monomial β 1) * map C (G.coeff β) := by
    conv_lhs => rw [hFG, G.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [monomial_eq, map_mul, hX, mul_comm]
    simp only [Φ, commAlgEquiv_C, monomial_eq, C_1, one_mul]
  have hw : ∀ β, G.coeff β ∈ Submodule.span κ J := by
    intro β
    by_contra hβ
    obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_notMem hβ
    let ℓB : MvPolynomial (Fin m) B →ₗ[B] B :=
      (basisMonomials (Fin m) B).constr B (fun α => algebraMap κ B (ℓ (MvPolynomial.monomial α 1)))
    have hℓB : ∀ (α : Fin m →₀ ℕ) (r : B), ℓB (MvPolynomial.monomial α r) = r * algebraMap κ B (ℓ (MvPolynomial.monomial α 1)) := by
      intro α r
      have : MvPolynomial.monomial α r = r • (basisMonomials (Fin m) B) α := by
        rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
      rw [this, map_smul, Module.Basis.constr_basis, smul_eq_mul]
    have h1 : ∀ G₀ : MvPolynomial (Fin m) κ, ℓB (map (algebraMap κ B) G₀) = algebraMap κ B (ℓ G₀) := by
      intro G₀
      induction G₀ using MvPolynomial.induction_on' with
      | monomial α a =>
        rw [map_monomial, hℓB, ← map_mul]
        congr 1
        rw [show MvPolynomial.monomial α a = a • MvPolynomial.monomial α (1 : κ) by rw [smul_monomial, smul_eq_mul, mul_one],
          map_smul, smul_eq_mul]
      | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
    have h2 : ∀ x ∈ Submodule.span B (map (algebraMap κ B) '' J), ℓB x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨G₀, hG₀, rfl⟩ := hy
        rw [h1, hker (Submodule.subset_span hG₀), map_zero]
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul r y _ hy => rw [map_smul, hy, smul_zero]
    have hΨC : ∀ w : MvPolynomial (Fin m) κ, map (Ψ : MvPolynomial (Fin n) κ →+* B) (map C w) = map (algebraMap κ B) w := by
      intro w
      have e : (Ψ : MvPolynomial (Fin n) κ →+* B).comp C = algebraMap κ B := RingHom.ext fun r => Ψ.commutes r
      rw [map_map, e]
    have h3 : ℓB (map (Ψ : MvPolynomial (Fin n) κ →+* B) F) =
        Ψ (∑ β ∈ G.support, MvPolynomial.monomial β (ℓ (G.coeff β))) := by
      rw [hdec, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_C, hΨC, ← smul_eq_C_mul, map_smul, h1, smul_eq_mul]
      rw [show MvPolynomial.monomial β (ℓ (G.coeff β)) = ℓ (G.coeff β) • MvPolynomial.monomial β (1 : κ) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, Algebra.smul_def, mul_comm]
      rfl
    have hQ : ∑ β ∈ G.support, MvPolynomial.monomial β (ℓ (G.coeff β)) = 0 :=
      hΨ (by rw [← h3, h2 _ hF, map_zero])
    have hc := congrArg (coeff β) hQ
    rw [coeff_sum, MvPolynomial.coeff_zero_apply] at hc
    by_cases hs : β ∈ G.support
    · rw [Finset.sum_eq_single β (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun h => absurd hs h), coeff_monomial, if_pos rfl] at hc
      exact hℓ hc
    · exact hℓ (by rw [MvPolynomial.notMem_support_iff.mp hs, map_zero])
  rw [hdec]
  refine Submodule.sum_mem _ fun β _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (map_mem_span C J _ (hw β))

lemma stabilizer_eq_of_injective {m n : ℕ} {B : Type u} [CommRing B] [Algebra κ B] (J : Set (MvPolynomial (Fin m) κ))
    (Ψ : MvPolynomial (Fin n) κ →ₐ[κ] B) (hΨ : Function.Injective Ψ)
    (f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ))
    (h : Stabilizer (algebraMap κ B) J (f.map Ψ)) : Stabilizer C J f := by
  refine stabilizer_eq_of_generators _ J _ ⟨fun a => hΨ ?_, fun a l hal => hΨ ?_⟩ ?_
  · have := h.1.1 a; simp only [Matrix.map_apply] at this; rw [this, map_one]
  · have := h.1.2 a l hal; simp only [Matrix.map_apply] at this; rw [this, map_zero]
  · intro G₀ hG₀
    refine span_eq_top_of_injective J Ψ hΨ _ ?_
    have e : (Ψ : MvPolynomial (Fin n) κ →+* B).comp C = algebraMap κ B := RingHom.ext fun r => Ψ.commutes r
    rw [map_substitution, map_map, e]
    exact h.2 _ (Submodule.subset_span ⟨G₀, hG₀, rfl⟩)

lemma not_isWound_of_exists_subgroup {m n : ℕ} (J : Set (MvPolynomial (Fin m) κ))
    (f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) (hst : Stabilizer C J f)
    (h0 : f.map (eval 0) = 1) (hne : f ≠ 1) : ¬ IsWound J := by
  classical
  have := infinite_separableClosure (κ := κ)
  obtain ⟨a, l, hal⟩ : ∃ a l, f a l ≠ (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l := by
    by_contra h; push_neg at h; exact hne (Matrix.ext h)
  set ι := algebraMap κ (SeparableClosure κ)
  obtain ⟨v, hv⟩ : ∃ v : Fin n → SeparableClosure κ, eval₂ ι v (f a l) ≠
      eval₂ ι v ((1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l) := by
    by_contra h; push_neg at h
    apply hal
    apply map_injective ι ι.injective
    apply MvPolynomial.funext
    intro x; rw [MvPolynomial.eval_map, MvPolynomial.eval_map]; exact h x
  let ρ : MvPolynomial (Fin n) κ →+* Polynomial (SeparableClosure κ) :=
    eval₂Hom (Polynomial.C.comp ι) (fun j => Polynomial.C (v j) * Polynomial.X)
  have hρC : ρ.comp C = Polynomial.C.comp ι := RingHom.ext fun r => by simp [ρ]
  have h0' : (Polynomial.constantCoeff).comp ρ = ι.comp (eval 0) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  have h1' : (Polynomial.evalRingHom 1).comp ρ = eval₂Hom ι v := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  intro hw
  have hst' := stabilizer_map C ρ J f hst
  rw [hρC] at hst'
  have hγ0 : (f.map ρ).map (fun q => q.coeff 0) = 1 := by
    ext a' l'
    have := congrArg (fun M => M a' l') h0
    simp only [Matrix.map_apply] at this ⊢
    rw [← Polynomial.constantCoeff_apply, ← RingHom.comp_apply, h0', RingHom.comp_apply, this]
    by_cases h : a' = l' <;> simp [Matrix.one_apply, h]
  have hγ := hw _ hst' hγ0
  have := congrArg (fun M => (M a l).eval 1) hγ
  simp only [Matrix.map_apply] at this
  rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply, h1', coe_eval₂Hom] at this
  apply hv
  rw [this]
  by_cases h : a = l <;> simp [Matrix.one_apply, h]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
