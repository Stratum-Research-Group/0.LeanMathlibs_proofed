import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ThickLocalUniformization.ImplicitPresentation
import Desingularization.LogResolution.ThickLocalUniformization.FirstOrderExpansion
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem exists_map_subtype_eq_of_coeff_mem {τ : Type} (B : Subring Ω) (P : MvPolynomial τ Ω) (h : ∀ d, coeff d P ∈ B) :
    ∃ Q : MvPolynomial τ B, map B.subtype Q = P := by
  refine ⟨∑ d ∈ P.support, monomial d ⟨coeff d P, h d⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial, Subring.coe_subtype]
  exact (as_sum P).symm

theorem aeval_mem_of_forall_coeff_mem {τ A : Type*} [CommRing A] (I : Ideal A) (x : τ → A) (P : MvPolynomial τ A) (h : ∀ d, coeff d P ∈ I) :
    aeval x P ∈ I := by
  rw [as_sum P, map_sum]
  refine I.sum_mem fun d _ => ?_
  rw [aeval_monomial]
  exact I.mul_mem_right _ (h d)

theorem isAdmissible_subtype_normLtOneIdeal (B : Subring Ω) (hB : ∀ x ∈ B, ‖x‖ ≤ 1) : IsAdmissible (normLtOneIdeal B) B.subtype := by
  refine ⟨fun a => hB a a.2, fun a ha => ?_⟩
  refine Submodule.span_induction (p := fun (x : B) _ => ‖(x : Ω)‖ < 1) (fun x hx => hx) (by simp)
    (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) ha
  · exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (x : Ω) y) (max_lt hx hy)
  · show ‖(r : Ω) * x‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hB r r.2)) hx

theorem isPresentedFunctionValue_add_mul_of_solution (κ : Subfield Ω) (hsol : HasUniqueSolutions κ) (B : Subring Ω) [Algebra κ B]
    (hκ : ∀ c : κ, ((algebraMap κ B c : B) : Ω) = c) (hB : ∀ x ∈ B, ‖x‖ ≤ 1)
    {α ρ : Type} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
    (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α) (φ : ∀ l, MvPowerSeries (Fin (n l)) κ)
    (E : α → MvPolynomial (α ⊕ ρ) Ω) (c Y : α → Ω) (ε : ℝ) (hε : ε < 1) (hE : ∀ j, CoeffNormLe ε (E j))
    (hEB : ∀ j d, coeff d (E j) ∈ B) (hcB : ∀ j, c j ∈ B) (harg : ∀ l i, ‖c (arg l i)‖ < 1)
    (hY : ∀ j, ‖Y j - c j‖ < 1)
    (hz : ∀ j, Y j - c j + eval (Sum.elim Y fun l => ∑' d : Fin (n l) →₀ ℕ, (φ l d : Ω) * ∏ i, Y (arg l i) ^ d i) (E j) = 0)
    (z₀ lam : Ω) (hz₀ : z₀ ∈ B) (hlam : lam ∈ B) (j₀ : α) (hj₀ : c j₀ = 0) : IsPresentedFunctionValue κ B (z₀ + lam * Y j₀) := by
  classical
  choose E' hE' using fun j => exists_map_subtype_eq_of_coeff_mem B (E j) (hEB j)
  let c' : α → B := fun j => ⟨c j, hcB j⟩
  let G : α → MvPolynomial (α ⊕ ρ) B := fun j => X (Sum.inl j) - C (c' j) + E' j
  have hCoeffMemNormLtOne : ∀ j d, coeff d (E' j) ∈ normLtOneIdeal B := fun j d => Ideal.subset_span (by
    have := hE j d
    rw [← hE' j, coeff_map] at this
    exact lt_of_le_of_lt this hε)
  have hdI : ∀ j x d, coeff d (pderiv x (E' j)) ∈ normLtOneIdeal B := fun j x d => by
    rw [coeff_pderiv]; exact Ideal.mul_mem_right _ _ (hCoeffMemNormLtOne j _)
  obtain ⟨P, e, f, h1, h2, h3, h4⟩ := exists_implicitPresentation (F := Ω) (I := normLtOneIdeal B) n arg φ G c'
    (fun l i => Ideal.subset_span (harg l i))
    (fun j => by
      simp only [G, map_add, map_sub, aeval_X, aeval_C, Sum.elim_inl, Algebra.algebraMap_self, RingHom.id_apply, sub_self,
        zero_add]
      exact aeval_mem_of_forall_coeff_mem _ _ _ (hCoeffMemNormLtOne j))
    ⟨1, by
      rw [one_mul, ← Ideal.Quotient.eq, RingHom.map_det, map_one]
      have : (Ideal.Quotient.mk (normLtOneIdeal B)).mapMatrix (jacobian n arg φ G c') = 1 := by
        ext j a
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacobian, Matrix.of_apply, G, map_add, map_sub, map_sum, map_mul,
          pderiv_C, map_zero, sub_zero]
        have z1 : ∀ x, Ideal.Quotient.mk (normLtOneIdeal B) (aeval (Sum.elim c' fun l => algebraMap κ B (φ l 0))
            (pderiv x (E' j))) = 0 := fun x => Ideal.Quotient.eq_zero_iff_mem.2 (aeval_mem_of_forall_coeff_mem _ _ _ (hdI j x))
        simp only [z1, pderiv_X, add_zero]
        by_cases hja : j = a
        · subst hja; simp
        · simp [hja, Matrix.one_apply, Pi.single_apply]
      rw [this, Matrix.det_one]⟩
  let zp : MvPolynomial (Fin P.m ⊕ Fin P.r) B := C ⟨z₀, hz₀⟩ + C ⟨lam, hlam⟩ * X (Sum.inl (e j₀))
  let F : (B →+* Ω) → Ω := fun π =>
    if h : ∃ y, P.IsSolutionAt π y then eval₂ π (Sum.elim h.choose (P.seriesValue π h.choose)) zp else 0
  have hF : ∀ π, IsAdmissible (normLtOneIdeal B) π → ∀ y, P.IsSolutionAt π y → F π = eval₂ π (Sum.elim y (P.seriesValue π y)) zp := by
    intro π hπ y hy
    have hex : ∃ y, P.IsSolutionAt π y := ⟨y, hy⟩
    have : hex.choose = y := (hsol B (normLtOneIdeal B) P π hπ).unique hex.choose_spec hy
    simp only [F, dif_pos hex, this]
  have hsolY : P.IsSolutionAt B.subtype (Y ∘ e.symm) := by
    rw [h4]
    have he : (Y ∘ e.symm) ∘ e = Y := by funext a; simp
    rw [he]
    refine ⟨fun j => ?_, fun a => by simpa using hY a⟩
    have hp : seriesValue n arg φ B.subtype Y = fun l => ∑' d : Fin (n l) →₀ ℕ, (φ l d : Ω) * ∏ i, Y (arg l i) ^ d i := by
      funext l; simp only [seriesValue, Subring.coe_subtype, hκ]
    rw [hp, ← hz j, ← hE' j, eval_map]
    simp [G, c']
  refine ⟨F, ⟨z₀, hz₀⟩, ⟨P, zp, ?_, hF⟩, ?_, ?_⟩
  · have : c' j₀ = 0 := Subtype.ext hj₀
    simp [zp, h1, this]
  · rw [hF _ (isAdmissible_subtype_normLtOneIdeal B hB) _ hsolY]; simp [zp]
  · have := hY j₀
    rw [hj₀, sub_zero] at this
    show ‖z₀ + lam * Y j₀ - z₀‖ < 1
    rw [add_sub_cancel_left, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hB _ hlam)) this

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
