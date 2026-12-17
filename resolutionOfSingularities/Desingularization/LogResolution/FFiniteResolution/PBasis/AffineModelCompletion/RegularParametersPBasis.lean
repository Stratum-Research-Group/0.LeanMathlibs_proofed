import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.FrobeniusFiniteOfPBasis
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

theorem regularParams_isPBasis_of_approx_sq {p : ℕ} [Fact p.Prime] (hK2 : IsPBasisRegularParamsAppendResidueLift.{u} p) {Ω : Type u} [Field Ω] [CharP Ω p]
    (w : Valuation Ω NNReal) {κ : Subfield Ω} (S : Subalgebra κ Ω) {r c e : ℕ} (x : Fin r → S) (y : Fin c → S)
    (W : Fin e → S) [hS : IsRegularLocalRing S] (hdim : ringKrullDim S = (r + c : ℕ))
    (hspan : Ideal.span (Set.range (Fin.append x y)) = maximalIdeal S)
    (hmax : ∀ s : S, s ∈ maximalIdeal S ↔ w (s : Ω) < 1) (hWres : IsPBasis p (residue S ∘ W))
    (hb : IsPBasis p (Fin.append (Fin.append x y) W)) (ζ : Ω) (hζ : ζ ∈ S) (hζ1 : w ζ < 1)
    (x₀ : Fin r → S) (y₀ : Fin c → S) (W₀ : Fin e → S)
    (hx₀ : ∀ i, ∃ z ∈ S, ((x₀ i : S) : Ω) = ((x i : S) : Ω) + ζ ^ 2 * z)
    (hy₀ : ∀ i, ∃ z ∈ S, ((y₀ i : S) : Ω) = ((y i : S) : Ω) + ζ ^ 2 * z)
    (hW₀ : ∀ l, w (((W₀ l : S) : Ω) - ((W l : S) : Ω)) < 1) :
    Ideal.span (Set.range (Fin.append x₀ y₀)) = maximalIdeal S ∧ IsPBasis p (residue S ∘ W₀) ∧
      IsPBasis p (Fin.append (Fin.append x₀ y₀) W₀) := by
  have hζm : (⟨ζ, hζ⟩ : S) ∈ maximalIdeal S := (hmax _).2 hζ1
  have hsq : ∀ (a b : S) (z : Ω) (hz : z ∈ S), (a : Ω) = (b : Ω) + ζ ^ 2 * z →
      a - b ∈ maximalIdeal S ^ 2 := by
    intro a b z hz hab
    have : a - b = (⟨ζ, hζ⟩ * ⟨ζ, hζ⟩) * ⟨z, hz⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hab]
      ring
    rw [this, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hζm hζm)
  have hspan0 : Ideal.span (Set.range (Fin.append x₀ y₀)) = maximalIdeal S := by
    apply span_eq_maximalIdeal_of_sub_mem_sq (Fin.append x y) (Fin.append x₀ y₀) hspan
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      obtain ⟨z, hz, h⟩ := hx₀ i
      exact hsq _ _ z hz h
    · simp only [Fin.append_right]
      obtain ⟨z, hz, h⟩ := hy₀ j
      exact hsq _ _ z hz h
  have hres : residue S ∘ W₀ = residue S ∘ W := by
    funext l
    simp only [Function.comp_apply]
    apply Ideal.Quotient.eq.2
    rw [hmax]
    exact hW₀ l
  have hres0 : IsPBasis p (residue S ∘ W₀) := hres ▸ hWres
  haveI : CharP S p := RingHom.charP (S.val : S →+* Ω) Subtype.val_injective p
  exact ⟨hspan0, hres0, hK2 S hS (isFrobeniusFinite_of_isPBasis _ hb) (r + c) e (Fin.append x₀ y₀) W₀ hspan0 hdim hres0⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
