import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.IntegralPolynomialNorms

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem derivation_mapsTo_henselizationIn (K : IntermediateField k Ω) (hE2b : HenselizationInNormalForm K) (_h : IsStandardSetup K) : DerivationPreservesHenselizationIn K := by
  intro hK S hS1 hSn L θ hHL hθS
  have : IsUltrametricDist Ω := hK.2.1
  classical
  set H := henselizationIn k (S : Set Ω) with hHdef
  have hmemH : ∀ x, x ∈ H ↔ ∀ H' : Subalgebra k Ω, (S : Set Ω) ⊆ H' ∧ IsDominatedHenselianSubring H' → x ∈ H' := by
    intro x; rw [hHdef, henselizationIn, Algebra.mem_sInf]; exact Iff.rfl
  have hHle : ∀ H' : Subalgebra k Ω, (S : Set Ω) ⊆ H' ∧ IsDominatedHenselianSubring H' → ∀ x ∈ H, x ∈ H' :=
    fun H' hH' x hx => (hmemH x).mp hx H' hH'
  have hSH : ∀ x ∈ S, x ∈ H := fun x hx => (hmemH x).mpr fun H' hH' => hH'.1 hx
  have hinvH : ∀ x ∈ H, ‖x‖ = 1 → x⁻¹ ∈ H := fun x hx h1 =>
    (hmemH _).mpr fun H' hH' => hH'.2.1.2 x (hHle H' hH' x hx) h1
  have hrootH : ∀ (G : Polynomial Ω) (η : Ω), G.Monic → (∀ i, G.coeff i ∈ H) →
      ‖G.coeff 0‖ < 1 → ‖G.coeff 1‖ = 1 → G.IsRoot η → ‖η‖ < 1 → η ∈ H := by
    intro G η hGm hGc h0 h1 hη hηs
    rw [hmemH]; intro H' hH'
    have hc' : ∀ i, G.coeff i ∈ H' := fun i => hHle H' hH' _ (hGc i)
    obtain ⟨η', hη'H, hη'r, hη's⟩ := hH'.2.2 G hGm hc' h0 h1
    have hcle : ∀ i, ‖G.coeff i‖ ≤ 1 := fun i => hH'.2.1.1 _ (hc' i)
    rw [small_root_unique_of_norm_coeff_one_eq_one hcle h1 hη hη'r hηs hη's]; exact hη'H

  let θ' : Ω → Ω := fun x => if hx : x ∈ L then ((θ ⟨x, hx⟩ : L) : Ω) else 0
  have hθ' : ∀ x (hx : x ∈ L), θ' x = ((θ ⟨x, hx⟩ : L) : Ω) := fun x hx => dif_pos hx

  let T : Subalgebra k Ω :=
    { carrier := {x | x ∈ H ∧ θ' x ∈ H}
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨H.mul_mem hx hy, ?_⟩
        rw [hθ' _ (hHL (H.mul_mem hx hy))]
        have e : (⟨x * y, hHL (H.mul_mem hx hy)⟩ : L) = ⟨x, hHL hx⟩ * ⟨y, hHL hy⟩ := rfl
        rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, IntermediateField.coe_add,
          IntermediateField.coe_mul, IntermediateField.coe_mul, ← hθ' x (hHL hx),
          ← hθ' y (hHL hy)]
        exact H.add_mem (H.mul_mem hx hy') (H.mul_mem hy hx')
      add_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨H.add_mem hx hy, ?_⟩
        rw [hθ' _ (hHL (H.add_mem hx hy))]
        have e : (⟨x + y, hHL (H.add_mem hx hy)⟩ : L) = ⟨x, hHL hx⟩ + ⟨y, hHL hy⟩ := rfl
        rw [e, _root_.map_add, IntermediateField.coe_add, ← hθ' x (hHL hx), ← hθ' y (hHL hy)]
        exact H.add_mem hx' hy'
      algebraMap_mem' := fun c => by
        refine ⟨H.algebraMap_mem c, ?_⟩
        rw [hθ' _ (hHL (H.algebraMap_mem c))]
        have e : (⟨algebraMap k Ω c, hHL (H.algebraMap_mem c)⟩ : L) = algebraMap k L c := rfl
        rw [e, Derivation.map_algebraMap]
        exact H.zero_mem }
  have hmemT : ∀ x, x ∈ T ↔ x ∈ H ∧ θ' x ∈ H := fun x => Iff.rfl
  have hST : ∀ x ∈ S, x ∈ T := fun x hx =>
    ⟨hSH x hx, by rw [hθ' x (hHL (hSH x hx))]; exact hθS ⟨x, _⟩ hx⟩
  have hinvT : ∀ x ∈ T, ‖x‖ = 1 → x⁻¹ ∈ T := by
    rintro x ⟨hx, hx'⟩ h1
    have hxi := hinvH x hx h1
    refine ⟨hxi, ?_⟩
    rw [hθ' _ (hHL hxi)]
    have e : (⟨x⁻¹, hHL hxi⟩ : L) = (⟨x, hHL hx⟩ : L)⁻¹ := rfl
    rw [e, Derivation.leibniz_inv, smul_eq_mul, IntermediateField.coe_mul,
      IntermediateField.coe_neg, IntermediateField.coe_pow, IntermediateField.coe_inv,
      ← hθ' x (hHL hx)]
    exact H.mul_mem (H.neg_mem (H.pow_mem hxi 2)) hx'
  have hquotT : ∀ y, (∃ a ∈ S, ∃ s ∈ S, ‖s‖ = 1 ∧ y = a / s) → y ∈ T := by
    rintro y ⟨a, ha, s, hs, hs1, rfl⟩
    rw [div_eq_mul_inv]; exact T.mul_mem (hST a ha) (hinvT s (hST s hs) hs1)
  have hnormq : ∀ y, (∃ a ∈ S, ∃ s ∈ S, ‖s‖ = 1 ∧ y = a / s) → ‖y‖ ≤ 1 := by
    rintro y ⟨a, ha, s, hs, hs1, rfl⟩; rw [norm_div, hs1, div_one]; exact hS1 a ha

  intro s hs
  obtain ⟨P, Q, G, η, hcoef, hGm, hG0, hG1, hηr, hηs, hQ1, hPQ⟩ := hE2b hK S hS1 hSn _ hs
  have hPT : ∀ i, P.coeff i ∈ T := fun i => hquotT _ (hcoef i).1
  have hQT : ∀ i, Q.coeff i ∈ T := fun i => hquotT _ (hcoef i).2.1
  have hGT : ∀ i, G.coeff i ∈ T := fun i => hquotT _ (hcoef i).2.2
  have hGc1 : ∀ i, ‖G.coeff i‖ ≤ 1 := fun i => hnormq _ (hcoef i).2.2
  have hηH : η ∈ H := hrootH G η hGm (fun i => (hGT i).1) hG0 hG1 hηr hηs
  have hηL : η ∈ L := hHL hηH

  let HL : Subalgebra k L := H.comap L.val
  have hmemHL : ∀ x : L, x ∈ HL ↔ (x : Ω) ∈ H := fun x => Iff.rfl
  have hGl : G ∈ lifts (algebraMap L Ω) := by
    rw [lifts_iff_coeff_lifts]; intro i; exact ⟨⟨_, hHL (hGT i).1⟩, rfl⟩
  obtain ⟨GLf, hGLf⟩ := (mem_lifts _).mp hGl
  have hcoe : ∀ (p : Polynomial L) (y : L),
      ((p.eval y : L) : Ω) = (p.map (algebraMap L Ω)).eval (y : Ω) := by
    intro p y; rw [eval_map]; exact (eval₂_at_apply (algebraMap L Ω) y).symm
  have hGLfc : ∀ i, ((GLf.coeff i : L) : Ω) = G.coeff i := by
    intro i; rw [← hGLf, coeff_map]; rfl
  have hGLη : GLf.eval ⟨η, hηL⟩ = 0 := by
    apply Subtype.ext
    rw [hcoe, hGLf]; exact hηr
  have hd : ((GLf.derivative.eval ⟨η, hηL⟩ : L) : Ω) = G.derivative.eval η := by
    rw [hcoe, ← derivative_map, hGLf]
  have hd1 : ‖G.derivative.eval η‖ = 1 := norm_derivative_eval_eq_one_of_norm_coeff_one hGc1 hG1 hηs
  have hdH : G.derivative.eval η ∈ H := by
    apply eval_mem_subalgebra_of_coeff_mem H _ _ hηH
    intro i; rw [coeff_derivative]
    exact H.mul_mem (hGT _).1 (by exact_mod_cast H.natCast_mem (i + 1))
  have hdiH : (GLf.derivative.eval ⟨η, hηL⟩)⁻¹ ∈ HL := by
    rw [hmemHL, IntermediateField.coe_inv, hd]; exact hinvH _ hdH hd1
  have hd0 : GLf.derivative.eval ⟨η, hηL⟩ ≠ 0 := by
    intro h0
    have : ((GLf.derivative.eval ⟨η, hηL⟩ : L) : Ω) = 0 := by rw [h0]; rfl
    rw [hd] at this; rw [this, norm_zero] at hd1; exact zero_ne_one hd1
  have hsumH : (GLf.sum fun i c => θ c * (⟨η, hηL⟩ : L) ^ i) ∈ HL := by
    rw [Polynomial.sum_def]
    refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · rw [hmemHL]
      have e : GLf.coeff i = ⟨G.coeff i, hHL (hGT i).1⟩ := Subtype.ext (hGLfc i)
      rw [e, ← hθ']
      exact (hGT i).2
    · exact hηH
  have hder := derivation_polynomial_eval θ GLf ⟨η, hηL⟩
  rw [hGLη, _root_.map_zero] at hder
  have hθη : θ ⟨η, hηL⟩ = -(GLf.sum fun i c => θ c * (⟨η, hηL⟩ : L) ^ i) *
      (GLf.derivative.eval ⟨η, hηL⟩)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hd0]
    linear_combination -hder
  have hηT : η ∈ T := by
    refine ⟨hηH, ?_⟩
    rw [hθ' η hηL, ← hmemHL, hθη]
    exact HL.mul_mem (HL.neg_mem hsumH) hdiH

  have hPη : P.eval η ∈ T := eval_mem_subalgebra_of_coeff_mem T P hPT hηT
  have hQη : Q.eval η ∈ T := eval_mem_subalgebra_of_coeff_mem T Q hQT hηT
  have hsT : (s : Ω) ∈ T := by
    rw [hPQ, div_eq_mul_inv]; exact T.mul_mem hPη (hinvT _ hQη hQ1)
  have := ((hmemT _).mp hsT).2
  rwa [hθ' _ s.2] at this

end Foliation.Curves.Local.Derivations
