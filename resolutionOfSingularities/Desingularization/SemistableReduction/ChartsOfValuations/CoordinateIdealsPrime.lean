import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.CoordinateIdealPrimeFactor
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

theorem coordinateIdealsPrime_of_monicStandardPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hS : ChartHasMonicStandardPresentation k Ω w) : CoordinateIdealsPrime k Ω w := by
  intro K C J
  obtain ⟨hind, θ, G, hGm, hGi, hG0, hG1, hR⟩ := hS K C
  have hR1 : ∀ f ∈ C.R, w f ≤ 1 := by
    obtain ⟨B, ⟨-, hB1, -⟩, hRB⟩ := C.aff
    intro f hf
    have : f ∈ localizationSetAtCenter w B := by rw [← hRB]; exact hf
    obtain ⟨g, hg, h, -, h1, rfl⟩ := this
    rw [map_div₀, h1, div_one]; exact hB1 g hg
  have hG0' : CoordinateIdeal.evalCoords k C.coordinates θ G = 0 := by
    rw [CoordinateIdeal.evalCoords, coe_eval₂RingHom, ← eval_map]; exact hG0
  have hG1' : w (CoordinateIdeal.evalCoords k C.coordinates θ (derivative G)) = 1 := by
    rw [CoordinateIdeal.evalCoords, coe_eval₂RingHom, ← eval_map, ← derivative_map]; exact hG1
  let emb : Fin C.r ⊕ Fin C.c → C.CoordinateIndex := Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j))
  have hemb : Function.Injective emb := by
    rintro (a | a) (b | b) h <;> simp [emb] at h ⊢ <;> exact h
  have hxy : ∀ j, C.params j = C.coordinates (emb j) := by rintro (a | a) <;> rfl
  let e : J → C.CoordinateIndex := fun j => emb j.1
  have he : ∀ i, w (C.coordinates (e i)) < 1 := by
    rintro ⟨(a | a), _⟩
    · exact (C.x_mem a).2
    · exact (C.y_mem a).2
  have hR1' : ∀ f ∈ CoordinateIdeal.centerLocalization k w C.coordinates θ, w f ≤ 1 := fun f hf => hR1 f (hR ▸ hf)
  have key := CoordinateIdeal.memIdealSpan_coords_prime_and_not_mem e hind hGm hGi hG0' hG1' hR1' he
  have hz : (fun j : J => C.params j) = fun i => C.coordinates (e i) := funext fun j => hxy j
  rw [hz, hR]
  refine ⟨key.1, fun i hi => ?_⟩
  rw [hxy]
  refine key.2 _ ?_
  rintro ⟨j, hj⟩
  exact hi (hemb hj ▸ j.2)

end Desingularization.SemistableReduction.Charts
