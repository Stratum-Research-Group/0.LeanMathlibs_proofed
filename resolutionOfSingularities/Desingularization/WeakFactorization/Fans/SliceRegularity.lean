import Desingularization.WeakFactorization.Fans.CobordismSlice.Pieces
import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans.CobordismSlice

theorem slice_isRegularFan : SliceIsRegularFan := by
  intro m Δ₀ Δ Δ' S F hΔ _hΔ' hc hF hn a hw
  refine ⟨sliceFan hc hF hn hw, rfl, sliceFan_refines hΔ hc hF hn hw, sliceFunction S F a, ?_⟩
  intro σ₀ hσ₀ σ hσ hsub hcard
  obtain ⟨σt, hσt, hi, htop, rfl⟩ := mem_sliceCones.1 hσ
  rw [cone_primitiveImage hi] at hsub
  rw [card_primitiveImage hi] at hcard
  obtain ⟨L, hL⟩ := sliceFunction_le_on_piece hΔ hc hF hw hσ₀ hσt hi htop hsub hcard
  refine ⟨L, fun x hx => ?_⟩
  rw [cone_primitiveImage hi]
  exact hL x hx

end Desingularization.WeakFactorization.Fans
