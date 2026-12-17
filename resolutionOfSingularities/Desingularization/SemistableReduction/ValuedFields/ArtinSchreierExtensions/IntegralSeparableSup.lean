import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuedExtensionProperties
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.Henselization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem isSeparable_mono {E L : IntermediateField k Ω} (h : E ≤ L) {a : Ω} (ha : IsSeparable E a) :
    IsSeparable L a := by
  let _ : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ha.tower_top L

theorem isIntegral_mono {E L : IntermediateField k Ω} (h : E ≤ L) {a : Ω} (ha : IsIntegral E a) :
    IsIntegral L a := by
  let _ : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ha.tower_top

theorem isSeparable_sup_adjoin {E : IntermediateField k Ω} {s : Set Ω} (hs : ∀ a ∈ s, IsSeparable E a) :
    ∀ a ∈ E ⊔ adjoin k s, IsSeparable E a := by
  intro a ha
  have hle : E ⊔ adjoin k s ≤ (separableClosure E Ω).restrictScalars k := by
    refine sup_le (fun x hx => ?_) (adjoin_le_iff.2 fun x hx => ?_)
    · exact (mem_separableClosure_iff).2 (HenselizationClosure.isSeparable_of_mem E hx)
    · exact (mem_separableClosure_iff).2 (hs x hx)
  exact (mem_separableClosure_iff).1 (hle ha)

theorem isIntegral_sup {E L : IntermediateField k Ω} (hL : ∀ a ∈ L, IsIntegral E a) :
    ∀ a ∈ E ⊔ L, IsIntegral E a := by
  intro a ha
  have hle : E ⊔ L ≤ (algebraicClosure E Ω).restrictScalars k := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · exact (mem_algebraicClosure_iff').2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : E)))
    · exact (mem_algebraicClosure_iff').2 (hL x hx)
  exact (mem_algebraicClosure_iff').1 (hle ha)

variable {w : Valuation Ω ℝ≥0}

theorem valuation_root_le_one {G : Polynomial Ω} (hG : G.Monic) (hc : ∀ i, w (G.coeff i) ≤ 1) {θ : Ω}
    (hθ : G.eval θ = 0) : w θ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  set n := G.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h0
    have : G = 1 := Polynomial.eq_one_of_monic_natDegree_zero hG (hn.symm.trans h0)
    rw [this, eval_one] at hθ
    exact one_ne_zero hθ
  rw [eval_eq_sum_range, ← hn, Finset.sum_range_succ, hG.coeff_natDegree, one_mul] at hθ
  have h1 : θ ^ n = -∑ i ∈ Finset.range n, G.coeff i * θ ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hθ
  have h2 : w (∑ i ∈ Finset.range n, G.coeff i * θ ^ i) ≤ w θ ^ (n - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    calc w (G.coeff i) * w θ ^ i ≤ 1 * w θ ^ i := by gcongr; exact hc i
      _ = w θ ^ i := one_mul _
      _ ≤ w θ ^ (n - 1) := pow_le_pow_right₀ h.le (by omega)
  have h3 : w θ ^ (n - 1) < w θ ^ n := pow_lt_pow_right₀ h (by omega)
  have := congrArg w h1
  rw [Valuation.map_neg, map_pow] at this
  rw [this] at h3
  exact absurd h2 (not_le.2 h3)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction
