import Foliation.AllRanks.Global.KummerCharts.KummerGroupConjugatesDerivations
import Foliation.AllRanks.Global.KummerCharts.KummerChartComparison

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section B7

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_fractionFieldIn_kummerChart_iff (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e) (x : E) :
    x ∈ InvariantIdeals.fractionFieldIn (kummerChart K A G m h e) ↔ x ∈ kummerField K G m h e := by
  constructor
  · intro hx
    have hle : InvariantIdeals.fractionFieldIn (kummerChart K A G m h e) ≤ kummerField K G m h e := by
      unfold InvariantIdeals.fractionFieldIn
      rw [IntermediateField.adjoin_le_iff]
      intro y hy; exact hy.2
    exact hle hx
  · intro hx
    obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_kummerChart_div_eq K A piA G m h e hD x hx
    exact div_mem (IntermediateField.subset_adjoin k _ ha) (IntermediateField.subset_adjoin k _ hb)

noncomputable def kumGroupAlgEquivOfMemIff {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) (F' : IntermediateField k E)
    (hF' : ∀ x, x ∈ F' ↔ x ∈ kummerField K G m h e) : F' ≃ₐ[k] F' where
  toFun x := ⟨kummerAct σ x, (hF' _).2 (kummerAct_mem_kummerExtension σ ((hF' x).1 x.2))⟩
  invFun x := ⟨kummerAct σ⁻¹ x, (hF' _).2 (kummerAct_mem_kummerExtension σ⁻¹ ((hF' x).1 x.2))⟩
  left_inv x := Subtype.ext (by
    show kummerAct σ⁻¹ (kummerAct σ (x : E)) = x
    rw [← kummerAct_mul σ⁻¹ σ ((hF' x).1 x.2), inv_mul_cancel, kummerAct_one])
  right_inv x := Subtype.ext (by
    show kummerAct σ (kummerAct σ⁻¹ (x : E)) = x
    rw [← kummerAct_mul σ σ⁻¹ ((hF' x).1 x.2), mul_inv_cancel, kummerAct_one])
  map_mul' x y := Subtype.ext (kummerAct_map_mul σ ((hF' x).1 x.2) ((hF' y).1 y.2))
  map_add' x y := Subtype.ext (kummerAct_map_add σ ((hF' x).1 x.2) ((hF' y).1 y.2))
  commutes' c := Subtype.ext (by
    show kummerAct σ (algebraMap k E c) = algebraMap k E c
    exact kummerAct_of_mem_base σ (K.algebraMap_mem c))

theorem kummerGroupActsOnLogDerivationsAndCentredValuations (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (A : Subalgebra k E)
    (P : Set E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) :
    KummerGroupActsOnLogDerivationsAndCentredValuations K F A P G m h e := by
  intro hD hPA σ
  refine ⟨fun θ hθ => ?_, fun μ hμ => ?_⟩
  · rw [mem_tsharp_kummerChart_iff K F A P hPA hD.mem_functionField G m h e] at hθ
    obtain ⟨θ', hθ'1, hθ'2, hθ'3⟩ := exists_kummerAct_conj_derivation_kummerChart K F A (InvariantIdeals.boundaryIdeal A P) G m h e hD σ θ hθ.1 hθ.2
    refine ⟨θ', ?_, hθ'3⟩
    rw [mem_tsharp_kummerChart_iff K F A P hPA hD.mem_functionField G m h e]
    exact ⟨hθ'1, hθ'2⟩
  · have hF' := mem_fractionFieldIn_kummerChart_iff K A (InvariantIdeals.boundaryIdeal A P) G m h e hD
    let τ := kumGroupAlgEquivOfMemIff σ (InvariantIdeals.fractionFieldIn (kummerChart K A G m h e)) hF'
    obtain ⟨hdiv, hO, hM⟩ := hμ
    refine ⟨μ.comap (τ.symm : InvariantIdeals.fractionFieldIn (kummerChart K A G m h e) →+* InvariantIdeals.fractionFieldIn (kummerChart K A G m h e)), ⟨isDivisorial_comap τ μ hdiv, fun x hx => ?_, fun x hx => ?_⟩,
      fun x y hxy => ?_⟩
    · have hxσ := kummerAct_mem_kummerChart K A G m h e hD.mem_functionField σ⁻¹ hx
      obtain ⟨h1, h2⟩ := hO _ hxσ
      refine ⟨IntermediateField.subset_adjoin k _ hx, ?_⟩
      rw [addValuation_comap_apply]
      exact h2
    · have hxK : x ∈ K := hD.mem_functionField x (hPA hx)
      obtain ⟨h1, h2⟩ := hM x hx
      refine ⟨h1, ?_⟩
      rw [addValuation_comap_apply]
      have : (τ.symm : InvariantIdeals.fractionFieldIn (kummerChart K A G m h e) →+* InvariantIdeals.fractionFieldIn (kummerChart K A G m h e)) ⟨x, h1⟩ = ⟨x, h1⟩ := Subtype.ext (kummerAct_of_mem_base σ⁻¹ hxK)
      rw [this]; exact h2
    · rw [addValuation_comap_apply]
      have : (τ.symm : InvariantIdeals.fractionFieldIn (kummerChart K A G m h e) →+* InvariantIdeals.fractionFieldIn (kummerChart K A G m h e)) y = x := by
        have hy : y = τ x := Subtype.ext hxy
        rw [hy]
        exact τ.symm_apply_apply x
      rw [this]

end B7

end Foliation.AllRanks.Global.KummerCharts
