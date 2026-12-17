import Foliation.AllRanks.Global.KummerCharts.KummerGroupActionOnChart
import Foliation.AllRanks.Global.FieldCriterion.FreeLocusTransport

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open KummerCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable def kummerGroupMulSemiringAction (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hAK : ∀ a ∈ A, a ∈ K) :
    MulSemiringAction (KummerGroup K G m h e) (kummerChart K A G m h e) where
  smul σ x := kummerChartAct K A G m h e hAK σ x
  one_smul x := Subtype.ext (kummerAct_one (x : E))
  mul_smul σ τ x := Subtype.ext (kummerAct_mul σ τ x.2.2)
  smul_zero σ := map_zero (kummerChartAct K A G m h e hAK σ)
  smul_add σ x y := map_add (kummerChartAct K A G m h e hAK σ) x y
  smul_one σ := map_one (kummerChartAct K A G m h e hAK σ)
  smul_mul σ x y := map_mul (kummerChartAct K A G m h e hAK σ) x y

theorem exists_kummerGroup_conj_of_comap_eq (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e)
    (Q₁ Q₂ : Ideal (kummerChart K A G m h e)) [hQ₁ : Q₁.IsPrime] [hQ₂ : Q₂.IsPrime]
    (h12 : Q₁.comap (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField)).toRingHom =
      Q₂.comap (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField)).toRingHom) :
    ∃ σ : KummerGroup K G m h e, ∀ x : kummerChart K A G m h e,
      x ∈ Q₁ ↔ kummerChartAct K A G m h e hD.mem_functionField σ x ∈ Q₂ := by
  classical
  haveI := hD.isAlgClosed_base; haveI := hD.charZero_base; haveI := hD.isAlgClosed_ambient
  have hG : ∀ i, G i ∈ K := fun i => (hD.frame_mem_ne_zero i).1
  have hh : ∀ a, h a ∈ K := fun a => (hD.equation_mem_ne_zero a).1
  haveI := kummerExtension_finiteDimensional K G m h e hG hh hD.rootDegree_pos hD.equationOrder_pos
  letI act := kummerGroupMulSemiringAction K A G m h e hD.mem_functionField
  set hle := le_kummerChart K A G m h e hD.mem_functionField
  letI : Algebra A (kummerChart K A G m h e) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : SMulCommClass (KummerGroup K G m h e) A (kummerChart K A G m h e) := ⟨fun σ a x => by
    apply Subtype.ext
    change kummerAct σ ((a : E) * (x : E)) = (a : E) * kummerAct σ (x : E)
    rw [kummerAct_map_mul σ (hle a.2).2 x.2.2, kummerAct_of_mem_base σ (hD.mem_functionField a a.2)]⟩
  haveI : Algebra.IsInvariant A (kummerChart K A G m h e) (KummerGroup K G m h e) := ⟨fun b hb => by
    have hinv := kummerChart_fixedPoints_eq K A piA G m h e hD
    have hbA : (b : E) ∈ (A : Set E) := by
      rw [← hinv]
      exact ⟨b.2, fun σ => congrArg Subtype.val (hb σ)⟩
    exact ⟨⟨b, hbA⟩, Subtype.ext rfl⟩⟩
  have hunder : Q₁.under A = Q₂.under A := h12
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A (kummerChart K A G m h e) (KummerGroup K G m h e)
    Q₁ Q₂ hunder
  refine ⟨σ, fun x => ?_⟩
  have hx : kummerChartAct K A G m h e hD.mem_functionField σ x = σ • x := rfl
  rw [hx, hσ, Ideal.pointwise_smul_eq_comap, Ideal.mem_comap]
  change x ∈ Q₁ ↔ (MulSemiringAction.toRingAut (KummerGroup K G m h e) (kummerChart K A G m h e) σ).symm (σ • x) ∈ Q₁
  rw [show (MulSemiringAction.toRingAut (KummerGroup K G m h e) (kummerChart K A G m h e) σ).symm (σ • x) = x from
    (MulSemiringAction.toRingAut (KummerGroup K G m h e) (kummerChart K A G m h e) σ).symm_apply_apply x]

end Foliation.AllRanks.Global.FieldCriterion
