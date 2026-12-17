import Foliation.Curves.GlobalStep.KummerChartStatements
import Foliation.Algebra.DerivationAlgebraicExtension

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Algebra Statement.CompleteModels GlobalStep

universe u

def integralClosureInExtension {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (L : Type u) [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] : Subalgebra k L where
  carrier := {x | IsIntegral A x}
  mul_mem' := fun ha hb => ha.mul hb
  add_mem' := fun ha hb => ha.add hb
  algebraMap_mem' := fun c => by
    have : algebraMap k L c = algebraMap A L (algebraMap k A c) := by
      rw [IsScalarTower.algebraMap_apply k K L]; rfl
    show IsIntegral A (algebraMap k L c)
    rw [this]; exact isIntegral_algebraMap

theorem coe_integralClosureInExtension {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K) (L : Type u) [Field L]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] : ((integralClosureInExtension A L : Subalgebra k L) : Set L) = {x | IsIntegral A x} :=
  rfl

theorem adjoin_preimage_eq_top {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] (S : Set Ω) :
    IntermediateField.adjoin K ((Subtype.val : IntermediateField.adjoin K S → Ω) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨x, hx, rfl⟩; exact IntermediateField.subset_adjoin K S hx
  · refine IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin K _ ?_
    exact ⟨⟨x, IntermediateField.subset_adjoin K S hx⟩, hx, rfl⟩

theorem kummerChartExists : KummerChartExists.{u} := by
  intro k K _ _ _ _ D X W V A hA hAV l hl m hm G hG r T hT0 hTE
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let Ω := AlgebraicClosure K
  choose g hg using IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω G) hm
  choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (T i)) hm
  let S : Set Ω := insert g (Set.range t)
  let E : IntermediateField K Ω := IntermediateField.adjoin K S
  have hSint : ∀ x ∈ S, IsIntegral K x := by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow hm (by rw [hg]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow hm (by rw [ht i]; exact isIntegral_algebraMap)
  have : Finite S := ((Set.finite_range t).insert g).to_subtype
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin hSint
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  let g' : E := ⟨g, IntermediateField.subset_adjoin K S (Set.mem_insert g _)⟩
  let t' : Fin r → E := fun i => ⟨t i, IntermediateField.subset_adjoin K S (Set.mem_insert_of_mem g ⟨i, rfl⟩)⟩
  have hg' : g' ^ m = algebraMap K E G := Subtype.ext (by simpa using hg)
  have ht' : ∀ i, t' i ^ m = algebraMap K E (T i) := fun i => Subtype.ext (by simpa using ht i)
  have hgen : IntermediateField.adjoin K (insert g' (Set.range t')) = ⊤ := by
    have e : insert g' (Set.range t') = (Subtype.val : E → Ω) ⁻¹' S := by
      ext x; constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Set.mem_insert g _
        · exact Set.mem_insert_of_mem g ⟨i, rfl⟩
      · rintro (h | ⟨i, h⟩)
        · left; exact Subtype.ext h
        · right; exact ⟨i, Subtype.ext h⟩
    rw [e]; exact adjoin_preimage_eq_top S
  let D₀ : Derivation k K E :=
    ((LinearMap.mulLeft K (g'⁻¹ * algebraMap K E l)).comp (Algebra.linearMap K E)).compDer D
  obtain ⟨δ, hδ⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := E) (M := E) D₀
  have hδeq : ∀ a : K, δ (algebraMap K E a) = g'⁻¹ * algebraMap K E (l * D a) := by
    intro a
    have := congrArg (fun d : Derivation k K E => d a) hδ
    simp only [Derivation.compAlgebraMap_apply] at this
    rw [this, map_mul, ← mul_assoc]
    rfl
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    { A := A, isChart := hA, spec_subset := hAV, l := l, isGeneratorAt := hl, m := m, m_pos := hm, G := G, isDeltaLocalEquation := hG, r := r, T := T,
      T_ne_zero := hT0, T_isUnit_off_nonGoodLocus := hTE, g := g', t := t', g_pow := hg', t_pow := ht', adjoin_eq_top := hgen, δ := δ,
      δ_eq := hδeq, A' := integralClosureInExtension A E, A'_eq := coe_integralClosureInExtension A E }, rfl, rfl, rfl, rfl, id, fun i => rfl⟩

end Foliation.Curves.GlobalStep
