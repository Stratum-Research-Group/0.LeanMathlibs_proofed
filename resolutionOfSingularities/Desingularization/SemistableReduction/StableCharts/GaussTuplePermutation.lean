import Desingularization.SemistableReduction.StableCharts.FiniteSolutionBounds
import Desingularization.SemistableReduction.StableCharts.AppendExponents
import Desingularization.SemistableReduction.StableCharts.GaussTupleRestriction
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem isGaussTuple_fieldRange_val {L : IntermediateField k Ω} {φ : L →ₐ[k] Ω} {M : ℕ} {b : Fin M → Ω} {ρ : Fin M → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) φ b ρ) : IsGaussTuple (normValuation Ω) φ.fieldRange.val b ρ := by
  set ψ : L ≃ₐ[k] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have hψ : ∀ x : φ.fieldRange, φ (ψ.symm x) = (x : Ω) := fun x => by
    have := congrArg Subtype.val (ψ.apply_symm_apply x)
    exact this
  have e : ((φ : L →+* Ω).comp ((ψ.symm : φ.fieldRange →ₐ[k] L) : φ.fieldRange →+* L)) =
      (φ.fieldRange.val : φ.fieldRange →+* Ω) := by
    ext x; exact hψ x
  refine ⟨hG.1, fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.map ((ψ.symm : φ.fieldRange →ₐ[k] L) : φ.fieldRange →+* L) p) d
  rw [coeff_map, eval₂_map, e] at h
  convert h using 3
  exact (hψ _).symm

def moveToLast (j : Fin N) : Fin N → Fin (N + 1) := fun i => if i = j then Fin.natAdd N 0 else Fin.castAdd 1 i

theorem moveToLast_injective (j : Fin N) : Function.Injective (moveToLast j) := by
  intro x y h
  unfold moveToLast at h
  by_cases hx : x = j <;> by_cases hy : y = j
  · rw [hx, hy]
  · rw [if_pos hx, if_neg hy] at h
    have := congrArg Fin.val h; simp at this; omega
  · rw [if_neg hx, if_pos hy] at h
    have := congrArg Fin.val h; simp at this; omega
  · rw [if_neg hx, if_neg hy] at h
    exact Fin.castAdd_injective _ _ h

theorem append_comp_moveToLast (j : Fin N) (c₀ : Ω) : Fin.append a ![c₀] ∘ moveToLast j = Function.update a j c₀ := by
  funext i
  simp only [Function.comp_apply, moveToLast, Function.update]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, dif_neg h, Fin.append_left]

theorem one_append_comp_moveToLast (j : Fin N) : Fin.append (1 : Fin N → ℝ≥0) (1 : Fin 1 → ℝ≥0) ∘ moveToLast j = 1 := by
  funext i
  simp only [Function.comp_apply, moveToLast]
  split_ifs <;> simp

theorem isGaussTuple_update (hG : IsGaussTuple (normValuation Ω) K.val a 1) (χ : adjoinTuple K a →ₐ[k] Ω) (hχ : ∀ x, ‖χ x‖ = ‖(x : Ω)‖)
    (hχa : ∀ i, χ ⟨a i, apply_mem_adjoinTuple K a i⟩ = a i) {L₂ : IntermediateField k Ω} (hL : χ.fieldRange ≤ L₂) {c₀ : Ω}
    (hc : IsGaussTuple (normValuation Ω) L₂.val ![c₀] 1) (j : Fin N) :
    IsGaussTuple (normValuation Ω) (χ.comp (inclusionAdjoin K a)) (Function.update a j c₀) 1 := by
  have h1 := isGaussTuple_comp_isometry (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) hG χ hχ
  simp only [hχa] at h1
  set E := (χ.comp (inclusionAdjoin K a)).fieldRange
  have h2 : IsGaussTuple (normValuation Ω) E.val a 1 := isGaussTuple_fieldRange_val h1
  have hE : E ⊔ adjoin k (Set.range a) ≤ L₂ := by
    refine sup_le ?_ ?_
    · intro y hy
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact hL (AlgHom.mem_fieldRange.2 ⟨inclusionAdjoin K a x, rfl⟩)
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hL (AlgHom.mem_fieldRange.2 ⟨⟨a i, apply_mem_adjoinTuple K a i⟩, hχa i⟩)
  have h3 : IsGaussTuple (normValuation Ω) (E ⊔ adjoin k (Set.range a)).val ![c₀] 1 := isGaussTuple_of_le hE hc
  have h4 := ProductChartPushforward.isGaussTuple_append h2 h3
  have h5 : IsGaussTuple (normValuation Ω) (χ.comp (inclusionAdjoin K a)) (Fin.append a ![c₀]) (Fin.append 1 1) :=
    isGaussTuple_of_map_mem (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩) h4
  have h6 := isGaussTuple_comp_injective h5 (moveToLast_injective j)
  rwa [append_comp_moveToLast, one_append_comp_moveToLast] at h6

theorem isGaussPoint_of_isGaussTuple (L : IntermediateField k Ω) {M : ℕ} {z : Fin M → Ω} (hG : IsGaussTuple (normValuation Ω) L.val z 1) :
    Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint L.val (Desingularization.restrict (normValuation Ω) L).integer) z := by
  have hn := (norm_eq_and_norm_coeff_le_of_isGaussTuple hG)
  refine ⟨fun i => (hn.1 i).le.trans (by simp), fun q d => ?_⟩
  have h := hn.2 (MvPolynomial.map (Desingularization.restrict (normValuation Ω) L).integer.subtype q) d
  rw [coeff_map, eval₂_map] at h
  have e1 : ‖∏ i, z i ^ d i‖ = 1 := by simp [norm_prod, norm_pow, hn.1]
  rw [e1, mul_one] at h
  exact h

theorem trdeg_sup_fieldRange_finite (hK : Algebra.EssFiniteType k K) {M : ℕ} (s : Fin M → Ω) (χ : adjoinTuple K a →ₐ[k] Ω) :
    Algebra.trdeg k ↥((adjoinTuple K a ⊔ adjoin k (Set.range s)) ⊔ χ.fieldRange) < Cardinal.aleph0 := by
  have h1 : K.FG := essFiniteType_iff.1 hK
  have h2 : (adjoinTuple K a).FG := fg_sup h1 (fg_adjoin_of_finite (Set.finite_range a))
  have : Algebra.EssFiniteType k (adjoinTuple K a) := essFiniteType_iff.2 h2
  let f : adjoinTuple K a →ₐ[k] χ.fieldRange :=
    χ.codRestrict χ.fieldRange.toSubalgebra (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
    exact ⟨x, Subtype.ext hx⟩
  have : Algebra.EssFiniteType k χ.fieldRange := Algebra.EssFiniteType.of_surjective f hf
  have h3 : χ.fieldRange.FG := essFiniteType_iff.1 this
  have h4 := fg_sup (fg_sup h2 (fg_adjoin_of_finite (Set.finite_range s))) h3
  have : Algebra.EssFiniteType k ↥((adjoinTuple K a ⊔ adjoin k (Set.range s)) ⊔ χ.fieldRange) :=
    essFiniteType_iff.2 h4
  exact trdeg_lt_aleph0 k _

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart.WordEvaluation
