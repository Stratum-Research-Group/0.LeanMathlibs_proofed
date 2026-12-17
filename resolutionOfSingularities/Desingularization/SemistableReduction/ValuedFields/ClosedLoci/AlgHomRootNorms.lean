import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.MatrixMapInverse
open scoped NNReal Topology
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FinitenessEstimates

theorem mem_of_roots_eq {H : Type u} [Field H] [IsAlgClosed H] (K : Subfield H) (x : H)
    (hx : IsSeparable K x) (hroot : ∀ y : H, aeval y (minpoly K x) = 0 → y = x) : x ∈ K := by
  classical
  have hint : IsIntegral K x := hx.isIntegral
  have hsplit : Splits ((minpoly K x).map (algebraMap K H)) := IsAlgClosed.splits _
  have hcard := card_rootSet_eq_natDegree (K := H) hx hsplit
  have hle : Fintype.card ((minpoly K x).rootSet H) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro a b
    have ha := a.2
    have hb := b.2
    rw [mem_rootSet] at ha hb
    exact Subtype.ext ((hroot _ ha.2).trans (hroot _ hb.2).symm)
  have hpos := minpoly.natDegree_pos hint
  have h1 : (minpoly K x).natDegree = 1 := by omega
  have hdeg : (minpoly K x).degree = 1 := by
    rw [degree_eq_natDegree (minpoly.ne_zero hint), h1]; rfl
  obtain ⟨k, hk⟩ := minpoly.mem_range_of_degree_eq_one K x hdeg
  rw [← hk]
  exact k.2

theorem norm_algHom_apply {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hnt : ∃ a ∈ K, a ≠ 0 ∧ ‖a‖ ≠ 1)
    (L : IntermediateField K H) [Algebra.IsAlgebraic K L] (φ : L →ₐ[K] H) (y : L) :
    ‖φ y‖ = ‖(y : H)‖ := by
  obtain ⟨a, haK, ha0, ha1⟩ := hnt
  let _ : NontriviallyNormedField K :=
    NontriviallyNormedField.ofNormNeOne ⟨⟨a, haK⟩, fun h => ha0 (congrArg Subtype.val h), ha1⟩
  have : CompleteSpace K := hK.completeSpace_coe
  let f₁ : AbsoluteValue L ℝ :=
    { toFun := fun y => ‖(y : H)‖
      map_mul' := fun x y => by simp
      nonneg' := fun x => norm_nonneg _
      eq_zero' := fun x => by simp
      add_le' := fun x y => by simpa using norm_add_le (x : H) (y : H) }
  let f₂ : AbsoluteValue L ℝ :=
    { toFun := fun y => ‖φ y‖
      map_mul' := fun x y => by simp
      nonneg' := fun x => norm_nonneg _
      eq_zero' := fun x => by simp
      add_le' := fun x y => by simpa using norm_add_le (φ x) (φ y) }
  have e₁ := spectralNorm_unique_field_norm_ext (f := f₁) (fun x => by
    show ‖((algebraMap K L x : L) : H)‖ = ‖x‖
    rfl) y
  have e₂ := spectralNorm_unique_field_norm_ext (f := f₂) (fun x => by
    show ‖φ (algebraMap K L x)‖ = ‖x‖
    rw [φ.commutes]; rfl) y
  exact e₂.trans e₁.symm

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FinitenessEstimates
