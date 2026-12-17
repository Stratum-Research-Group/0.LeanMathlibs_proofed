import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormEqBaseChange
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem forAllLargeForms_mem_fieldRange_embedding (hn : Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)) (x : K) : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => x ∈ L.incl.fieldRange := by
  obtain ⟨L', -, y, hy⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g K).2.1 hn.some x
  exact ⟨L', fun L hL => hL.2 (RingHom.mem_fieldRange.2 ⟨y, hy⟩)⟩

theorem derivation_algebraMap_mul (D : Derivation g.Eb K K) (c : g.Eb) (z : K) : D (algebraMap g.Eb K c * z) = algebraMap g.Eb K c * D z := by
  rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]

theorem forAllLargeForms_exists_derivation_restrict (hn : Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)) (D : Derivation g.Eb K K) :
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => ∃ D' : Derivation kk L.formField L.formField, ∀ x, L.incl (D' x) = D (L.incl x) := by
  classical
  have hd := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g K).1
  set L0 := hn.some with hL0
  obtain ⟨s, hs⟩ := L0.fg
  have h1 : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => ∀ x ∈ (s : Set L0.formField), D (L0.incl x) ∈ L.incl.fieldRange :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.forall_mem_of_finite hn hd s.finite_toSet fun x _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forAllLargeForms_mem_fieldRange_embedding hn _
  obtain ⟨L1, hL1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hd (⟨L0, fun L h => h⟩ : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => L0 ≤ L) h1
  refine ⟨L1, fun L hL => ?_⟩
  obtain ⟨h0L, hsL⟩ := hL1 L hL
  have hin : ∀ y : L0.formField, L0.incl y ∈ L.incl.fieldRange := fun y => h0L.2 (RingHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have c1 : ∀ y : L0.formField, D (L0.incl y) ∈ L.incl.fieldRange := by
    intro y
    have hy : y ∈ IntermediateField.adjoin kk (s : Set L0.formField) := hs ▸ IntermediateField.mem_top
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx => exact hsL x hx
    | algebraMap c => rw [L0.compat, D.map_algebraMap]; exact zero_mem _
    | add x y _ _ a b => rw [map_add, map_add]; exact add_mem a b
    | inv x _ a =>
      rw [map_inv₀, Derivation.leibniz_inv, smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem (inv_mem (hin x)) 2)) a
    | mul x y _ _ a b =>
      rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hin x) b) (mul_mem (hin y) a)
  have c2 : ∀ y : L.formField, ∃ z : L.formField, L.incl z = D (L.incl y) := by
    intro y
    obtain ⟨n, c, f, hc, he⟩ := Desingularization.SemistableReduction.LevelSubrings.form_eq_baseChange_of_le.{u} kk g K L0 L h0L y
    have : D (L.incl y) ∈ L.incl.fieldRange := by
      rw [he, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.derivation_algebraMap_mul]
      obtain ⟨w, hw⟩ := L.base (c i) (hc i)
      exact mul_mem (RingHom.mem_fieldRange.2 ⟨w, hw⟩) (c1 (f i))
    exact RingHom.mem_fieldRange.1 this
  choose F hF using c2
  have inj := L.incl.injective
  let H : L.formField →ₗ[kk] L.formField :=
    { toFun := F
      map_add' := fun a b => inj (by rw [hF, map_add, map_add, map_add, hF, hF])
      map_smul' := fun c a => inj (by
        rw [hF, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, L.incl.map_mul, L.incl.map_mul, L.compat, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.derivation_algebraMap_mul, hF]) }
  refine ⟨Derivation.mk' H fun a b => inj ?_, fun x => hF x⟩
  show L.incl (F (a * b)) = L.incl (a • F b + b • F a)
  rw [hF, map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hF, hF]

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
