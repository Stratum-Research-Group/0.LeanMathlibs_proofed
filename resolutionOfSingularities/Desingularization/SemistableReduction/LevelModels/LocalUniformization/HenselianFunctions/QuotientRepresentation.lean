import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RadiusHypotheses
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have := IsUltrametricDist.norm_add_le_max x (-y)
  rwa [norm_neg, ← sub_eq_add_neg] at this

theorem norm_eq_of_norm_sub_lt {b b' : Ω} (h : ‖b' - b‖ < ‖b‖) : ‖b'‖ = ‖b‖ := by
  have h1 : ‖b'‖ ≤ max ‖b' - b‖ ‖b‖ := by
    have := IsUltrametricDist.norm_add_le_max (b' - b) b
    rwa [sub_add_cancel] at this
  have h2 : ‖b‖ ≤ max ‖b' - b‖ ‖b'‖ := by
    have := IsUltrametricDist.norm_add_le_max (-(b' - b)) b'
    rwa [norm_neg, neg_sub, sub_add_cancel] at this
  rcases le_total ‖b' - b‖ ‖b‖ with hle | hle
  · rw [max_eq_right hle] at h1
    rcases le_total ‖b' - b‖ ‖b'‖ with hle' | hle'
    · rw [max_eq_right hle'] at h2
      exact le_antisymm h1 h2
    · rw [max_eq_left hle'] at h2
      linarith
  · linarith

theorem norm_div_sub_div_lt_norm_div {a a' b b' : Ω} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : ‖a' - a‖ < ‖a‖) (hb' : ‖b' - b‖ < ‖b‖) :
    ‖a' / b' - a / b‖ < ‖a / b‖ := by
  have nb := norm_eq_of_norm_sub_lt hb'
  have hb'0 : b' ≠ 0 := by
    intro h
    rw [h, norm_zero] at nb
    exact hb (norm_eq_zero.1 nb.symm)
  have e : a' / b' - a / b = ((a' - a) * b - a * (b' - b)) / (b * b') := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, nb, norm_div]
  have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnum : ‖(a' - a) * b - a * (b' - b)‖ < ‖a‖ * ‖b‖ := by
    refine lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact mul_lt_mul_of_pos_right ha' hbpos
    · rw [norm_mul]
      exact mul_lt_mul_of_pos_left hb' hapos
  rw [div_lt_div_iff₀ (mul_pos hbpos hbpos) hbpos]
  calc ‖(a' - a) * b - a * (b' - b)‖ * ‖b‖ < ‖a‖ * ‖b‖ * ‖b‖ :=
        mul_lt_mul_of_pos_right hnum hbpos
    _ = ‖a‖ * (‖b‖ * ‖b‖) := by ring

def MemSubalgebra (A : FormalFlow L) (f : L) : Prop := (f : Ω) ∈ A.Sg

theorem exists_memSubalgebra_eq_div (A : FormalFlow L) (f : L) : ∃ p q : L, MemSubalgebra A p ∧ MemSubalgebra A q ∧ q ≠ 0 ∧ f = p / q := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  obtain ⟨g, hg, h, hh, hf⟩ := (hB.2.2 (f : Ω)).1 f.2
  have hBL : ∀ y ∈ B, y ∈ L := fun y hy => (hB.2.2 y).2 ⟨y, hy, 1, one_mem _, (div_one y).symm⟩
  have hBS : ∀ y ∈ B, y ∈ A.Sg := fun y hy => by
    have : y ∈ (A.Sg : Set Ω) := by
      rw [hS]
      exact ⟨y, hy, 1, one_mem _, map_one _, (div_one y).symm⟩
    exact this
  by_cases h0 : h = 0
  · refine ⟨0, 1, ?_, ?_, one_ne_zero, ?_⟩
    · show ((0 : L) : Ω) ∈ A.Sg
      rw [ZeroMemClass.coe_zero]
      exact zero_mem _
    · show ((1 : L) : Ω) ∈ A.Sg
      rw [OneMemClass.coe_one]
      exact one_mem _
    · apply Subtype.ext
      rw [hf, h0, div_zero]
      simp
  · refine ⟨⟨g, hBL g hg⟩, ⟨h, hBL h hh⟩, hBS g hg, hBS h hh,
      fun e => h0 (congrArg Subtype.val e), ?_⟩
    apply Subtype.ext
    rw [hf]
    simp

theorem memSubalgebra_mul {A : FormalFlow L} {p q : L} (hp : MemSubalgebra A p) (hq : MemSubalgebra A q) : MemSubalgebra A (p * q) := by
  unfold MemSubalgebra at *
  rw [MulMemClass.coe_mul]
  exact mul_mem hp hq

theorem memSubalgebra_add {A : FormalFlow L} {p q : L} (hp : MemSubalgebra A p) (hq : MemSubalgebra A q) : MemSubalgebra A (p + q) := by
  unfold MemSubalgebra at *
  rw [AddMemClass.coe_add]
  exact add_mem hp hq

theorem memSubalgebra_algebraMap (A : FormalFlow L) (c : k) (hc : ‖algebraMap k Ω c‖ ≤ 1) : MemSubalgebra A (algebraMap k L c) := by
  unfold MemSubalgebra
  rw [IntermediateField.coe_algebraMap_apply]
  exact Subalgebra.algebraMap_mem A.Sg (⟨c, by
    show ‖algebraMap k Ω c‖₊ ≤ 1
    exact_mod_cast hc⟩ : groundValuationRing k (normValuation Ω))

noncomputable def reprNum (A : FormalFlow L) (f : L) : L := (exists_memSubalgebra_eq_div A f).choose
noncomputable def reprDen (A : FormalFlow L) (f : L) : L := (exists_memSubalgebra_eq_div A f).choose_spec.choose
theorem reprNum_reprDen_spec (A : FormalFlow L) (f : L) :
    MemSubalgebra A (reprNum A f) ∧ MemSubalgebra A (reprDen A f) ∧ reprDen A f ≠ 0 ∧ f = reprNum A f / reprDen A f :=
  (exists_memSubalgebra_eq_div A f).choose_spec.choose_spec

noncomputable def extendFun (A : FormalFlow L) (P : L →ₐ[k] Ω) (x : Ω) (f : L) : Ω :=
  seriesSum A P x (reprNum A f) / seriesSum A P x (reprDen A f)

variable {A : FormalFlow L} {z' : L} [CompleteSpace Ω]

theorem coe_ne_zero {f : L} (h : f ≠ 0) : (f : Ω) ≠ 0 := fun h0 => h (Subtype.ext h0)

theorem extendFun_eq_div (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f p q : L} (hp : MemSubalgebra A p) (hq : MemSubalgebra A q) (hq0 : q ≠ 0) (hf : f = p / q) :
    extendFun A P x f = seriesSum A P x p / seriesSum A P x q := by
  obtain ⟨hp', hq', hq0', hf'⟩ := reprNum_reprDen_spec A f
  set p' := reprNum A f
  set q' := reprDen A f
  have e1 : p * q' = p' * q := by
    rw [hf] at hf'
    field_simp at hf'
    linear_combination hf'
  have m1 := (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2
  have m2 := (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp') (termsTendstoZero_of_mem_axisRing H hP hx hq)).2
  have n1 := seriesSum_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq) (coe_ne_zero hq0)
  have n2 := seriesSum_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq') (coe_ne_zero hq0')
  unfold extendFun
  rw [div_eq_div_iff n2 n1, ← m2, ← m1, e1]

end LiftedCoordinateAction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
