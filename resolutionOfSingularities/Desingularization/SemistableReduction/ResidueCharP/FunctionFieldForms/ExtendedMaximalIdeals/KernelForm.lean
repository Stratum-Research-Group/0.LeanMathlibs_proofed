import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealDefinedOverForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_linearIndepOverLevelField_sum_eq (hS : IntegersSplitOverLevelIntegers.{u}) (L : FunctionFieldForm g K) {n : ℕ} (c : Fin n → g.Eb) (hc : ∀ p, g.vE (c p) ≤ 1)
    (u : Fin n → L.FormField) (x : K) (hx : x = ∑ p, algebraMap g.Eb K (c p) * L.incl (u p)) :
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (b : Fin (m + 1) → Fin n → L.FormField), (∀ j, g.vE (e j) ≤ 1) ∧
      LinearIndepOverLevelField L.toDiscreteSubfieldOver e ∧ (∀ j p, b j p ∈ L.integerImage) ∧ x = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ p, b j p * u p) := by
  obtain ⟨m, e, a, he0, heb, hind, haE, hca⟩ := hS kk g L.toDiscreteSubfieldOver n c hc
  choose a' ha' using fun i j => L.exists_inclusion_eq_algebraMap_of_mem_subfield (a i j) (haE i j).1
  refine ⟨m, e, fun j p => a' p j, heb, hind, fun j p => ⟨a p j, (haE p j).1, (haE p j).2, ha' p j⟩, ?_⟩
  rw [hx]
  exact sum_algebraMap_mul_inclusion_eq_of_eq_sum_mul L c a a' ha' e hca u

end

theorem kernelHasForm_of_integersSplit_of_linearIndep (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) : KernelHasForm.{u} := by
  intro kk _ g K K' _ _ _ _ L L' hE A A' φ hA hφ
  set T : Set K := {x | ∃ h : x ∈ A, φ ⟨x, h⟩ = 0} with hT
  ext x
  constructor
  · rintro ⟨hxA, hx0⟩
    obtain ⟨n, d, w, hd, hw, hx2⟩ := exists_sum_eq_of_mem_of_isIdealDefinedOverForm hA (isIdealDefinedOverForm_self L A) hxA
    obtain ⟨m, e, b, he, hind, hb, hxe⟩ := exists_linearIndepOverLevelField_sum_eq hS L d hd w x hx2
    set X : Fin (m + 1) → L.FormField := fun j => ∑ p, b j p * w p with hX
    have hXA : ∀ j, X j ∈ L.restrictSet (A : Set K) := fun j => sum_mul_mem_restrictSet L A (A : Set K) (isIdealDefinedOverForm_self L A) (b j) (hb j) w hw
    have key : (⟨x, hxA⟩ : A) = ∑ j, (⟨e j, he j⟩ : g.vE.integer) • (⟨L.incl (X j), hXA j⟩ : A) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def]
      rw [hxe]
      rfl
    choose Y hY using fun j => hφ ⟨X j, hXA j⟩
    have h1 := congrArg Subtype.val (show φ ⟨x, hxA⟩ = 0 from hx0)
    rw [key, map_sum] at h1
    simp only [map_smul] at h1
    simp only [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def, ZeroMemClass.coe_zero] at h1
    have hrel : ∑ j, algebraMap g.Eb K' (e j) * L'.incl (Y j) = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hY j]
      rfl
    have hind' : LinearIndepOverLevelField L'.toDiscreteSubfieldOver e := fun a ha => hind a (fun j => by rw [hE]; exact ha j)
    have hY0 := hL kk g K' L' (m + 1) e Y hind' hrel
    rw [hxe]
    refine sum_algebraMap_mul_inclusion_mem_span L A _ e he X fun j => ⟨hXA j, ?_⟩
    apply Subtype.ext
    have h2 := hY j
    rw [hY0 j, map_zero] at h2
    exact h2.symm
  · intro hx
    change x ∈ (Submodule.span A (L.incl '' L.restrictSet T) : Set K) at hx
    refine mem_of_mem_span_of_subset_closed A T _ ⟨A.zero_mem, ?_⟩ ?_ ?_ (by rintro _ ⟨y, hy, rfl⟩; exact hy) x hx
    · exact map_zero φ
    · rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩
      refine ⟨A.add_mem hx hy, ?_⟩
      have h : (⟨x + y, A.add_mem hx hy⟩ : A) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [h, map_add, hx0, hy0, add_zero]
    · rintro r hr x ⟨hx, hx0⟩
      refine ⟨A.mul_mem hr hx, ?_⟩
      have h : (⟨r * x, A.mul_mem hr hx⟩ : A) = ⟨r, hr⟩ * ⟨x, hx⟩ := rfl
      rw [h, map_mul, hx0, mul_zero]

theorem kernelHasForm : KernelHasForm.{u} := kernelHasForm_of_integersSplit_of_linearIndep integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField

end Desingularization.SemistableReduction.LevelIdeals
