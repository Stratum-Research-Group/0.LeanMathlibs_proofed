import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IdealFormOfSpecialFiberCosupport
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HasFormMonotone
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace IdealSheafExtension
open Desingularization.SemistableReduction.LevelIdeals.LevelIdeal

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_le_forall_mem_range_inclusion (hdir : FieldFormsDirected.{u}) (L₀ : FunctionFieldForm g K) (s : Finset K) :
    ∃ L : FunctionFieldForm g K, L₀ ≤ L ∧ ∀ x ∈ s, ∃ y : L.FormField, L.incl y = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L₀, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, y, hy⟩ := (hdir kk g K).2.1 L₁ a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨y, hy⟩
    · obtain ⟨y₁, hy₁⟩ := h1 x hx
      have : x ∈ L₂.incl.fieldRange := h12.2 (RingHom.mem_fieldRange.mpr ⟨y₁, hy₁⟩)
      exact RingHom.mem_fieldRange.mp this

theorem exists_le_isChartDefinedOverForm_and_inclusion_eq (hdir : FieldFormsDirected.{u}) (h1 : AdjoinHasForm.{u}) (L₀ : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (x : K) :
    ∃ L : FunctionFieldForm g K, L₀ ≤ L ∧ IsChartDefinedOverForm L A ∧ ∃ y : L.FormField, L.incl y = x := by
  classical
  obtain ⟨s, hs⟩ := hA
  obtain ⟨L, h0, h⟩ := exists_le_forall_mem_range_inclusion hdir L₀ (insert x s)
  refine ⟨L, h0, ?_, h x (Finset.mem_insert_self x s)⟩
  have hsub : (s : Set K) ⊆ L.incl '' Set.univ := by
    intro z hz
    obtain ⟨y, hy⟩ := h z (Finset.mem_insert_of_mem hz)
    exact ⟨y, trivial, hy⟩
  obtain ⟨s', -, hs'⟩ := Finset.subset_set_image_iff.mp hsub
  have h1' := (h1 kk g K L s').1
  rw [← Finset.coe_image, hs', hs] at h1'
  exact h1'

theorem exists_le_forall_isChartDefinedOverForm (hdir : FieldFormsDirected.{u}) (h1 : AdjoinHasForm.{u}) (L₁ : FunctionFieldForm g K) (cs : Finset (Subalgebra g.vE.integer K)) (hcs : ∀ A ∈ cs, A.FG) :
    ∃ L₀ : FunctionFieldForm g K, L₁ ≤ L₀ ∧ ∀ A ∈ cs, IsChartDefinedOverForm L₀ A := by
  classical
  induction cs using Finset.induction_on with
  | empty => exact ⟨L₁, le_rfl, fun A hA => absurd hA (Finset.notMem_empty A)⟩
  | insert a s _ ih =>
    obtain ⟨L₂, h12, h2⟩ := ih fun A hA => hcs A (Finset.mem_insert_of_mem hA)
    obtain ⟨L₃, h23, h3, -⟩ := exists_le_isChartDefinedOverForm_and_inclusion_eq hdir h1 L₂ a (hcs a (Finset.mem_insert_self a s)) 0
    refine ⟨L₃, h12.trans h23, fun A hA => ?_⟩
    rcases Finset.mem_insert.1 hA with rfl | hA
    · exact h3
    · exact (hasFormMonotone kk g K L₂ L₃ h23).1 A (h2 A hA)

theorem eventually_isLocallyGeneratedAtLevel (hdir : FieldFormsDirected.{u}) (h1 : AdjoinHasForm.{u}) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X)
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J) (L₁ : FunctionFieldForm g K) : ∃ L₀ : FunctionFieldForm g K, ∀ L, L₀ ≤ L → IsLocallyGeneratedAtLevel L X J := by
  classical
  obtain ⟨⟨cs, hfin, -, hch, hXeq⟩, -⟩ := hX
  have hsub : ∀ A ∈ cs, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := fun A hA => by
    rw [hXeq]; exact fun Q hQ => Set.mem_iUnion₂.2 ⟨A, hA, hQ⟩
  choose! S hSf hSA _ hS using fun A (hA : A ∈ cs) => hJ A (hch A hA) (hsub A hA)
  have htf : (⋃ A ∈ cs, S A).Finite := hfin.biUnion hSf
  obtain ⟨L₂, -, h2⟩ := exists_le_forall_mem_range_inclusion hdir L₁ htf.toFinset
  obtain ⟨L₀, h20, h0⟩ := exists_le_forall_isChartDefinedOverForm hdir h1 L₂ hfin.toFinset fun A hA => (hch A (hfin.mem_toFinset.1 hA)).1
  refine ⟨L₀, fun L hL R hR => ?_⟩
  have hR' := hR; rw [hXeq] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hrange : S A ⊆ Set.range L.incl := by
    intro x hx
    obtain ⟨y, hy⟩ := h2 x (htf.mem_toFinset.2 (Set.mem_iUnion₂.2 ⟨A, hA, hx⟩))
    have h1 : x ∈ L₂.incl.fieldRange := RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    exact RingHom.mem_fieldRange.mp ((h20.trans hL).2 h1)
  refine ⟨A, hch A hA, (hasFormMonotone kk g K L₀ L hL).1 A (h0 A (hfin.mem_toFinset.2 hA)), hsub A hA, hRA,
    L.incl ⁻¹' S A, (hSf A hA).preimage L.incl.injective.injOn, fun t ht => hSA A hA ht, fun R' hR' => ?_⟩
  rw [Set.image_preimage_eq_of_subset hrange]
  exact hS A hA R' hR'

end IdealSheafExtension

theorem eventuallyExistsIdealForm_of_fieldFormsDirected (hdir : FieldFormsDirected.{u}) (h1 : AdjoinHasForm.{u}) : EventuallyExistsIdealForm.{u} := by
  intro kk _ _ g K _ _ X J hX hJ hc ⟨L₁⟩
  obtain ⟨L₀, h0⟩ := IdealSheafExtension.eventually_isLocallyGeneratedAtLevel hdir h1 hX hJ L₁
  exact ⟨L₀, fun L hL s => LevelIdeal.exists_isIdealForm_of_isLocallyGeneratedAtLevel s hc (h0 L hL)⟩

end Desingularization.SemistableReduction.LevelIdeals
