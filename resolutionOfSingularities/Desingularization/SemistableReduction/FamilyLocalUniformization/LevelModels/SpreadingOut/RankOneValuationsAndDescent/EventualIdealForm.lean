import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocallyGeneratedAtLevel
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace IdealExtension

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_le_isChartDefinedOver (L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (cs : Finset (Subalgebra g.vE.integer K)) (hcs : ∀ A ∈ cs, A.FG) :
    ∃ L₀ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₁ ≤ L₀ ∧ ∀ A ∈ cs, Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L₀ A := by
  classical
  induction cs using Finset.induction_on with
  | empty => exact ⟨L₁, le_rfl, fun A hA => absurd hA (Finset.notMem_empty A)⟩
  | insert a s _ ih =>
    obtain ⟨L₂, h12, h2⟩ := ih fun A hA => hcs A (Finset.mem_insert_of_mem hA)
    obtain ⟨L₃, h23, h3, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₂ a (hcs a (Finset.mem_insert_self a s)) 0
    refine ⟨L₃, h12.trans h23, fun A hA => ?_⟩
    rcases Finset.mem_insert.1 hA with rfl | hA
    · exact h3
    · exact (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L₂ L₃ h23).1 A (h2 A hA)

theorem eventually_isLocallyGeneratedAtLevel {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X)
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J) (L₁ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : ∃ L₀ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, ∀ L, L₀ ≤ L → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.IsLocallyGeneratedAtLevel L X J := by
  classical
  obtain ⟨⟨cs, hfin, -, hch, hXeq⟩, -⟩ := hX
  have hsub : ∀ A ∈ cs, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := fun A hA => by
    rw [hXeq]; exact fun Q hQ => Set.mem_iUnion₂.2 ⟨A, hA, hQ⟩
  choose! S hSf hSA _ hS using fun A (hA : A ∈ cs) => hJ A (hch A hA) (hsub A hA)
  have htf : (⋃ A ∈ cs, S A).Finite := hfin.biUnion hSf
  obtain ⟨L₂, -, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₁ htf.toFinset
  obtain ⟨L₀, h20, h0⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.exists_le_isChartDefinedOver L₂ hfin.toFinset fun A hA => (hch A (hfin.mem_toFinset.1 hA)).1
  refine ⟨L₀, fun L hL R hR => ?_⟩
  have hR' := hR
  rw [hXeq] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  have hrange : S A ⊆ Set.range L.incl := by
    intro x hx
    obtain ⟨y, hy⟩ := h2 x (htf.mem_toFinset.2 (Set.mem_iUnion₂.2 ⟨A, hA, hx⟩))
    have h1 : x ∈ L₂.incl.fieldRange := RingHom.mem_fieldRange.mpr ⟨y, hy⟩
    exact RingHom.mem_fieldRange.mp ((h20.trans hL).2 h1)
  refine ⟨A, hch A hA, (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L₀ L hL).1 A (h0 A (hfin.mem_toFinset.2 hA)), hsub A hA, hRA,
    L.incl ⁻¹' S A, (hSf A hA).preimage L.incl.injective.injOn, fun t ht => hSA A hA ht, fun R' hR' => ?_⟩
  rw [Set.image_preimage_eq_of_subset hrange]
  exact hS A hA R' hR'

end IdealExtension

theorem eventuallyExistsIdealForm : Desingularization.SemistableReduction.LevelSubrings.EventuallyExistsIdealForm.{u} := by
  intro kk _ _ g K _ _ X J hX hJ hc ⟨L₁⟩
  obtain ⟨L₀, h0⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.eventually_isLocallyGeneratedAtLevel hX hJ L₁
  exact ⟨L₀, fun L hL s => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.exists_isIdealForm s hc (h0 L hL)⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
