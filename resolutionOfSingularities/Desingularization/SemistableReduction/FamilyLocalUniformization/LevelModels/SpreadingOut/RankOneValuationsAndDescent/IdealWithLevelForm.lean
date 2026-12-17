import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExtendIdeal
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace IdealExtension

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isCosupportedIn_extendIdeal {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
    (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hc : Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.extendIdeal L 𝔍) (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) := by
  intro R hR x hx
  obtain ⟨c, hcR, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul R _ x).1 hx
  obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.exists_formUniformizer_pow_mem s h𝔍 hc (s.sub R hR)
  obtain ⟨y, -, hy1, hy⟩ := L.unif g.π (L.le g.π_mem) g.π_lt
  refine ⟨R.mul_mem hcR (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem R), n, ?_⟩
  show _ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' 𝔍 (L.comapSubalgebra R)))
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.span_span_eq]
  have e : (c * algebraMap g.Eb K g.π) ^ n
      = (c ^ n * algebraMap g.Eb K y ^ n) * L.incl (L.formUniformizer ^ n) := by
    rw [map_pow, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_uniformizer, hy, map_mul]; ring
  rw [e]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_span (R.mul_mem (R.pow_mem hcR n) (R.pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R y hy1) n))
    (Submodule.subset_span ⟨_, hn, rfl⟩)

theorem isIdealDefinedOver_extendIdeal_and_eq_comapSet {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}
    (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hc : Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    Desingularization.SemistableReduction.LevelSubrings.IsIdealDefinedOver L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.extendIdeal L 𝔍 R) ∧ 𝔍 (L.comapSubalgebra R) = L.comapSet (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.extendIdeal L 𝔍 R) := by
  refine ⟨subset_antisymm ?_ ?_, ?_⟩
  · show (Submodule.span R (L.incl '' 𝔍 (L.comapSubalgebra R)) : Set K) ⊆
      (Submodule.span R (L.incl '' (L.incl ⁻¹' (Submodule.span R (L.incl '' 𝔍 (L.comapSubalgebra R)) : Set K))) : Set K)
    rw [SetLike.coe_subset_coe]
    refine Submodule.span_mono (Set.image_mono fun t ht => ?_)
    exact Submodule.subset_span ⟨t, ht, rfl⟩
  · show (Submodule.span R (L.incl '' (L.incl ⁻¹' (Submodule.span R (L.incl '' 𝔍 (L.comapSubalgebra R)) : Set K))) : Set K) ⊆
      (Submodule.span R (L.incl '' 𝔍 (L.comapSubalgebra R)) : Set K)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    exact Set.image_preimage_subset _ _
  · by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
    · exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.finiteFieldOfDefinition kk g K L R (Or.inr ⟨hv, s.lev R hR hv⟩) (𝔍 (L.comapSubalgebra R))
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.spanIn_eq_self_and_subset s h𝔍 (s.sub R hR)).1).symm
    · have h1 : 𝔍 (L.comapSubalgebra R) = (L.comapSubalgebra R : Set L.formField) :=
        Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.eq_self_of_isUnitIn_formUniformizer s h𝔍 hc (s.sub R hR) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_isUnitIn_of_not_isVertical L hv)
      show _ = L.comapSet (L.spanImage R (𝔍 (L.comapSubalgebra R)))
      rw [h1]
      apply subset_antisymm
      · intro x hx
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      · intro x hx
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.span_subset (T := L.incl '' (L.comapSubalgebra R : Set L.formField)) (by rintro _ ⟨t, ht, rfl⟩; exact ht) hx

end IdealExtension

theorem existsIdealWithLevelForm : Desingularization.SemistableReduction.LevelSubrings.ExistsIdealWithLevelForm.{u} := by
  intro kk _ _ g K _ _ L X s 𝔍 _ h𝔍 hc
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.extendIdeal L 𝔍, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.isCoherentIdealSheaf_extendIdeal s h𝔍, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.isCosupportedIn_extendIdeal s h𝔍 hc,
    ⟨fun R hR => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.isIdealDefinedOver_extendIdeal_and_eq_comapSet s h𝔍 hc hR, fun S hS hU => ?_⟩, fun _ _ => rfl⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealExtension.eq_self_of_isUnitIn_formUniformizer s h𝔍 hc hS hU]
  exact S.one_mem

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
