import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LevelIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace LevelIdeal

theorem span_subset_subalgebra_of_subset {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    {R : Subalgebra vk.integer K} {T : Set K} (h : T ⊆ R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem smul_mem_span {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    {R : Subalgebra vk.integer K} {T : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) :
    a * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  have e : a * x = (⟨a, ha⟩ : R) • x := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hx

theorem mem_span_singleton_iff_exists_mul {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (R : Subalgebra A B) (m y : B) :
    y ∈ (Submodule.span R {m} : Set B) ↔ ∃ a ∈ R, y = a * m := by
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def]; rfl⟩

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem span_eq_self_of_isLocallyGeneratedAtLevel {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hLev : IsLocallyGeneratedAtLevel L X J) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R) = J R := by
  obtain ⟨T, -, hT⟩ := exists_subset_restrictSubalgebra_span_eq hLev hR
  rw [hT, span_idem]

theorem isCosupportedIn_levelIdeal {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K)) (hLev : IsLocallyGeneratedAtLevel L X J) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 (levelIdeal L J) L.uniformizerIdeal := by
  intro S hS x hx
  obtain ⟨c, hc', rfl⟩ := (mem_span_singleton_iff_exists_mul S L.uniformizerForm x).1 hx
  have hpS := uniformizerForm_mem_of_mem_model s hS
  refine ⟨S.mul_mem hc' hpS, ?_⟩
  by_cases hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S
  · have hv' := hv
    obtain ⟨R, hRX, hRv, rfl⟩ := exists_isVertical_eq_restrictSubalgebra_of_mem_model s hS hv
    have hPt := s.isPointDefinedOverForm_of_isVertical R hRX hRv
    obtain ⟨M, hM⟩ := exists_pow_uniformizerForm_mem L (span_eq_self_of_isLocallyGeneratedAtLevel hLev hRX) (hc R hRX (Submodule.subset_span rfl))
    refine ⟨M, ?_⟩
    rw [mul_pow]
    refine mul_mem_span (pow_mem hc' M) (mem_span_of_mem ?_)
    rw [levelIdeal_eq_restrictSet_baseChangePoint L J hv', ← hPt]
    exact hM
  · refine ⟨0, ?_⟩
    rw [pow_zero, levelIdeal_eq_of_uniformizerForm_not_mem_nonunitsIn L J hv]
    exact mem_span_of_mem S.one_mem

theorem isIdealDefinedOverForm_and_levelIdeal_eq_restrictSet {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K)) (hLev : IsLocallyGeneratedAtLevel L X J) :
    ∀ R ∈ X, IsIdealDefinedOverForm L R (J R) ∧ levelIdeal L J (L.restrictSubalgebra R) = L.restrictSet (J R) := by
  intro R hR
  obtain ⟨T, hTR, hT⟩ := exists_subset_restrictSubalgebra_span_eq hLev hR
  have hspan := span_eq_self_of_isLocallyGeneratedAtLevel hLev hR
  refine ⟨subset_antisymm ?_ ?_, ?_⟩
  · rw [hT]
    show (Submodule.span R (L.incl '' T) : Set K) ⊆
      (Submodule.span R (L.incl '' (L.incl ⁻¹' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' T))) : Set K)
    rw [SetLike.coe_subset_coe]
    refine Submodule.span_mono (Set.image_mono fun t ht => ?_)
    exact Submodule.subset_span ⟨t, ht, rfl⟩
  · show (Submodule.span R (L.incl '' (L.incl ⁻¹' J R)) : Set K) ⊆ J R
    calc _ ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R) := by
          show (Submodule.span R (L.incl '' (L.incl ⁻¹' J R)) : Set K) ⊆ (Submodule.span R (J R) : Set K)
          rw [SetLike.coe_subset_coe]
          exact Submodule.span_mono (Set.image_preimage_subset _ _)
      _ = J R := hspan
  · by_cases hv : IsVertical g R
    · rw [levelIdeal_eq_restrictSet_baseChangePoint L J (uniformizerForm_mem_nonunitsIn_of_isVertical L hv), ← s.isPointDefinedOverForm_of_isVertical R hR hv]
    · rw [levelIdeal_eq_of_uniformizerForm_not_mem_nonunitsIn L J (fun h => h.2 (isUnitIn_uniformizerForm_of_not_isVertical L hv))]
      have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
        by_contra h
        exact hv ⟨uniformizer_mem R, h⟩
      have hsub : J R ⊆ R := by
        rw [hT]
        exact span_subset_subalgebra_of_subset (by rintro _ ⟨t, ht, rfl⟩; exact hTR ht)
      obtain ⟨-, n, hn⟩ := hc R hR (Submodule.subset_span rfl)
      rw [hspan] at hn
      have h1 : (1 : K) ∈ J R := by
        have e : (1 : K) = ((algebraMap g.Eb K g.π)⁻¹) ^ n * (algebraMap g.Eb K g.π) ^ n := by
          rw [← mul_pow, inv_mul_cancel₀ hU.2.1, one_pow]
        rw [e, ← hspan]
        exact smul_mem_span (R.pow_mem hU.2.2 n) (by rw [hspan]; exact hn)
      have hJR : J R = R := by
        apply subset_antisymm hsub
        intro x hx
        rw [← hspan, show x = x * 1 by rw [mul_one]]
        exact smul_mem_span hx (by rw [hspan]; exact h1)
      rw [hJR]
      rfl

theorem exists_isIdealForm_of_isLocallyGeneratedAtLevel {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (groundConstantIdealOnBase g K)) (hLev : IsLocallyGeneratedAtLevel L X J) :
    ∃ 𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal ∧ IsIdealForm s J 𝔍 := by
  refine ⟨levelIdeal L J, isCoherentIdealSheaf_levelIdeal s hc hLev, isCosupportedIn_levelIdeal s hc hLev, isIdealDefinedOverForm_and_levelIdeal_eq_restrictSet s hc hLev, fun S _ hU => ?_⟩
  rw [levelIdeal_eq_of_uniformizerForm_not_mem_nonunitsIn L J (fun h => h.2 hU)]
  exact S.one_mem
end

end LevelIdeal

theorem exists_idealForm_of_cosupport_in_specialFiber : ExistsIdealFormOfCosupportInSpecialFiber.{u} := fun _ _ _ _ _ _ _ _ _ s _ _ _ hc hLev => LevelIdeal.exists_isIdealForm_of_isLocallyGeneratedAtLevel s hc (LevelIdeal.isLocallyGeneratedAtLevel_of_idealHasFormOnCharts s hLev)

end Desingularization.SemistableReduction.LevelIdeals
