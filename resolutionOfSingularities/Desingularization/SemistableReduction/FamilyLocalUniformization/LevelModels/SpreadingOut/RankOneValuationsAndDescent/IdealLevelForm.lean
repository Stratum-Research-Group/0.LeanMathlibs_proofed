import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelIdealCoherence
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace LevelIdeal

theorem span_subset {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    {R : Subalgebra vk.integer K} {T : Set K} (h : T ⊆ R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

theorem mul_mem_span {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]
    {R : Subalgebra vk.integer K} {T : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) :
    a * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T := by
  have h : a * x = (⟨a, ha⟩ : R) • x := rfl
  rw [h]
  exact Submodule.smul_mem _ _ hx

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem span_eq_self_of_idealIsOfLevelOn {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hLev : Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X J) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R) = J R := by
  obtain ⟨T, -, hT⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.exists_eq_span_image_of_idealIsOfLevelOn s hLev hR
  rw [hT, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.span_span_eq]

theorem levelIdeal_isCosupportedIn {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K)) (hLev : Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X J) :
    Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J) L.uniformizerIdeal := by
  intro S hS x hx
  obtain ⟨c, hc', rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_singleton_iff_exists_mul S L.formUniformizer x).1 hx
  have hpS := s.pin S hS
  refine ⟨S.mul_mem hc' hpS, ?_⟩
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · have hv' := hv
    obtain ⟨R, hRX, hRv, rfl⟩ := s.vert S hS hv
    have hPt := s.lev R hRX hRv
    obtain ⟨M, hM⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.exists_pow_formUniformizer_mem_of_mem_radical L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.span_eq_self_of_idealIsOfLevelOn s hLev hRX) (hc R hRX (Submodule.subset_span rfl))
    refine ⟨M, ?_⟩
    rw [mul_pow]
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_spanIn (pow_mem hc' M) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spanIn_of_mem ?_)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_comapSet_of_formUniformizer_mem_nonUnits L J hv', ← hPt]
    exact hM
  · refine ⟨0, ?_⟩
    rw [pow_zero, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_of_formUniformizer_not_mem_nonUnits L J hv]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mem_spanIn_of_mem S.one_mem

theorem isIdealDefinedOver_and_levelIdeal_eq_comapSet {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K}
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K)) (hLev : Desingularization.SemistableReduction.LevelSubrings.IdealIsOfLevelOn L X J) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) → ∀ R ∈ X, Desingularization.SemistableReduction.LevelSubrings.IsIdealDefinedOver L R (J R) ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J (L.comapSubalgebra R) = L.comapSet (J R) := by
  intro _ R hR
  obtain ⟨T, hTR, hT⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.exists_eq_span_image_of_idealIsOfLevelOn s hLev hR
  have hspan := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.span_eq_self_of_idealIsOfLevelOn s hLev hR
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
  · by_cases hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_comapSet_of_formUniformizer_mem_nonUnits L J (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_mem_nonUnits_of_isVertical L hv), ← s.lev R hR hv]
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_of_formUniformizer_not_mem_nonUnits L J (fun h => h.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.formUniformizer_isUnitIn_of_not_isVertical L hv))]
      have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
        by_contra h
        exact hv ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.algebraMap_uniformizer_mem R, h⟩
      have hsub : J R ⊆ R := by
        rw [hT]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.span_subset (by rintro _ ⟨t, ht, rfl⟩; exact hTR ht)
      obtain ⟨-, n, hn⟩ := hc R hR (Submodule.subset_span rfl)
      rw [hspan] at hn
      have h1 : (1 : K) ∈ J R := by
        have e : (1 : K) = ((algebraMap g.Eb K g.π)⁻¹) ^ n * (algebraMap g.Eb K g.π) ^ n := by
          rw [← mul_pow, inv_mul_cancel₀ hU.2.1, one_pow]
        rw [e, ← hspan]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_span (R.pow_mem hU.2.2 n) (by rw [hspan]; exact hn)
      have hJR : J R = R := by
        apply subset_antisymm hsub
        intro x hx
        rw [← hspan, show x = x * 1 by rw [mul_one]]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.mul_mem_span hx (by rw [hspan]; exact h1)
      rw [hJR]
      rfl
end

end LevelIdeal

theorem idealLevelFormExists : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IdealLevelFormExists.{u} := by
  intro kk _ _ g K _ _ L X s J _ _ hc hLev
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal L J, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_isCoherentIdeal s hc hLev, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_isCosupportedIn s hc hLev, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isIdealDefinedOver_and_levelIdeal_eq_comapSet s hc hLev hc, fun S _ hU => ?_⟩
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.levelIdeal_eq_of_formUniformizer_not_mem_nonUnits L J (fun h => h.2 hU)]
  exact S.one_mem

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
