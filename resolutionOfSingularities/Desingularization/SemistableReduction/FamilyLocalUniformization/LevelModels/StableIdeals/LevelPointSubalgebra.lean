import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ValuativeCenter
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

theorem blowupOpenInvariant (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BlowupOpenInvariant kk := by
  intro B I hI
  have hv := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var B.F.var hI.1.1
  exact ⟨⟨subset_rfl, fun R hR => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).pt hv.1 hR⟩, hv.2.2.2 B.F.G B.F.inv hI.1.2.1⟩

theorem centerOnLevelVertical (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CenterOnLevelIsVertical g := by
  intro A L B z hz S hS hc
  have hpS : L.formUniformizer ∈ S := by
    have h1 := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt ⟨subset_rfl, fun R hR => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).pt B.F.var hR⟩ B.F.idl hS).1
    apply h1
    rw [B.hπ]
    exact Submodule.subset_span rfl
  refine ⟨hpS, ((hc.2 _ hpS).2).1 ?_⟩
  rw [L.embedding_formUniformizer_eq_uniformizer]
  obtain ⟨⟨-, -, R, hR, hcR⟩, hnorm⟩ := hz
  rcases z.triv with h | h
  · rw [h]
    exact_mod_cast L.lt
  · exfalso
    have hne : A.F.ϖ ≠ 0 := by
      intro h0
      have := A.F.nrm
      rw [h0, map_zero] at this
      simp at this
      exact (Real.exp_pos _).ne this
    have hϖ : algebraMap g.Eb A.K A.F.ϖ ∈ A.F.π R := by
      rw [A.F.const R hR]
      exact Submodule.subset_span rfl
    have hsub := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_of_mem_of_isCoherentIdealSheaf g A A.F.π A.F.idl
    have hbdd : BddAbove {t | ∃ R' ∈ A.F.X, z.HasCenter R' ∧ ∃ f ∈ A.F.π R', t = z.v f} := by
      refine ⟨1, ?_⟩
      rintro t ⟨R', hR', hc', f, hf, rfl⟩
      exact (hc'.2 f (hsub R' hR' f hf)).1
    have h1 : z.v (algebraMap g.Eb A.K A.F.ϖ) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm A.F.X A.F.π z :=
      le_csSup hbdd ⟨R, hR, hcR, _, hϖ, rfl⟩
    rw [h _ hne, hnorm] at h1
    have h2 := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero] at h2
    exact absurd h1 (not_le.2 h2)

theorem normMaxAttainedAtCenter (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsMaxNormOnStableIdealAtCenter g := by
  intro A L B J hJ z _ S hS hc
  obtain ⟨hsub, -, T, hTf, ⟨f₀, hf₀, -⟩, hT⟩ :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt ⟨subset_rfl, fun R hR => (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).pt B.F.var hR⟩ hJ.1.1 hS
  have hTSubsetJ : T ⊆ J S := by
    rw [hT]
    exact Submodule.subset_span
  obtain ⟨f₁, hf₁, hmax⟩ := Set.exists_max_image T (fun f => z.v (L.incl f)) hTf ⟨f₀, hf₀⟩
  have hR : ∀ x ∈ S, L.incl x ∈ z.R := fun x hx => hc.1 hx
  refine ⟨z.v (L.incl f₁), ?_, f₁, hTSubsetJ hf₁, rfl⟩
  have hspan : ∀ x ∈ Submodule.span S T, x ∈ S ∧ z.v (L.incl x) ≤ z.v (L.incl f₁) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hsub (hTSubsetJ hx), hmax x hx⟩
    | zero =>
      refine ⟨Subalgebra.zero_mem _, ?_⟩
      rw [map_zero, (z.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)]
      exact z.nonneg _
    | add x y _ _ hx hy =>
      refine ⟨Subalgebra.add_mem _ hx.1 hy.1, ?_⟩
      rw [map_add]
      exact le_trans (z.add _ (hR x hx.1) _ (hR y hy.1)) (max_le hx.2 hy.2)
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨Subalgebra.mul_mem _ a.2 hx.1, ?_⟩
      rw [map_mul, z.mul _ (hR a a.2) _ (hR x hx.1)]
      calc z.v (L.incl a) * z.v (L.incl x) ≤ 1 * z.v (L.incl f₁) :=
            mul_le_mul (hc.2 a a.2).1 hx.2 (z.nonneg _) zero_le_one
        _ = z.v (L.incl f₁) := one_mul _
  intro f hf
  rw [hT] at hf
  exact (hspan f hf).2

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def levelPointSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K) : Subalgebra kk L.formField where
  carrier := {x | L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    refine ⟨by rw [map_mul]; exact z.R.mul_mem ha.1 hb.1, ?_⟩
    rw [map_mul, z.mul _ ha.1 _ hb.1]
    exact mul_le_one₀ ha.2 (z.nonneg _) hb.2
  add_mem' := fun {a b} ha hb => by
    refine ⟨by rw [map_add]; exact z.R.add_mem ha.1 hb.1, ?_⟩
    rw [map_add]
    exact le_trans (z.add _ ha.1 _ hb.1) (max_le ha.2 hb.2)
  algebraMap_mem' := fun c => by
    have hm : L.incl (algebraMap kk L.formField c) ∈ z.R := by
      rw [L.compat]
      exact z.R.algebraMap_mem (⟨algebraMap kk g.Eb c, g.valuation_algebraMap_le_one c⟩ : g.vE.integer)
    refine ⟨hm, ?_⟩
    rw [L.compat]
    rcases z.triv with h | h
    · rw [h]
      exact_mod_cast g.valuation_algebraMap_le_one c
    · by_cases h0 : algebraMap kk g.Eb c = 0
      · rw [h0, map_zero, (z.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)]
        exact zero_le_one
      · exact (h _ h0).le

theorem mem_levelPointSubalgebra {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {x : L.formField} :
    x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z ↔ L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1 := Iff.rfl

theorem isUnitIn_levelPointSubalgebra_of_eq_one {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {x : L.formField} (hx : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z) (h1 : z.v (L.incl x) = 1) :
    Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z) x := by
  have hx' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 hx
  have hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn z.R (L.incl x) := by
    by_contra hn
    have h0 := (z.supp _ hx'.1).2 hn
    rw [h1] at h0
    exact one_ne_zero h0
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hu.2.1 (map_zero _)
  refine ⟨hx, hx0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.2 ⟨?_, ?_⟩⟩
  · rw [map_inv₀]
    exact hu.2.2
  · rw [map_inv₀]
    have hm := z.mul _ hx'.1 _ hu.2.2
    rw [mul_inv_cancel₀ hu.2.1, z.one, h1, one_mul] at hm
    exact hm.symm.le

end

theorem centerOnLevelUnique (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CenterOnLevelUnique g := by
  intro A L B z _ S hS S' hS' hc hc'
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z) := by
    intro x hx
    have hx' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 hx
    rcases lt_or_eq_of_le hx'.2 with hlt | heq
    · right
      have h1x : (1 - x) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hx
      have h1x' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 h1x
      refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_levelPointSubalgebra_of_eq_one h1x (le_antisymm h1x'.2 ?_)
      have ha := z.add _ h1x'.1 _ hx'.1
      rw [← map_add, sub_add_cancel, map_one, z.one] at ha
      rcases le_max_iff.1 ha with h | h
      · exact h
      · exact absurd h (not_le.2 hlt)
    · exact Or.inl (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_levelPointSubalgebra_of_eq_one hx heq)
  have hdom : ∀ T : Subalgebra kk L.formField, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z T → Desingularization.LogRegularModels.Dominates (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z) T := by
    intro T hT
    refine ⟨fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.2 ⟨hT.1 hx, (hT.2 x hx).1⟩,
      fun f hf => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.2 ⟨hT.1 hf.1, (hT.2 f hf.1).1⟩, fun hu => ?_⟩⟩
    have hlt := (hT.2 f hf.1).2.2 hf.2
    have hi := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 hu.2.2
    have hm := z.mul _ (hT.1 hf.1) _ hi.1
    rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one, z.one] at hm
    have hlt' : z.v (L.incl f) * z.v (L.incl f⁻¹) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi.2 (z.nonneg _)) (by rw [mul_one]; exact hlt)
    exact absurd hm.symm hlt'.ne
  exact (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).dom_eq B.F.var hS hS' hloc (hdom S hc) (hdom S' hc')

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
