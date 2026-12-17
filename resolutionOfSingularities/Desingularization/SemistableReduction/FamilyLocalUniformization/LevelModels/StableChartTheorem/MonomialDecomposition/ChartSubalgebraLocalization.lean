import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.ChartSubalgebra
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizedBlowupLevel
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isPoint_comapSubalgebra_localizationAt [IsAlgClosed kk] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B : Subalgebra g.vE.integer K) (hB : B.FG) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq B)
    (hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L B) (q : Ideal B) (hq : q.IsPrime)
    (hn : ∀ x : K, IsIntegral (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B q) x → x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B q) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B q)) := by
  obtain ⟨c⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_pointedAffineCurve Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsFGSubalgebraLocalizingToLevelRing L
  obtain ⟨chart, hfg, hfr, _, hmod⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_fg_isLocalizationAtUnits_of_isChartDefinedOver L c B hB hF hch
  have hS : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B q) ∈ Desingularization.LogRegularModels.spec chart := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hq]
    exact hmod.localizationAt_mem_spec (Ideal.comap_isPrime _ _)
  have hle : chart ≤ L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B q) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hS
  refine ⟨Desingularization.LogRegularModels.normalization chart, (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite kk hfg hfr).1, (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk).mid hS ?_ ?_⟩
  · intro a ha
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := chart) (x := (⟨a, ha⟩ : chart)))
  · refine Algebra.adjoin_le ?_
    intro x hx
    change L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B q
    apply hn
    exact IsIntegral.map_of_comp_eq ((L.comapSubalgebraHom _).comp (Subalgebra.inclusion hle).toRingHom) L.incl (by ext; rfl) hx

theorem isFunctionField_of_fg_of_fractionFieldEq (B : Subalgebra g.vE.integer K) (hB : B.FG) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq B) : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K := by
  obtain ⟨s, rfl⟩ := hB
  refine ⟨s, eq_top_iff.2 fun x _ => ?_⟩
  have key : ∀ y ∈ Algebra.adjoin g.vE.integer (s : Set K), y ∈ IntermediateField.adjoin g.Eb (s : Set K) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ hy
    | algebraMap r => exact (IntermediateField.adjoin g.Eb (s : Set K)).algebraMap_mem (r : g.Eb)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  obtain ⟨a, ha, b, hb, _, rfl⟩ := hF x
  exact div_mem (key a ha) (key b hb)

end

variable {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] (w : Valuation Ω ℝ≥0)

def restrictSubalgebra (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (K : IntermediateField g.Eb Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing g.Eb w) Ω) :
    Subalgebra g.vE.integer K where
  carrier := {f | (f : Ω) ∈ S}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; push_cast; exact S.mul_mem ha hb
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; push_cast; exact S.add_mem ha hb
  algebraMap_mem' := fun c => by
    simp only [Set.mem_ofPred_eq]
    exact S.algebraMap_mem (⟨(c : g.Eb), by
      have h : g.vE (c : g.Eb) ≤ 1 := c.2
      change (w.comap (algebraMap g.Eb Ω)) (c : g.Eb) ≤ 1
      rw [hw]
      exact h⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing g.Eb w)

variable {g w}

theorem restrictSubalgebra_fg (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (K : IntermediateField g.Eb Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing g.Eb w) Ω)
    (hS : S.FG) (hK : ∀ f ∈ S, f ∈ K) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.restrictSubalgebra g w hw K S).FG := by
  classical
  obtain ⟨s, rfl⟩ := hS
  have hsK : ∀ x ∈ s, x ∈ K := fun x hx => hK x (Algebra.subset_adjoin hx)
  refine ⟨s.attach.image (fun x => (⟨x.1, hsK x.1 x.2⟩ : K)), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact Algebra.subset_adjoin (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing g.Eb w) (Finset.mem_coe.2 x.2)
  · intro f hf
    have key : ∀ x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing g.Eb w) (s : Set Ω), ∃ h : x ∈ K, (⟨x, h⟩ : K) ∈
        Algebra.adjoin g.vE.integer ((s.attach.image (fun x => (⟨x.1, hsK x.1 x.2⟩ : K)) : Finset K) : Set K) := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        exact ⟨hsK x hx, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))⟩
      | algebraMap r =>
        refine ⟨K.algebraMap_mem (r : g.Eb), ?_⟩
        exact Subalgebra.algebraMap_mem _ (⟨(r : g.Eb), by
          have h : (w.comap (algebraMap g.Eb Ω)) (r : g.Eb) ≤ 1 := r.2
          rw [hw] at h
          exact h⟩ : g.vE.integer)
      | add x y _ _ hx hy =>
        obtain ⟨h1, h1'⟩ := hx
        obtain ⟨h2, h2'⟩ := hy
        exact ⟨add_mem h1 h2, add_mem h1' h2'⟩
      | mul x y _ _ hx hy =>
        obtain ⟨h1, h1'⟩ := hx
        obtain ⟨h2, h2'⟩ := hy
        exact ⟨mul_mem h1 h2, mul_mem h1' h2'⟩
    obtain ⟨_, h'⟩ := key f hf
    exact h'

def centerIdeal {K : IntermediateField g.Eb Ω} (B : Subalgebra g.vE.integer K) (hB : ∀ b ∈ B, w ((b : K) : Ω) ≤ 1) : Ideal B where
  carrier := {b | w (((b : K)) : Ω) < 1}
  add_mem' := fun {a b} ha hb => by
    change w ((((a + b : B) : K)) : Ω) < 1
    push_cast
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  zero_mem' := by
    change w ((((0 : B) : K)) : Ω) < 1
    simp
  smul_mem' := fun c x hx => by
    change w ((((c * x : B) : K)) : Ω) < 1
    push_cast
    rw [map_mul]
    calc w (((c : K)) : Ω) * w (((x : K)) : Ω) ≤ 1 * w (((x : K)) : Ω) := mul_le_mul_of_nonneg_right (hB c c.2) zero_le
      _ = w (((x : K)) : Ω) := one_mul _
      _ < 1 := hx

theorem centerIdeal_isPrime {K : IntermediateField g.Eb Ω} (B : Subalgebra g.vE.integer K) (hB : ∀ b ∈ B, w ((b : K) : Ω) ≤ 1) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.centerIdeal B hB).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    have h1 : w ((((1 : B) : K)) : Ω) < 1 := h
    simp at h1
  · intro a b hab
    by_contra hc
    rw [not_or] at hc
    have ha : w (((a : K)) : Ω) = 1 := le_antisymm (hB a a.2) (not_lt.1 hc.1)
    have hb : w (((b : K)) : Ω) = 1 := le_antisymm (hB b b.2) (not_lt.1 hc.2)
    have h1 : w ((((a * b : B) : K)) : Ω) < 1 := hab
    push_cast at h1
    rw [map_mul, ha, hb, one_mul] at h1
    exact lt_irrefl _ h1

theorem exists_fg_chartSubalgebra_eq_localizationAt (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) :
    ∃ (B : Subalgebra g.vE.integer K) (q : Ideal B), B.FG ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq B ∧ q.IsPrime ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B q := by
  obtain ⟨B0, ⟨hfg, hle, hfr⟩, hR⟩ := C.aff
  have hBK : ∀ f ∈ B0, f ∈ K := fun f hf => (hfr f).2 ⟨f, hf, 1, B0.one_mem, by simp⟩
  have hB1 : ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.restrictSubalgebra g w hw K B0, w ((b : K) : Ω) ≤ 1 := fun b hb => hle _ hb
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.restrictSubalgebra g w hw K B0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.centerIdeal _ hB1, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.restrictSubalgebra_fg hw K B0 hfg hBK, ?_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.centerIdeal_isPrime _ hB1, le_antisymm ?_ ?_⟩
  · intro x
    obtain ⟨a, ha, b, hb, hx⟩ := (hfr x).1 x.2
    by_cases hb0 : b = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, Subtype.ext ?_⟩
      rw [hx, hb0]
      simp
    · refine ⟨⟨a, hBK a ha⟩, ha, ⟨b, hBK b hb⟩, hb, fun h => hb0 (congrArg Subtype.val h), Subtype.ext ?_⟩
      rw [hx]
      push_cast
      rfl
  · intro f hf
    have hf' : (f : Ω) ∈ (C.R : Set Ω) := hf
    rw [hR] at hf'
    obtain ⟨a, ha, b, hb, hb1, hfab⟩ := hf'
    have hfe : f = (⟨a, hBK a ha⟩ : K) * (⟨b, hBK b hb⟩ : K)⁻¹ := Subtype.ext (by
      rw [hfab]
      push_cast
      rw [div_eq_mul_inv])
    rw [hfe]
    refine mul_mem (Algebra.subset_adjoin (Or.inl ha)) (Algebra.subset_adjoin (Or.inr ⟨⟨⟨b, hBK b hb⟩, hb⟩, ?_, rfl⟩))
    intro h
    have h1 : w b < 1 := h
    exact h1.ne hb1
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · change (x : Ω) ∈ (C.R : Set Ω)
      rw [hR]
      exact ⟨x, hx, 1, B0.one_mem, map_one w, by simp⟩
    · change ((((b : K))⁻¹ : K) : Ω) ∈ (C.R : Set Ω)
      rw [hR]
      refine ⟨1, B0.one_mem, ((b : K) : Ω), b.2, le_antisymm (hB1 b b.2) (not_lt.1 hb), ?_⟩
      push_cast
      simp

theorem mem_chartSubalgebra_of_isIntegral (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (hN : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ChartRingsNormal g.Eb Ω w) {K : IntermediateField g.Eb Ω}
    (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) (x : K) (hx : IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C) x) : x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C := by
  let φ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C →+* C.R :=
    { toFun := fun a => ⟨((a : K) : Ω), a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact hN K C x x.2 (IsIntegral.map_of_comp_eq φ (algebraMap K Ω) (by ext; rfl) hx)

theorem isVertical_chartSubalgebra (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) :
    Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C) := by
  refine (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.mem_nonunitsIn_chartSubalgebra_iff hw C _).2 ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.mem_chartSubalgebra_iff hw C _).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.algebraMap_mem_subalgebra g _ g.π_lt.le), ?_⟩
  have h := g.π_lt
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.valuation_apply_eq_of_comap_eq hw] at h
  exact h

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
