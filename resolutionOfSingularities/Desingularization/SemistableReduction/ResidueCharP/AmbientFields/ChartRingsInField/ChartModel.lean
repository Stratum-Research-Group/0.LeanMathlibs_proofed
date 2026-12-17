import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.ChartRingInField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

variable {kk : Type u} [Field kk] (g : RankOneBase kk) {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] (w : Valuation Ω ℝ≥0)

def restrictSubalgebra (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (K : IntermediateField g.Eb Ω) (S : Subalgebra (groundValuationRing g.Eb w) Ω) :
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
      exact h⟩ : groundValuationRing g.Eb w)

variable {g w}

theorem restrictSubalgebra_fg (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (K : IntermediateField g.Eb Ω) (S : Subalgebra (groundValuationRing g.Eb w) Ω)
    (hS : S.FG) (hK : ∀ f ∈ S, f ∈ K) : (restrictSubalgebra g w hw K S).FG := by
  classical
  obtain ⟨s, rfl⟩ := hS
  have hsK : ∀ x ∈ s, x ∈ K := fun x hx => hK x (Algebra.subset_adjoin hx)
  refine ⟨s.attach.image (fun x => (⟨x.1, hsK x.1 x.2⟩ : K)), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact Algebra.subset_adjoin (R := groundValuationRing g.Eb w) (Finset.mem_coe.2 x.2)
  · intro f hf
    have key : ∀ x ∈ Algebra.adjoin (groundValuationRing g.Eb w) (s : Set Ω), ∃ h : x ∈ K, (⟨x, h⟩ : K) ∈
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
    (centerIdeal B hB).IsPrime := by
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

theorem exists_fg_localizationAt_eq_chartRingInField (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : ValuationChart w K) :
    ∃ (B : Subalgebra g.vE.integer K) (q : Ideal B), B.FG ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsFractionSubalgebra B ∧ q.IsPrime ∧ chartRingInField g w hw C = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B q := by
  obtain ⟨B0, ⟨hfg, hle, hfr⟩, hR⟩ := C.aff
  have hBK : ∀ f ∈ B0, f ∈ K := fun f hf => (hfr f).2 ⟨f, hf, 1, B0.one_mem, by simp⟩
  have hB1 : ∀ b ∈ restrictSubalgebra g w hw K B0, w ((b : K) : Ω) ≤ 1 := fun b hb => hle _ hb
  refine ⟨restrictSubalgebra g w hw K B0, centerIdeal _ hB1, restrictSubalgebra_fg hw K B0 hfg hBK, ?_, centerIdeal_isPrime _ hB1, le_antisymm ?_ ?_⟩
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

theorem mem_chartRingInField_of_isIntegral (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (hN : ChartRingsNormal g.Eb Ω w) {K : IntermediateField g.Eb Ω}
    (C : ValuationChart w K) (x : K) (hx : IsIntegral (chartRingInField g w hw C) x) : x ∈ chartRingInField g w hw C := by
  let φ : chartRingInField g w hw C →+* C.R :=
    { toFun := fun a => ⟨((a : K) : Ω), a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact hN K C x x.2 (IsIntegral.map_of_comp_eq φ (algebraMap K Ω) (by ext; rfl) hx)

theorem chartRingInField_isPoint (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (hN : ChartRingsNormal g.Eb Ω w) (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite g.vE)
    {K : IntermediateField g.Eb Ω} (C : ValuationChart w K) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint (chartRingInField g w hw C) := by
  obtain ⟨B, q, hfg, hfr, hq, hEq⟩ := exists_fg_localizationAt_eq_chartRingInField hw C
  have hS : chartRingInField g w hw C ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B := ⟨q, hq, hEq⟩
  have hle : B ≤ chartRingInField g w hw C := by
    rw [hEq]
    exact fun a ha => Algebra.subset_adjoin (Or.inl ha)
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization B, (hF hfg hfr).1, hB.mid hS ?_ ?_⟩
  · intro a ha
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (x := (⟨a, ha⟩ : B)))
  · refine Algebra.adjoin_le ?_
    intro x hx
    apply mem_chartRingInField_of_isIntegral hw hN C
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hle).toRingHom (RingHom.id K) (by ext; rfl) hx

end Desingularization.SemistableReduction.LevelIdeals.LogCoordinates
