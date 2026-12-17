import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
open scoped BigOperators NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_restrictSubalgebra_iff_inclusion (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (f : L.FormField) : IsUnitIn (L.restrictSubalgebra R) f ↔ IsUnitIn R (L.incl f) := by
  constructor
  · intro hu
    exact ⟨hu.1, fun h0 => hu.2.1 (L.incl.injective (by rw [h0, map_zero])), by rw [← map_inv₀]; exact hu.2.2⟩
  · intro hu
    exact ⟨hu.1, fun h0 => hu.2.1 (by rw [h0, map_zero]), by show L.incl f⁻¹ ∈ R; rw [map_inv₀]; exact hu.2.2⟩

theorem isCenterAtLevel_restrictSubalgebra_of_hasCenter {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {R : Subalgebra g.vE.integer K} (hc : z.HasCenter R) : IsCenterInFunctionFieldForm L z (L.restrictSubalgebra R) := by
  intro f hf
  refine ⟨hc.1 hf, (hc.2 _ hf).1, ?_⟩
  rw [(hc.2 _ hf).2, ← isUnitIn_restrictSubalgebra_iff_inclusion]
  exact ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩

theorem isCenterAtLevel_of_dominates {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {S S₁ : Subalgebra L.valuation.integer L.FormField} (hc : IsCenterInFunctionFieldForm L z S) (hd : Dominates S S₁) :
    IsCenterInFunctionFieldForm L z S₁ := by
  intro f hf
  refine ⟨(hc f (hd.1 hf)).1, (hc f (hd.1 hf)).2.1, ?_⟩
  constructor
  · intro hlt
    exact ⟨hf, fun hu => ((hc f (hd.1 hf)).2.2.1 hlt).2 ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩⟩
  · intro hnu
    exact (hc f (hd.1 hf)).2.2.2 (hd.2 hnu)

def pointValuationSubalgebra (L : FunctionFieldForm g K) (z : SeminormPoint g.vE K) : Subalgebra L.valuation.integer L.FormField where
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
    have e : L.incl (algebraMap L.valuation.integer L.FormField c) = algebraMap g.Eb K ((c : L.E) : g.Eb) := L.compat (c : L.E)
    have hc1 : g.vE ((c : L.E) : g.Eb) ≤ 1 := c.2
    have hm : L.incl (algebraMap L.valuation.integer L.FormField c) ∈ z.R := by
      rw [e]
      exact z.R.algebraMap_mem (⟨((c : L.E) : g.Eb), hc1⟩ : g.vE.integer)
    refine ⟨hm, ?_⟩
    rw [e]
    rcases z.triv with h | h
    · rw [h]
      exact_mod_cast hc1
    · by_cases h0 : ((c : L.E) : g.Eb) = 0
      · rw [h0, map_zero, (z.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)]
        exact zero_le_one
      · exact (h _ h0).le

theorem mem_pointValuationSubalgebra {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {x : L.FormField} : x ∈ pointValuationSubalgebra L z ↔ L.incl x ∈ z.R ∧ z.v (L.incl x) ≤ 1 := Iff.rfl

theorem isUnitIn_pointValuationSubalgebra_of_eq_one {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {x : L.FormField} (hx : x ∈ pointValuationSubalgebra L z) (h1 : z.v (L.incl x) = 1) : IsUnitIn (pointValuationSubalgebra L z) x := by
  have hx' := mem_pointValuationSubalgebra.1 hx
  have hu : IsUnitIn z.R (L.incl x) := by
    by_contra hn
    have h0 := (z.supp _ hx'.1).2 hn
    rw [h1] at h0
    exact one_ne_zero h0
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hu.2.1 (map_zero _)
  refine ⟨hx, hx0, mem_pointValuationSubalgebra.2 ⟨?_, ?_⟩⟩
  · rw [map_inv₀]
    exact hu.2.2
  · rw [map_inv₀]
    have hm := z.mul _ hx'.1 _ hu.2.2
    rw [mul_inv_cancel₀ hu.2.1, z.one, h1, one_mul] at hm
    exact hm.symm.le

theorem isLocalSubalgebra_pointValuationSubalgebra {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (pointValuationSubalgebra L z) := by
  intro x hx
  have hx' := mem_pointValuationSubalgebra.1 hx
  rcases lt_or_eq_of_le hx'.2 with hlt | heq
  · right
    have h1x : (1 - x) ∈ pointValuationSubalgebra L z := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hx
    have h1x' := mem_pointValuationSubalgebra.1 h1x
    refine isUnitIn_pointValuationSubalgebra_of_eq_one h1x (le_antisymm h1x'.2 ?_)
    have ha := z.add _ h1x'.1 _ hx'.1
    rw [← map_add, sub_add_cancel, map_one, z.one] at ha
    rcases le_max_iff.1 ha with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  · exact Or.inl (isUnitIn_pointValuationSubalgebra_of_eq_one hx heq)

theorem dominates_pointValuationSubalgebra {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} {T : Subalgebra L.valuation.integer L.FormField} (hT : IsCenterInFunctionFieldForm L z T) : Dominates (pointValuationSubalgebra L z) T := by
  refine ⟨fun x hx => mem_pointValuationSubalgebra.2 ⟨(hT x hx).1, (hT x hx).2.1⟩,
    fun f hf => ⟨mem_pointValuationSubalgebra.2 ⟨(hT f hf.1).1, (hT f hf.1).2.1⟩, fun hu => ?_⟩⟩
  have hlt := (hT f hf.1).2.2.2 hf
  have hi := mem_pointValuationSubalgebra.1 hu.2.2
  have hm := z.mul _ (hT f hf.1).1 _ hi.1
  rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one, z.one] at hm
  have hlt' : z.v (L.incl f) * z.v (L.incl f⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi.2 (z.nonneg _)) (by rw [mul_one]; exact hlt)
  exact absurd hm.symm hlt'.ne

theorem eq_of_isCenterAtLevel {L : FunctionFieldForm g K} (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) {z : SeminormPoint g.vE K} {W : ModelSpace L.valuation L.FormField} (hW : IsSeparatedVariety W)
    {S S' : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ W) (hS' : S' ∈ W) (hc : IsCenterInFunctionFieldForm L z S) (hc' : IsCenterInFunctionFieldForm L z S') : S' = S :=
  hV.dom_eq hW hS' hS isLocalSubalgebra_pointValuationSubalgebra (dominates_pointValuationSubalgebra hc') (dominates_pointValuationSubalgebra hc)

theorem toFun_algebraMap_eq_valuation {j : ℕ} (F : EquivariantVarietyWithBoundary g.vE K j) {z : SeminormPoint g.vE K} (hz : z ∈ F.normalizedTube) (c : g.Eb) :
    z.v (algebraMap g.Eb K c) = ((g.vE c : ℝ≥0) : ℝ) := by
  rcases z.triv with ht | ht
  · exact ht c
  · exfalso
    obtain ⟨⟨-, -, R0, hR0, hc0⟩, hn⟩ := hz
    have hϖ0 : F.ϖ ≠ 0 := by
      intro h0
      have := F.nrm
      rw [h0, map_zero] at this
      exact (Real.exp_pos (-1)).ne' (by simpa using this.symm)
    have hv1 : z.v (algebraMap g.Eb K F.ϖ) = 1 := ht _ hϖ0
    have hG : IsGreatest {t | ∃ R ∈ F.X, z.HasCenter R ∧ ∃ f ∈ F.π R, t = z.v f} 1 := by
      refine ⟨⟨R0, hR0, hc0, algebraMap g.Eb K F.ϖ, ?_, hv1.symm⟩, ?_⟩
      · rw [F.const R0 hR0]; exact Submodule.subset_span rfl
      · rintro t ⟨R', hR', hc', f, hf, rfl⟩
        rw [F.const R' hR'] at hf
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
        have hϖR : algebraMap g.Eb K F.ϖ ∈ R' := by
          have hle : g.vE F.ϖ ≤ 1 := by
            have := F.nrm
            have h2 : ((g.vE F.ϖ : ℝ≥0) : ℝ) ≤ 1 := by
              rw [this]; exact (Real.exp_le_one_iff).2 (by norm_num)
            exact_mod_cast h2
          exact R'.algebraMap_mem (⟨F.ϖ, hle⟩ : g.vE.integer)
        show z.v ((a : K) * algebraMap g.Eb K F.ϖ) ≤ 1
        rw [z.mul _ (hc'.1 a.2) _ (hc'.1 hϖR), hv1, mul_one]
        exact (hc'.2 _ a.2).1
    have h1 : idealNorm F.X F.π z = 1 := hG.csSup_eq
    rw [h1] at hn
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero] at this
    linarith

theorem uniformizerForm_mem_functionFieldForm_subalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ S :=
  S.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

theorem isInClosedFiber_of_mem_normalizedTube {j : ℕ} (F : EquivariantVarietyWithBoundary g.vE K j) {L : FunctionFieldForm g K} {z : SeminormPoint g.vE K} (hz : z ∈ F.normalizedTube) {S : Subalgebra L.valuation.integer L.FormField}
    (hc : IsCenterInFunctionFieldForm L z S) : IsInClosedFiber L S := by
  refine (hc _ (uniformizerForm_mem_functionFieldForm_subalgebra L S)).2.2.1 ?_
  have e : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ := L.compat L.subfieldUniformizer
  rw [e, toFun_algebraMap_eq_valuation F hz]
  exact_mod_cast L.lt

end Desingularization.SemistableReduction.LevelIdeals
