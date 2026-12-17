import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelMonoid
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem FunctionFieldForm.inclusion_uniformizerForm_eq (L : FunctionFieldForm g K) : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ :=
  L.compat L.subfieldUniformizer

theorem FunctionFieldForm.inclusion_uniformizerForm_eq_algebraMap (L : FunctionFieldForm g K) : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ :=
  L.compat L.subfieldUniformizer

private theorem FunctionFieldForm.uniformizerForm_ne (L : FunctionFieldForm g K) : L.uniformizerForm ≠ 0 := by
  intro h
  have := L.inclusion_uniformizerForm_eq
  rw [h, map_zero] at this
  exact L.ne ((algebraMap g.Eb K).injective (by rw [← this, map_zero]))

theorem FunctionFieldForm.uniformizerForm_ne_zero (L : FunctionFieldForm g K) : L.uniformizerForm ≠ 0 := L.uniformizerForm_ne

noncomputable def levelCoordsOfMemRange (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) :
    Fin (r + 1) → L.FormFieldˣ :=
  Fin.snoc (α := fun _ => L.FormFieldˣ)
    (fun i => Units.mk0 (he i).choose (by
      intro h; have := (he i).choose_spec; rw [h, map_zero] at this; exact (e i).ne_zero this.symm))
    (Units.mk0 L.uniformizerForm L.uniformizerForm_ne)

theorem inclusion_levelCoordsOfMemRange_castSucc (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (i : Fin r) :
    L.incl (levelCoordsOfMemRange L e he (Fin.castSucc i) : L.FormField) = e i := by
  simp only [levelCoordsOfMemRange, Fin.snoc_castSucc, Units.val_mk0]; exact (he i).choose_spec

theorem levelCoordsOfMemRange_last (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) :
    (levelCoordsOfMemRange L e he (Fin.last r) : L.FormField) = L.uniformizerForm := by
  simp [levelCoordsOfMemRange]

theorem isUnitIn_restrictSubalgebra_of_isUnitIn_inclusion (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.FormField} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl y)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) y :=
  ⟨h.1, fun h0 => h.2.1 (by rw [h0, map_zero]), by show L.incl y⁻¹ ∈ R; rw [map_inv₀]; exact h.2.2⟩

theorem isUnitIn_inclusion_of_isUnitIn_restrict (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.FormField} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) y) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl y) :=
  ⟨h.1, fun h0 => h.2.1 (L.incl.injective (by rw [h0, map_zero])),
    by have := h.2.2; rw [← map_inv₀]; exact this⟩

theorem mem_nonunitsIn_restrictSubalgebra_of_inclusion_mem (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.FormField} (h : L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) :=
  ⟨h.1, fun hu => h.2 (isUnitIn_inclusion_of_isUnitIn_restrict L R hu)⟩

theorem algebraMap_mem_nonunitsIn_of_isVertical_of_valuation_lt_one (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) {c : g.Eb} (hc : g.vE c < 1) :
    algebraMap g.Eb K c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  refine ⟨R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer), ?_⟩
  rintro ⟨_, hc0, hci⟩
  have hc0' : c ≠ 0 := by rintro rfl; exact hc0 (map_zero _)
  have hπpos : 0 < g.vE g.π := by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact g.π_ne
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hπpos hc
  set w : g.Eb := c ^ N / g.π with hw
  have hw1 : g.vE w ≤ 1 := by
    rw [hw, map_div₀, map_pow]; exact (div_le_one₀ hπpos).mpr hN.le
  have hwR : algebraMap g.Eb K w ∈ R := R.algebraMap_mem (⟨w, hw1⟩ : g.vE.integer)
  have hcN : (algebraMap g.Eb K c)⁻¹ ^ N ∈ R := R.pow_mem hci N
  have hinv : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K w * (algebraMap g.Eb K c)⁻¹ ^ N := by
    rw [hw, map_div₀, map_pow, inv_pow]
    field_simp
  apply hV.2
  refine ⟨hV.1, fun h => g.π_ne ((algebraMap g.Eb K).injective (by rw [h, map_zero])), ?_⟩
  rw [hinv]; exact R.mul_mem hwR hcN

end
end Desingularization.SemistableReduction.LevelIdeals
