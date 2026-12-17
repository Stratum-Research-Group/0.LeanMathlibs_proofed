import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelMonoid
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

private theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_algebraMap (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ :=
  (L.base L.ϖ L.mem).choose_spec

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_algebraMap_carrier_uniformizer (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ :=
  (L.base L.ϖ L.mem).choose_spec

private theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.formUniformizer_nonzero (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.formUniformizer ≠ 0 := by
  intro h
  have := L.embedding_formUniformizer_eq_algebraMap
  rw [h, map_zero] at this
  exact L.ne ((algebraMap g.Eb K).injective (by rw [← this, map_zero]))

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.formUniformizer_ne_zero (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.formUniformizer ≠ 0 := L.formUniformizer_nonzero

noncomputable def levelCoordinates (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) :
    Fin (r + 1) → L.formFieldˣ :=
  Fin.snoc (α := fun _ => L.formFieldˣ)
    (fun i => Units.mk0 (he i).choose (by
      intro h; have := (he i).choose_spec; rw [h, map_zero] at this; exact (e i).ne_zero this.symm))
    (Units.mk0 L.formUniformizer L.formUniformizer_nonzero)

theorem embedding_levelCoordinates_castSucc (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) (i : Fin r) :
    L.incl (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he (Fin.castSucc i) : L.formField) = e i := by
  simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates, Fin.snoc_castSucc, Units.val_mk0]; exact (he i).choose_spec

theorem levelCoordinates_last (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ Set.range L.incl) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he (Fin.last r) : L.formField) = L.formUniformizer := by
  simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates]

theorem exists_radical_uniformizerIdeal_eq_radical_monomial (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {r m : ℕ} (e : Fin r → Kˣ)
    (he : ∀ i, (e i : K) ∈ Set.range L.incl) (τ : Fin m → Fin r → ℤ) :
    ∃ a₀ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, (∀ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, ∃ n : ℕ, n • a₀ - a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) ∧
      Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) =
        Desingularization.LogRegularModels.radical (L.comapSubalgebra R) {((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ a₀ i : L.formFieldˣ) : L.formField)} := by
  refine ⟨Pi.single (Fin.last r) 1, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.single_last_mem_levelMonoid τ, fun a _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_nsmul_single_last_sub_mem_levelMonoid τ a, ?_⟩
  have hp : ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L e he i ^ (Pi.single (Fin.last r) (1 : ℤ) : Fin (r + 1) → ℤ) i : L.formFieldˣ) : L.formField) = L.formUniformizer := by
    rw [Finset.prod_eq_single (Fin.last r)]
    · simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates]
    · intro b _ hb; simp [hb]
    · simp
  rw [hp]
  simp only [Desingularization.LogRegularModels.radical, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.uniformizerIdeal, Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

theorem isUnitIn_comapSubalgebra_of_isUnitIn_embedding (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.formField} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl y)) :
    Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) y :=
  ⟨h.1, fun h0 => h.2.1 (by rw [h0, map_zero]), by show L.incl y⁻¹ ∈ R; rw [map_inv₀]; exact h.2.2⟩

theorem isUnitIn_embedding_of_isUnitIn_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.formField} (h : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) y) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl y) :=
  ⟨h.1, fun h0 => h.2.1 (L.incl.injective (by rw [h0, map_zero])),
    by have := h.2.2; rw [← map_inv₀]; exact this⟩

theorem mem_nonUnits_of_embedding_mem_nonunitsIn (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.formField} (h : L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    y ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) :=
  ⟨h.1, fun hu => h.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra L R hu)⟩

theorem isPrimitive_map {σ : Type} (p : MvPolynomial σ kk) (hp : p ≠ 0) :
    Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE (MvPolynomial.map (algebraMap kk g.Eb) p) := by
  refine ⟨fun m => by rw [MvPolynomial.coeff_map]; exact g.valuation_algebraMap_le_one _, ?_⟩
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hp
  exact ⟨m, by rw [MvPolynomial.coeff_map]; exact g.triv _ hm⟩

theorem embedding_aeval (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {σ : Type} (x : σ → L.formField) (p : MvPolynomial σ kk) :
    L.incl (MvPolynomial.aeval x p) =
      MvPolynomial.aeval (fun i => L.incl (x i)) (MvPolynomial.map (algebraMap kk g.Eb) p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1
  ext c
  simp [L.compat]

theorem isUnitIn_aeval_of_isResidueTranscendenceBasis (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {d : ℕ} (W : Fin d → K) (Ws : Fin d → L.formField)
    (hWs : ∀ i, L.incl (Ws i) = W i) (hR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsResidueTranscendenceBasis R W) :
    ∀ p : MvPolynomial (Fin d) kk, p ≠ 0 → Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) (MvPolynomial.aeval Ws p) := by
  intro p hp
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_aeval]
  have e : (fun i => L.incl (Ws i)) = W := funext hWs
  rw [e]
  exact hR.1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isPrimitive_map p hp)

theorem algebraMap_mem_nonunitsIn_of_valuation_lt_one (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) {c : g.Eb} (hc : g.vE c < 1) :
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

theorem aeval_mem_nonunitsIn_of_valuation_coeff_lt_one (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ R)
    (p : MvPolynomial σ g.Eb) (hp : ∀ m, g.vE (p.coeff m) < 1) :
    MvPolynomial.aeval x p ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hM⟩ := hI
  rw [← hM, SetLike.mem_coe, p.as_sum, map_sum]
  refine M.sum_mem fun m _ => ?_
  rw [MvPolynomial.aeval_monomial]
  have hc : algebraMap g.Eb K (p.coeff m) ∈ M := by
    rw [← SetLike.mem_coe, hM]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonunitsIn_of_valuation_lt_one R hV (hp m)
  have hmon : (m.prod fun i k => x i ^ k) ∈ R := by
    unfold Finsupp.prod
    exact Subalgebra.prod_mem R (fun i _ => Subalgebra.pow_mem R (hx i) _)
  have := M.smul_mem (⟨_, hmon⟩ : R) hc
  rw [Subalgebra.smul_def, smul_eq_mul] at this
  simpa [mul_comm] using this

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
