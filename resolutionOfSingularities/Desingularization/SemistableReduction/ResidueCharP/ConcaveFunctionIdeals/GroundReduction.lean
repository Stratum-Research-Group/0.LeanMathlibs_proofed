import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem valuation_le_one_and_eq_one_of_sub_lt_one {x c : g.Eb} (h : g.vE (x - c) < 1) : (g.vE x ≤ 1 → g.vE c ≤ 1) ∧ (g.vE x = 1 → g.vE c = 1) := by
  have hc : c = x - (x - c) := by ring
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hc]; exact (g.vE.map_sub _ _).trans (max_le hx h.le)
  · rw [hc, g.vE.map_sub_eq_of_lt_left (by rw [hx]; exact h)]; exact hx

theorem DiscreteSubfieldOver.exists_coeff_sub_lt_one_of_coeff_le_one (L : DiscreteSubfield g) {σ : Type} (P : MvPolynomial σ g.Eb) (hP : ∀ m, g.vE (P.coeff m) ≤ 1) :
    ∃ P₀ : MvPolynomial σ L.E, (∀ m, L.valuation (P₀.coeff m) ≤ 1) ∧ (∀ m, g.vE (P.coeff m - ((P₀.coeff m : L.E) : g.Eb)) < 1) ∧
      (Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE P → Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive L.valuation P₀) := by
  classical
  choose c hc hcl using fun m => g.full (P.coeff m) (hP m)
  let P₀ : MvPolynomial σ L.E := ∑ m ∈ P.support, MvPolynomial.monomial m (⟨c m, L.le (hc m)⟩ : L.E)
  have hco : ∀ m, ((P₀.coeff m : L.E) : g.Eb) = if m ∈ P.support then c m else 0 := by
    intro m
    simp only [P₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' P.support m]
    split_ifs <;> rfl
  have hd : ∀ m, g.vE (P.coeff m - ((P₀.coeff m : L.E) : g.Eb)) < 1 := by
    intro m
    rw [hco]
    split_ifs with h
    · exact hcl m
    · rw [MvPolynomial.notMem_support_iff.1 h]; simp
  refine ⟨P₀, fun m => (valuation_le_one_and_eq_one_of_sub_lt_one (hd m)).1 (hP m), hd, fun hp => ⟨fun m => (valuation_le_one_and_eq_one_of_sub_lt_one (hd m)).1 (hP m), ?_⟩⟩
  obtain ⟨m, hm⟩ := hp.2
  exact ⟨m, (valuation_le_one_and_eq_one_of_sub_lt_one (hd m)).2 hm⟩

noncomputable def DiscreteSubfieldOver.mapToGround (L : DiscreteSubfield g) {σ : Type} (q : MvPolynomial σ L.E) : MvPolynomial σ g.Eb := MvPolynomial.map L.E.subtype q

theorem DiscreteSubfieldOver.coeff_mapToGround (L : DiscreteSubfield g) {σ : Type} (q : MvPolynomial σ L.E) (m : σ →₀ ℕ) : (L.mapToGround q).coeff m = ((q.coeff m : L.E) : g.Eb) := by
  unfold DiscreteSubfieldOver.mapToGround; rw [MvPolynomial.coeff_map]; rfl

theorem DiscreteSubfieldOver.isPrimitive_mapToGround (L : DiscreteSubfield g) {σ : Type} {q : MvPolynomial σ L.E} (h : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive L.valuation q) : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE (L.mapToGround q) := by
  refine ⟨fun m => by rw [L.coeff_mapToGround]; exact h.1 m, ?_⟩
  obtain ⟨m, hm⟩ := h.2
  exact ⟨m, by rw [L.coeff_mapToGround]; exact hm⟩
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_valuedField_mem_subalgebra (R : Subalgebra g.vE.integer K) {e : g.Eb} (he : g.vE e ≤ 1) : algebraMap g.Eb K e ∈ R :=
  R.algebraMap_mem (⟨e, he⟩ : g.vE.integer)

theorem isUnitIn_restrictSubalgebra_of_inclusion_isUnitIn (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.FormField} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl y)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) y :=
  ⟨h.1, fun h0 => h.2.1 (by rw [h0, map_zero]), by show L.incl y⁻¹ ∈ R; rw [map_inv₀]; exact h.2.2⟩

theorem isUnitIn_inclusion_of_isUnitIn_restrictSubalgebra_apply (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.FormField} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) y) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl y) :=
  ⟨h.1, fun h0 => h.2.1 (L.incl.injective (by rw [h0, map_zero])),
    by have := h.2.2; rw [← map_inv₀]; exact this⟩

theorem mem_nonunitsIn_restrictSubalgebra_of_inclusion_mem_nonunitsIn (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.FormField} (h : L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) :=
  ⟨h.1, fun hu => h.2 (isUnitIn_inclusion_of_isUnitIn_restrictSubalgebra_apply L R hu)⟩

theorem inclusion_mem_nonunitsIn_of_mem_nonunitsIn_restrictSubalgebra (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.FormField} (h : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R)) :
    L.incl y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  ⟨h.1, fun hu => h.2 (isUnitIn_restrictSubalgebra_of_inclusion_isUnitIn L R hu)⟩

theorem inclusion_aeval (L : FunctionFieldForm g K) {σ : Type} (x : σ → L.FormField) (p : MvPolynomial σ L.E) :
    L.incl (MvPolynomial.aeval x p) = MvPolynomial.aeval (fun i => L.incl (x i)) (L.toDiscreteSubfieldOver.mapToGround p) := by
  unfold DiscreteSubfieldOver.mapToGround
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1
  ext c
  simp [L.compat]

theorem algebraMap_mem_nonunitsIn_of_isVertical_of_lt_one (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) {c : g.Eb} (hc : g.vE c < 1) :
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

theorem aeval_mem_nonunitsIn_of_coeff_lt_one (R : Subalgebra g.vE.integer K) (hV : IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ R)
    (p : MvPolynomial σ g.Eb) (hp : ∀ m, g.vE (p.coeff m) < 1) :
    MvPolynomial.aeval x p ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hM⟩ := hI
  rw [← hM, SetLike.mem_coe, p.as_sum, map_sum]
  refine M.sum_mem fun m _ => ?_
  rw [MvPolynomial.aeval_monomial]
  have hc : algebraMap g.Eb K (p.coeff m) ∈ M := by
    rw [← SetLike.mem_coe, hM]; exact algebraMap_mem_nonunitsIn_of_isVertical_of_lt_one R hV (hp m)
  have hmon : (m.prod fun i k => x i ^ k) ∈ R := by
    unfold Finsupp.prod
    exact Subalgebra.prod_mem R (fun i _ => Subalgebra.pow_mem R (hx i) _)
  have := M.smul_mem (⟨_, hmon⟩ : R) hc
  rw [Subalgebra.smul_def, smul_eq_mul] at this
  simpa [mul_comm] using this

theorem aeval_sub_inclusion_aeval_mem_nonunitsIn (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {σ : Type} (W₁ : σ → L.FormField) (hW : ∀ i, W₁ i ∈ L.restrictSubalgebra R)
    (P : MvPolynomial σ g.Eb) (P₀ : MvPolynomial σ L.E) (hd : ∀ m, g.vE (P.coeff m - ((P₀.coeff m : L.E) : g.Eb)) < 1) :
    MvPolynomial.aeval (fun i => L.incl (W₁ i)) P - L.incl (MvPolynomial.aeval W₁ P₀) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  rw [inclusion_aeval, ← map_sub]
  refine aeval_mem_nonunitsIn_of_coeff_lt_one R hV hI _ hW _ fun m => ?_
  rw [MvPolynomial.coeff_sub, DiscreteSubfieldOver.coeff_mapToGround]; exact hd m
end

end Desingularization.SemistableReduction.LevelIdeals
