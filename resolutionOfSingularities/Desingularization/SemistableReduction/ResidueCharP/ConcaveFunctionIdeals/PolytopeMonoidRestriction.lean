import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.BaseChangeSubalgebraApproximation
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def mapSubtypeVertices (L : FunctionFieldForm g K) {r m : ℕ} (t' : Fin m → Fin r → L.Eˣ) : Fin m → Fin r → g.Ebˣ :=
  fun s i => Units.map (L.E.subtype : L.E →* g.Eb) (t' s i)

noncomputable def mapInclUnits (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) : Fin r → Kˣ :=
  fun i => Units.map (L.incl : L.FormField →* K) (e' i)

theorem prod_zpow_mapSubtypeVertices (L : FunctionFieldForm g K) {r m : ℕ} (t' : Fin m → Fin r → L.Eˣ) (s : Fin m) (a : Fin r → ℤ) :
    ((∏ i, mapSubtypeVertices L t' s i ^ a i : g.Ebˣ) : g.Eb) = (((∏ i, t' s i ^ a i : L.Eˣ) : L.E) : g.Eb) := by
  simp only [mapSubtypeVertices, ← map_zpow, ← map_prod, Units.coe_map]
  rfl

theorem prod_zpow_mapInclUnits (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (a : Fin r → ℤ) :
    ((∏ i, mapInclUnits L e' i ^ a i : Kˣ) : K) = L.incl ((∏ i, e' i ^ a i : L.FormFieldˣ) : L.FormField) := by
  simp only [mapInclUnits, ← map_zpow, ← map_prod, Units.coe_map]
  rfl

theorem coe_mem_polytopeMonoid_mapSubtypeVertices_iff (L : FunctionFieldForm g K) {r m : ℕ} (t' : Fin m → Fin r → L.Eˣ) (c : L.E) (a : Fin r → ℤ) :
    ((c : g.Eb), a) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (mapSubtypeVertices L t') ↔ (c, a) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t' := by
  refine forall_congr' fun s => ?_
  show g.vE ((c : g.Eb) * _) ≤ 1 ↔ g.vE ((c * ((∏ i, t' s i ^ a i : L.Eˣ) : L.E) : L.E) : g.Eb) ≤ 1
  rw [prod_zpow_mapSubtypeVertices]
  rfl

theorem monomialTerm_mapInclUnits (L : FunctionFieldForm g K) {r : ℕ} (e' : Fin r → L.FormFieldˣ) (c : L.E) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (mapInclUnits L e') ((c : g.Eb), a) = L.incl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e' (c, a)) := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm
  rw [map_mul, L.compat, prod_zpow_mapInclUnits]

theorem exists_polytopeMonoid_coeff_dominating (L : FunctionFieldForm g K) {r m : ℕ} (t' : Fin m → Fin r → L.Eˣ) (s0 : Fin m) (a : Fin r → ℤ) :
    ∃ c₀ : L.E, c₀ ≠ 0 ∧ (c₀, a) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t' ∧
      ∀ c : g.Eb, (c, a) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (mapSubtypeVertices L t') → g.vE (c / (c₀ : g.Eb)) ≤ 1 := by
  obtain ⟨s1, -, hs1⟩ := Finset.exists_max_image Finset.univ (fun s => L.valuation ((∏ i, t' s i ^ a i : L.Eˣ) : L.E)) ⟨s0, Finset.mem_univ _⟩
  refine ⟨(((∏ i, t' s1 i ^ a i : L.Eˣ)⁻¹ : L.Eˣ) : L.E), Units.ne_zero _, fun s => ?_, fun c hc => ?_⟩
  · show L.valuation ((((∏ i, t' s1 i ^ a i : L.Eˣ)⁻¹ : L.Eˣ) : L.E) * ((∏ i, t' s i ^ a i : L.Eˣ) : L.E)) ≤ 1
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀]
    have hpos : 0 < L.valuation ((∏ i, t' s1 i ^ a i : L.Eˣ) : L.E) := by
      rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact Units.ne_zero _
    exact (inv_mul_le_one₀ hpos).2 (hs1 s (Finset.mem_univ _))
  · have h := hc s1
    have h2 : c / ((((∏ i, t' s1 i ^ a i : L.Eˣ)⁻¹ : L.Eˣ) : L.E) : g.Eb) = c * ((∏ i, mapSubtypeVertices L t' s1 i ^ a i : g.Ebˣ) : g.Eb) := by
      rw [prod_zpow_mapSubtypeVertices, Units.val_inv_eq_inv_val, Subfield.coe_inv, div_inv_eq_mul]
    rw [h2]; exact h

theorem inv_mem_polytopeMonoid_of_mapSubtypeVertices (L : FunctionFieldForm g K) {r m : ℕ} (t' : Fin m → Fin r → L.Eˣ) {c : g.Eb} {c₀ : L.E} (hc : c ≠ 0) (hc₀ : c₀ ≠ 0)
    (h : g.vE (c / (c₀ : g.Eb)) ≤ 1) {b : Fin r → ℤ} (hb : (c⁻¹, b) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (mapSubtypeVertices L t')) :
    (c₀⁻¹, b) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t' := by
  rw [← coe_mem_polytopeMonoid_mapSubtypeVertices_iff]
  intro s
  have h0 : (c₀ : g.Eb) ≠ 0 := fun h => hc₀ (Subtype.ext h)
  have h1 : ((c₀⁻¹ : L.E) : g.Eb) * ((∏ i, mapSubtypeVertices L t' s i ^ b i : g.Ebˣ) : g.Eb) =
      (c / (c₀ : g.Eb)) * (c⁻¹ * ((∏ i, mapSubtypeVertices L t' s i ^ b i : g.Ebˣ) : g.Eb)) := by
    rw [Subfield.coe_inv]; field_simp
  show g.vE (((c₀⁻¹ : L.E) : g.Eb) * _) ≤ 1
  rw [h1, map_mul]
  exact mul_le_one' h (hb s)

theorem exists_sameLogCoord_of_restrict (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hdim : Algebra.trdeg L.E L.FormField = Algebra.trdeg g.Eb K)
    (C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (L.restrictSubalgebra R) (L.uniformizerIdeal (L.restrictSubalgebra R))) (hm : 0 < C'.m) :
    ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (groundConstantIdealOnBase g K R), SameLogCoord L C C' := by
  classical
  obtain ⟨M, hM⟩ := hI
  have hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨M, hM⟩
  have memM : ∀ x, x ∈ M ↔ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := fun x => by rw [← hM]; rfl
  let s0 : Fin C'.m := ⟨0, hm⟩
  have hgenN : ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation C'.t, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation C'.t →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C'.e q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := fun q h1 h2 h3 => by
    rw [C'.maxl]; exact Submodule.subset_span (Or.inl ⟨q, h1, h2, h3, rfl⟩)
  have hyN : ∀ i, C'.y i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) := fun i => by
    rw [C'.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hW₁S : ∀ i, C'.W i ∈ L.restrictSubalgebra R := fun i => by
    have hp : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive L.valuation (MvPolynomial.X i : MvPolynomial (Fin C'.d) L.E) := by
      refine ⟨fun n => ?_, ⟨Finsupp.single i 1, ?_⟩⟩
      · rw [MvPolynomial.coeff_X']; split_ifs <;> simp
      · rw [MvPolynomial.coeff_X]; simp
    have := (C'.res.1 (MvPolynomial.X i) hp).1
    simpa using this
  have hsmallM : ∀ w ∈ Submodule.span R (smallConstants g K), w ∈ M := fun w hw => (memM w).2 (mem_nonunitsIn_of_mem_span_smallConstants R hV hI hw)
  refine ⟨{
    r := C'.r, c := C'.c, d := C'.d, m := C'.m
    e := mapInclUnits L C'.e
    t := mapSubtypeVertices L C'.t
    y := fun i => L.incl (C'.y i)
    W := fun i => L.incl (C'.W i)
    hor := fun h0 => absurd hm (by omega)
    sharp := ?_
    maxl := ?_
    res := ⟨?_, ?_⟩
    sep := ?_
    dim := ?_
    bdry := ⟨g.π, g.π_ne, g.π_lt, ?_⟩ }, rfl, rfl, rfl, rfl, fun i => rfl, fun s i => rfl, fun i => rfl, fun i => rfl⟩
  · intro q hq hq1 hq'
    obtain ⟨c₀, hc₀, hc₀Q, hle⟩ := exists_polytopeMonoid_coeff_dominating L C'.t s0 q.2
    exact C'.sharp (c₀, q.2) hc₀Q hc₀ (inv_mem_polytopeMonoid_of_mapSubtypeVertices L C'.t hq1 hc₀ (hle q.1 hq) hq')
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨x₀, hx₀, hw⟩ := exists_restrict_nonunit_sub_mem_span_smallConstants L R hV hP hI hx
      have hx' : x = (x - L.incl x₀) + L.incl x₀ := by ring
      rw [hx']
      refine Submodule.add_mem _ ?_ ?_
      · refine (Submodule.span_le).2 ?_ hw
        rintro _ ⟨c', hc', rfl⟩
        by_cases hc0 : c' = 0
        · rw [hc0, map_zero]; exact Submodule.zero_mem _
        · refine Submodule.subset_span (Or.inl ⟨(c', 0), ?_, hc0, ?_, ?_⟩)
          · intro s; simpa using hc'.le
          · intro h; have := h s0
            simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at this
            have h2 : 1 < (g.vE c')⁻¹ := (one_lt_inv₀ (by rw [pos_iff_ne_zero, Ne, map_eq_zero]; exact hc0)).2 hc'
            exact absurd this (not_le.2 h2)
          · simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm]
      · rw [C'.maxl] at hx₀
        clear hw hx' hx
        induction hx₀ using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨q, hq, hq0, hq', rfl⟩ | ⟨i, rfl⟩
          · refine Submodule.subset_span (Or.inl ⟨((q.1 : g.Eb), q.2), (coe_mem_polytopeMonoid_mapSubtypeVertices_iff L C'.t q.1 q.2).2 hq,
              fun h => hq0 (Subtype.ext h), fun h => hq' ((coe_mem_polytopeMonoid_mapSubtypeVertices_iff L C'.t q.1⁻¹ (-q.2)).1 h), (monomialTerm_mapInclUnits L C'.e q.1 q.2).symm⟩)
          · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
        | zero => rw [map_zero]; exact Submodule.zero_mem _
        | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul a b _ hb =>
          rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
          exact Submodule.smul_mem _ (⟨L.incl a, a.2⟩ : R) hb
    · rw [← hM]
      refine (Submodule.span_le (p := M)).2 ?_
      rintro f (⟨q, hq, hq1, hq', rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨c₀, hc₀, hc₀Q, hle⟩ := exists_polytopeMonoid_coeff_dominating L C'.t s0 q.2
        by_cases h0 : (c₀⁻¹, -q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation C'.t
        · have hq2 : q.2 = 0 := C'.sharp (c₀, q.2) hc₀Q hc₀ h0
          have hlt : g.vE q.1 < 1 := by
            by_contra hge
            apply hq'
            intro s
            rw [hq2]
            simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀]
            exact inv_le_one_of_one_le₀ (not_lt.1 hge)
          have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (mapInclUnits L C'.e) q = algebraMap g.Eb K q.1 := by
            unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm; rw [hq2]; simp
          rw [SetLike.mem_coe, this, memM]; exact algebraMap_mem_nonunitsIn_of_isVertical_of_lt_one R hV hlt
        · have h1 := (memM _).2 (inclusion_mem_nonunitsIn_of_mem_nonunitsIn_restrictSubalgebra L R (hgenN (c₀, q.2) hc₀Q hc₀ h0))
          have h2 := M.smul_mem (⟨algebraMap g.Eb K (q.1 / (c₀ : g.Eb)), algebraMap_valuedField_mem_subalgebra R (hle q.1 hq)⟩ : R) h1
          rw [Subalgebra.smul_def, smul_eq_mul, ← monomialTerm_mapInclUnits] at h2
          have h00 : (c₀ : g.Eb) ≠ 0 := fun h => hc₀ (Subtype.ext h)
          have h3 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (mapInclUnits L C'.e) q =
              algebraMap g.Eb K (q.1 / (c₀ : g.Eb)) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (mapInclUnits L C'.e) ((c₀ : g.Eb), q.2) := by
            unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm
            rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ h00]
          rw [SetLike.mem_coe, h3]; exact h2
      · exact (memM _).2 (inclusion_mem_nonunitsIn_of_mem_nonunitsIn_restrictSubalgebra L R (hyN i))
  · intro P hPp
    obtain ⟨P₀, -, hd, hpr⟩ := L.toDiscreteSubfieldOver.exists_coeff_sub_lt_one_of_coeff_le_one P hPp.1
    have h1 := aeval_sub_inclusion_aeval_mem_nonunitsIn L R hV hI C'.W hW₁S P P₀ hd
    have h2 := isUnitIn_inclusion_of_isUnitIn_restrictSubalgebra_apply L R (C'.res.1 _ (hpr hPp))
    refine isUnitIn_of_sub_mem_nonunitsIn R hI ?_ h2 h1
    have := R.add_mem h1.1 h2.1
    rwa [sub_add_cancel] at this
  · intro f hf
    obtain ⟨f₀, hf₀, hw⟩ := exists_restrict_sub_mem_span_smallConstants L R hP hf
    obtain ⟨q₀, hq0, hqN⟩ := C'.res.2 f₀ hf₀
    refine ⟨L.toDiscreteSubfieldOver.mapToGround q₀, L.toDiscreteSubfieldOver.isPrimitive_mapToGround hq0, ?_⟩
    exact mem_nonunitsIn_of_sub_mem_nonunitsIn R hI (inclusion_mem_nonunitsIn_of_mem_nonunitsIn_restrictSubalgebra L R hqN)
      ((memM _).1 (aeval_optionElim_sub_inclusion_mem L R M C'.W hW₁S hf hf₀ (hsmallM _ hw) q₀ hq0.1))
  · intro f hf
    obtain ⟨f₀, hf₀, hw⟩ := exists_restrict_sub_mem_span_smallConstants L R hP hf
    obtain ⟨q₀, hq0, hq1, hq2⟩ := C'.sep f₀ hf₀
    refine ⟨L.toDiscreteSubfieldOver.mapToGround q₀, fun n => by rw [DiscreteSubfieldOver.coeff_mapToGround]; exact hq0 n, ?_, ?_⟩
    · exact mem_nonunitsIn_of_sub_mem_nonunitsIn R hI (inclusion_mem_nonunitsIn_of_mem_nonunitsIn_restrictSubalgebra L R hq1)
        ((memM _).1 (aeval_optionElim_sub_inclusion_mem L R M C'.W hW₁S hf hf₀ (hsmallM _ hw) q₀ hq0))
    · have hpd : MvPolynomial.pderiv none (L.toDiscreteSubfieldOver.mapToGround q₀) = L.toDiscreteSubfieldOver.mapToGround (MvPolynomial.pderiv none q₀) := by
        unfold DiscreteSubfieldOver.mapToGround; rw [MvPolynomial.pderiv_map]
      rw [hpd]
      have hq0' : ∀ n, L.valuation ((MvPolynomial.pderiv none q₀).coeff n) ≤ 1 := by
        intro n
        rw [MvPolynomial.coeff_pderiv, map_mul]
        refine mul_le_one' (hq0 _) ?_
        have hn : ∀ k : ℕ, L.valuation (k : L.E) ≤ 1 := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [Nat.cast_succ]; exact (L.valuation.map_add _ _).trans (max_le ih (by simp))
        exact_mod_cast hn (n none + 1)
      have h1 := (memM _).1 (aeval_optionElim_sub_inclusion_mem L R M C'.W hW₁S hf hf₀ (hsmallM _ hw) (MvPolynomial.pderiv none q₀) hq0')
      have h2 := isUnitIn_inclusion_of_isUnitIn_restrictSubalgebra_apply L R hq2
      refine isUnitIn_of_sub_mem_nonunitsIn R hI ?_ h2 h1
      have := R.add_mem h1.1 h2.1
      rwa [sub_add_cancel] at this
  · rw [← hdim]; exact C'.dim
  · unfold groundConstantIdealOnBase Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
    rw [Submodule.span_eq]
end

end Desingularization.SemistableReduction.LevelIdeals
