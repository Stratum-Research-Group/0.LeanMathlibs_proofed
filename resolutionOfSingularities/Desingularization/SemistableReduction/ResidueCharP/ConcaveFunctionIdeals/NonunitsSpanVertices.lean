import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ExtendedMaximalIdeal
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem map_prod_zpow_units {A B : Type*} [Field A] [Field B] (φ : A →+* B) {r : ℕ} (e : Fin r → Aˣ) (e₂ : Fin r → Bˣ)
    (h : ∀ i, φ (e i) = e₂ i) (a : Fin r → ℤ) : φ ((∏ i, e i ^ a i : Aˣ) : A) = ((∏ i, e₂ i ^ a i : Bˣ) : B) := by
  have hu : ∀ i, Units.map (φ : A →* B) (e i) = e₂ i := fun i => Units.ext (h i)
  have h2 : Units.map (φ : A →* B) (∏ i, e i ^ a i) = ∏ i, e₂ i ^ a i := by
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, hu]
  rw [← h2]; rfl

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K) {r m : ℕ} {e : Fin r → Kˣ} {e' : Fin r → L.FormFieldˣ} {t : Fin m → Fin r → g.Ebˣ} {t' : Fin m → Fin r → L.Eˣ}

theorem mem_polytopeMonoid_iff_coe (ht : ∀ s i, ((t' s i : L.E) : g.Eb) = t s i) (q : L.E × (Fin r → ℤ)) :
    q ∈ polytopeMonoid L.valuation t' ↔ ((q.1 : g.Eb), q.2) ∈ polytopeMonoid g.vE t := by
  unfold polytopeMonoid
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun s => ?_
  rw [← map_prod_zpow_units L.E.subtype (t' s) (t s) (ht s) q.2]
  rfl

theorem inclusion_monomialTerm (he : ∀ i, L.incl (e' i) = e i) (q : L.E × (Fin r → ℤ)) :
    L.incl (monomialTerm e' q) = monomialTerm e ((q.1 : g.Eb), q.2) := by
  unfold monomialTerm
  rw [map_mul, L.compat, map_prod_zpow_units L.incl e' e he]

theorem eq_mul_or_valuation_lt_one_of_not_inv_mem_polytopeMonoid (ht : ∀ s i, ((t' s i : L.E) : g.Eb) = t s i) (hm : 0 < m)
    (sharp : ∀ q ∈ polytopeMonoid g.vE t, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∈ polytopeMonoid g.vE t → q.2 = 0)
    (c : g.Eb) (a : Fin r → ℤ) (hq : (c, a) ∈ polytopeMonoid g.vE t) (hc : c ≠ 0) (hq' : (c⁻¹, -a) ∉ polytopeMonoid g.vE t) :
    (∃ (c₀ : L.E) (u : g.Eb), g.vE u ≤ 1 ∧ (c₀, a) ∈ polytopeMonoid L.valuation t' ∧ c₀ ≠ 0 ∧ (c₀⁻¹, -a) ∉ polytopeMonoid L.valuation t' ∧ c = u * c₀) ∨
      (a = 0 ∧ g.vE c < 1) := by
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s => L.valuation ((∏ i, t' s i ^ a i : L.Eˣ) : L.E)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set T : L.Eˣ := ∏ i, t' s₀ i ^ a i with hT
  have hTCoeEqProd : ((T : L.E) : g.Eb) = ((∏ i, t s₀ i ^ a i : g.Ebˣ) : g.Eb) := map_prod_zpow_units L.E.subtype (t' s₀) (t s₀) (ht s₀) a
  have h0 : ((T⁻¹ : L.Eˣ) : L.E) ≠ 0 := Units.ne_zero _
  have hmem : (((T⁻¹ : L.Eˣ) : L.E), a) ∈ polytopeMonoid L.valuation t' := by
    intro s
    show L.valuation (((T⁻¹ : L.Eˣ) : L.E) * _) ≤ 1
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hs₀ s (Finset.mem_univ _)) zero_le'
  by_cases hcase : ((((T⁻¹ : L.Eˣ) : L.E))⁻¹, -a) ∈ polytopeMonoid L.valuation t'
  · right
    have ha : a = 0 := sharp _ ((mem_polytopeMonoid_iff_coe L ht _).1 hmem) (by simpa using h0)
      (by have := (mem_polytopeMonoid_iff_coe L ht _).1 hcase; simpa using this)
    subst ha
    refine ⟨rfl, ?_⟩
    by_contra hlt
    refine hq' fun s => ?_
    simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 hlt)
  · left
    refine ⟨((T⁻¹ : L.Eˣ) : L.E), c * ((T : L.E) : g.Eb), ?_, hmem, h0, hcase, ?_⟩
    · rw [hTCoeEqProd]; exact hq s₀
    · have hT0 : ((T : L.E) : g.Eb) ≠ 0 := by
        intro h; exact T.ne_zero (Subtype.ext h)
      rw [Units.val_inv_eq_inv_val]
      push_cast
      field_simp

end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable {R : Subalgebra g.vE.integer K} (C : LogCoordinates R (groundConstantIdealOnBase g K R))
include C

theorem exists_submodule_coe_eq_nonunitsIn : ∃ M : Submodule R K, (M : Set K) = nonunitsIn R := ⟨Submodule.span R _, C.maxl.symm⟩

theorem zero_lt_numVertices_of_isVertical (hV : IsVertical g R) : 0 < C.m := by
  by_contra h
  have h0 : C.m = 0 := by omega
  refine hV.2 ⟨hV.1, ?_, ?_⟩
  · exact (map_ne_zero _).2 g.π_ne
  · rw [← map_inv₀]; exact (C.hor h0).2 _

theorem algebraMap_mem_nonunitsIn_of_valuation_lt_one (hV : IsVertical g R) (c : g.Eb) (hc : g.vE c < 1) : algebraMap g.Eb K c ∈ nonunitsIn R := by
  by_cases h0 : c = 0
  · rw [h0, map_zero]; exact zero_mem_nonunitsIn (exists_submodule_coe_eq_nonunitsIn C)
  rw [C.maxl]
  refine Submodule.subset_span (Or.inl ⟨(c, 0), fun s => ?_, h0, fun h => ?_, ?_⟩)
  · simpa using hc.le
  · have := h ⟨0, zero_lt_numVertices_of_isVertical C hV⟩
    simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at this
    have h1 : g.vE c ≠ 0 := (Valuation.ne_zero_iff _).2 h0
    exact absurd ((one_le_inv₀ (zero_lt_iff.2 h1)).2 hc.le) (not_le.2 (lt_of_le_of_ne this (fun h => by
      rw [inv_eq_one] at h; exact hc.ne h)))
  · simp [monomialTerm]

theorem nonunitsIn_restrictSubalgebra_eq_span_terms_union_range (hS : IntegersSplitOverLevelIntegers.{u}) (hD : LinearIndepOverFieldFormOfLevelField.{u}) (L : FunctionFieldForm g K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (e' : Fin C.r → L.FormFieldˣ) (t' : Fin C.m → Fin C.r → L.Eˣ) (y' : Fin C.c → L.FormField)
    (he : ∀ i, L.incl (e' i) = C.e i) (ht : ∀ s i, ((t' s i : L.E) : g.Eb) = C.t s i) (hy : ∀ i, L.incl (y' i) = C.y i) :
    nonunitsIn (L.restrictSubalgebra R) = span (L.restrictSubalgebra R) ({f | ∃ q ∈ polytopeMonoid L.valuation t', q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid L.valuation t' ∧ f = monomialTerm e' q} ∪ Set.range y') := by
  have hM := exists_submodule_coe_eq_nonunitsIn C
  have hmo := algebraMap_mem_nonunitsIn_of_valuation_lt_one C hV
  have hm := zero_lt_numVertices_of_isVertical C hV
  have hgen : ∀ f ∈ ({f | ∃ q ∈ polytopeMonoid L.valuation t', q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid L.valuation t' ∧ f = monomialTerm e' q} ∪ Set.range y' : Set L.FormField),
      L.incl f ∈ nonunitsIn R := by
    rintro f (⟨q, hq, hq0, hq', rfl⟩ | ⟨i, rfl⟩)
    · rw [inclusion_monomialTerm L he, C.maxl]
      refine Submodule.subset_span (Or.inl ⟨_, (mem_polytopeMonoid_iff_coe L ht q).1 hq, ?_, fun h => hq' ((mem_polytopeMonoid_iff_coe L ht _).2 ?_), rfl⟩)
      · simpa using hq0
      · simpa using h
    · rw [hy, C.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  apply Set.Subset.antisymm
  · intro x hx
    refine mem_span_of_inclusion_mem_span_union_smallConstants L hM hmo hS hD hP _ (fun f hf => ((mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn L R).2 (hgen f hf)).1) ?_ hx.1 ?_
    · refine Or.inl ⟨(L.subfieldUniformizer, 0), fun s => ?_, fun h => L.ne (congrArg Subtype.val h), fun h => ?_, ?_⟩
      · have h1 : L.valuation L.subfieldUniformizer ≤ 1 := L.lt.le
        simpa using h1
      · have := h ⟨0, hm⟩
        simp only [neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one, map_inv₀] at this
        have h1 : L.valuation L.subfieldUniformizer < 1 := L.lt
        have h2 : L.valuation L.subfieldUniformizer ≠ 0 := (Valuation.ne_zero_iff _).2 (fun h => L.ne (congrArg Subtype.val h))
        exact absurd ((one_lt_inv₀ (zero_lt_iff.2 h2)).2 h1) (not_lt.2 this)
      · simp [monomialTerm, FunctionFieldFormOver.uniformizerForm]
    · have hx' := (mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn L R).1 hx
      rw [C.maxl] at hx'
      refine (Submodule.span_le.2 ?_) hx'
      rintro f (⟨⟨c, a⟩, hq, hq0, hq', rfl⟩ | ⟨i, rfl⟩)
      · rcases eq_mul_or_valuation_lt_one_of_not_inv_mem_polytopeMonoid L ht hm C.sharp c a hq hq0 hq' with ⟨c₀, u, hu, h1, h2, h3, rfl⟩ | ⟨rfl, hc⟩
        · have h4 : monomialTerm C.e (u * (c₀ : g.Eb), a) = (⟨algebraMap g.Eb K u, R.algebraMap_mem (⟨u, hu⟩ : g.vE.integer)⟩ : R) • L.incl (monomialTerm e' (c₀, a)) := by
            rw [inclusion_monomialTerm L he, Subalgebra.smul_def]
            simp only [monomialTerm, map_mul, smul_eq_mul]; ring
          rw [h4]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨_, Or.inl ⟨(c₀, a), h1, h2, h3, rfl⟩, rfl⟩))
        · exact Submodule.subset_span (Or.inr ⟨c, hc, by simp [monomialTerm]⟩)
      · exact Submodule.subset_span (Or.inl ⟨y' i, Or.inr ⟨i, rfl⟩, hy i⟩)
  · intro x hx
    rw [mem_nonunitsIn_restrictSubalgebra_iff_inclusion_mem_nonunitsIn]
    have hx' : x ∈ Submodule.span (L.restrictSubalgebra R) _ := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => rw [map_zero]; exact zero_mem_nonunitsIn hM
    | add x y _ _ hx hy => rw [map_add]; exact add_mem_nonunitsIn hM hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; exact mul_mem_nonunitsIn hM a.2 hx

end
end Desingularization.SemistableReduction.LevelIdeals
