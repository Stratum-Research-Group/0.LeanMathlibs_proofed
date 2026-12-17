import Foliation.Curves.LocalToGlobal.TLiftField

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

abbrev ChartVarIndex (S : StrictHenselianSetting k Ω E) := Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim

noncomputable def chartVars (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : ChartVarIndex S → E
  | .inl i => S.chartMonomialCoord c i
  | .inr (.inl p) => S.residueEvalInv (c.normalizedCoord p)
  | .inr (.inr i) => S.scaledParam M i

def chartVarReindex (S : StrictHenselianSetting k Ω E) : ChartVarIndex S ⊕ Fin S.frame.residueTrdeg → Fin S.dim ⊕ (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index)
  | .inl (.inl i) => .inr (.inl i)
  | .inl (.inr (.inl p)) => .inr (.inr (.inr p))
  | .inl (.inr (.inr i)) => .inl i
  | .inr j => .inr (.inr (.inl j))

theorem chartVarReindex_injective (S : StrictHenselianSetting k Ω E) : Function.Injective (chartVarReindex S) := by
  rintro ((i | p | i) | j) ((i' | p' | i') | j') h <;> simp_all [chartVarReindex]

theorem algebraicIndependent_chartVars_tLift (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    AlgebraicIndependent k (Sum.elim (chartVars S c M) (tLift S)) := by
  have h := (algebraicIndependent_omega_chartCoords hS hL1 h7 hReg hc hM).comp (chartVarReindex S) (chartVarReindex_injective S)
  have e : (Sum.elim (S.scaledParam M) (fun e => S.residueEvalInv (c.coord e))) ∘ chartVarReindex S = Sum.elim (chartVars S c M) (tLift S) := by
    funext v
    rcases v with ((i | p | i) | j) <;> rfl
  rwa [e] at h

open scoped IntermediateField.algebraAdjoinAdjoin in

theorem algebraicIndependent_chartVars_over_tLiftField (hS : S.IsStandard) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u})
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    AlgebraicIndependent (tLiftField S) (chartVars S c M) := by
  have h := (AlgebraicIndependent.sumElim_iff.1 (algebraicIndependent_chartVars_tLift hS hL1 h7 hReg hc hM)).2
  exact IntermediateField.algebraicIndependent_adjoin_iff.2 h

noncomputable def chartVarsAeval (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) :
    MvPolynomial (ChartVarIndex S) (tLiftField S) →ₐ[tLiftField S] E := MvPolynomial.aeval (chartVars S c M)

noncomputable def chartVarsAevalRange (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  (chartVarsAeval S c M).range.restrictScalars k

theorem mem_chartVarsAevalRange {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} {x : E} :
    x ∈ chartVarsAevalRange S c M ↔ ∃ p, chartVarsAeval S c M p = x := Iff.rfl

noncomputable def chartPolynomialRing (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  Algebra.adjoin k (S.residueEvalInv '' (IntermediateField.adjoin k (Set.range S.frame.residueCoord) : Set Ω) ∪ S.chartCoords c M)

theorem chartPolynomialLocalization_eq_localizationAt_chartPolynomialRing (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : S.chartPolynomialLocalization c M = localizationAt (chartPolynomialRing S c M) S.positiveValuationSet := rfl

theorem tLift_mem_tLiftField (j : Fin S.frame.residueTrdeg) : tLift S j ∈ tLiftField S := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩

theorem chartVars_mem_chartVarsAevalRange (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (v : ChartVarIndex S) : chartVars S c M v ∈ chartVarsAevalRange S c M :=
  ⟨MvPolynomial.X v, MvPolynomial.aeval_X _ _⟩

theorem mem_chartVarsAevalRange_of_mem_tLiftField (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) {a : E} (ha : a ∈ tLiftField S) : a ∈ chartVarsAevalRange S c M :=
  ⟨MvPolynomial.C ⟨a, ha⟩, by simp [chartVarsAeval]⟩

theorem chartVarsAevalRange_eq_chartPolynomialRing (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : chartVarsAevalRange S c M = chartPolynomialRing S c M := by
  apply le_antisymm
  · rintro x ⟨p, rfl⟩
    change chartVarsAeval S c M p ∈ chartPolynomialRing S c M
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨z, hz, hza⟩ := exists_up_eq_of_mem_tLiftField hS a.2
      have : chartVarsAeval S c M (MvPolynomial.C a) = (a : E) := by simp [chartVarsAeval]
      rw [this, ← hza]
      exact Algebra.subset_adjoin (Or.inl ⟨z, hz, rfl⟩)
    | add p q hp hq => rw [map_add]; exact (chartPolynomialRing S c M).add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine (chartPolynomialRing S c M).mul_mem hp ?_
      rw [chartVarsAeval, MvPolynomial.aeval_X]
      refine Algebra.subset_adjoin (Or.inr ?_)
      rcases v with i | p | i
      · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Or.inl (Or.inr ⟨p, rfl⟩)
      · exact Or.inr ⟨i, rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro x (⟨z, hz, rfl⟩ | (((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩) | ⟨i, rfl⟩))
    · exact mem_chartVarsAevalRange_of_mem_tLiftField c M (up_mem_tLiftField hS hz)
    · exact mem_chartVarsAevalRange_of_mem_tLiftField c M (tLift_mem_tLiftField j)
    · exact chartVars_mem_chartVarsAevalRange c M (.inl i)
    · exact chartVars_mem_chartVarsAevalRange c M (.inr (.inl p))
    · exact chartVars_mem_chartVarsAevalRange c M (.inr (.inr i))

theorem mem_Oc_of_mem_tLiftField (hS : S.IsStandard) {a : E} (ha : a ∈ tLiftField S) : a ∈ S.valuationRingPreimage := by
  refine (mem_Oc hS).2 ⟨(tLiftField_le_FTaField hS ha).1, ?_⟩
  by_cases h0 : a = 0
  · rw [h0, ev_map_zero hS, norm_zero]; exact zero_le_one
  · rw [norm_ev_eq_one_of_mem_tLiftField hS ha h0]

theorem chartMonomialCoord_mem_liftFieldAlgClosure_and_ev (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (i : Fin S.frame.valueRank) :
    S.chartMonomialCoord c i ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.chartMonomialCoord c i) = c.monomial i :=
  StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up hS (chart_coord_mem_Ka hS h7 hc (.inl i))

theorem up_chartU_mem_liftFieldAlgClosure_and_ev (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (p : S.extendedTower.Index) :
    S.residueEvalInv (c.normalizedCoord p) ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv (c.normalizedCoord p)) = c.normalizedCoord p :=
  StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up hS (chart_coord_mem_Ka hS h7 hc (.inr (.inr p)))

theorem chartVars_mem_Osh_and_norm_ev_lt_one (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (v : ChartVarIndex S) : chartVars S c M v ∈ S.strictHenselization ∧ ‖S.residueEval (chartVars S c M v)‖ < 1 := by
  rcases v with i | p | i
  · obtain ⟨h1, h2⟩ := chartMonomialCoord_mem_liftFieldAlgClosure_and_ev hS h7 hc i
    exact ⟨h1.1, by show ‖S.residueEval (S.chartMonomialCoord c i)‖ < 1; rw [h2]; exact c.norm_xp_lt (isMonomialFrame_Fr hS) hc.isBaseChart i⟩
  · obtain ⟨h1, h2⟩ := up_chartU_mem_liftFieldAlgClosure_and_ev hS h7 hc p
    exact ⟨h1.1, by show ‖S.residueEval (S.residueEvalInv (c.normalizedCoord p))‖ < 1; rw [h2]; exact c.norm_u_lt_one (isMonomialFrame_Fr hS) hc p⟩
  · exact ⟨omega_mem_Osh hS hM i, by
      show ‖S.residueEval (S.scaledParam M i)‖ < 1; rw [StrictHenselianSetting.ev_omega_eq_zero hS hM, norm_zero]; exact zero_lt_one⟩

theorem chartVarsAevalRange_le_Oc (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : chartVarsAevalRange S c M ≤ S.valuationRingPreimage := by
  rintro x ⟨p, rfl⟩
  change chartVarsAeval S c M p ∈ S.valuationRingPreimage
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : chartVarsAeval S c M (MvPolynomial.C a) = (a : E) := by simp [chartVarsAeval]
    rw [this]; exact mem_Oc_of_mem_tLiftField hS a.2
  | add p q hp hq => rw [map_add]; exact S.valuationRingPreimage.add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine S.valuationRingPreimage.mul_mem hp ?_
    rw [chartVarsAeval, MvPolynomial.aeval_X]
    exact (mem_Oc hS).2 ⟨(chartVars_mem_Osh_and_norm_ev_lt_one hS h7 hc hM v).1, (chartVars_mem_Osh_and_norm_ev_lt_one hS h7 hc hM v).2.le⟩

noncomputable def chartVarsAevalToRange (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) :
    MvPolynomial (ChartVarIndex S) (tLiftField S) →+* chartVarsAevalRange S c M where
  toFun p := ⟨chartVarsAeval S c M p, p, rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' p q := Subtype.ext (map_mul _ p q)
  map_zero' := Subtype.ext (map_zero _)
  map_add' p q := Subtype.ext (map_add _ p q)

@[simp] theorem coe_chartVarsAevalToRange (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (p : MvPolynomial (ChartVarIndex S) (tLiftField S)) :
    ((chartVarsAevalToRange S c M p : chartVarsAevalRange S c M) : E) = chartVarsAeval S c M p := rfl

theorem norm_ev_chartVarsAeval_lt_one_of_mem_ker (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {p : MvPolynomial (ChartVarIndex S) (tLiftField S)}
    (hp : MvPolynomial.constantCoeff p = 0) : ‖S.residueEval (chartVarsAeval S c M p)‖ < 1 := by
  have hker : p ∈ Ideal.span (Set.range (MvPolynomial.X : ChartVarIndex S → MvPolynomial (ChartVarIndex S) (tLiftField S))) := by
    rw [← ker_constantCoeff_eq_span_X]; exact hp
  have hmap : chartVarsAevalToRange S c M p ∈ Ideal.span ((chartVarsAevalToRange S c M) '' Set.range MvPolynomial.X) := by
    rw [← Ideal.map_span]; exact Ideal.mem_map_of_mem _ hker
  have := norm_ev_lt_one_of_mem_span hS (chartVarsAevalRange_le_Oc hS h7 hc hM) (G := (chartVarsAevalToRange S c M) '' Set.range MvPolynomial.X)
    (by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      show ‖S.residueEval (chartVarsAeval S c M (MvPolynomial.X v))‖ < 1
      rw [chartVarsAeval, MvPolynomial.aeval_X]; exact (chartVars_mem_Osh_and_norm_ev_lt_one hS h7 hc hM v).2) hmap
  exact this

theorem chartVarsAeval_mem_Pw_iff (hS : S.IsStandard) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : MvPolynomial (ChartVarIndex S) (tLiftField S)) :
    chartVarsAeval S c M p ∈ S.positiveValuationSet ↔ MvPolynomial.constantCoeff p = 0 := by
  set a : tLiftField S := MvPolynomial.constantCoeff p
  have hq : MvPolynomial.constantCoeff (p - MvPolynomial.C a) = 0 := by simp [a]
  have h1 := norm_ev_chartVarsAeval_lt_one_of_mem_ker hS h7 hc hM hq
  have hO : ∀ q, chartVarsAeval S c M q ∈ S.strictHenselization := fun q => StrictHenselianSetting.Oc_le_Osh hS (chartVarsAevalRange_le_Oc hS h7 hc hM ⟨q, rfl⟩)
  have hsplit : S.residueEval (chartVarsAeval S c M p) = S.residueEval (chartVarsAeval S c M (p - MvPolynomial.C a)) + S.residueEval (a : E) := by
    have e1 : chartVarsAeval S c M p = chartVarsAeval S c M (p - MvPolynomial.C a) + (a : E) := by
      rw [map_sub]; simp [chartVarsAeval]
    rw [e1, hS.residueEval_add _ (hO _) _ (StrictHenselianSetting.Oc_le_Osh hS (mem_Oc_of_mem_tLiftField hS a.2))]
  constructor
  · intro hP
    by_contra ha0
    have ha0' : (a : E) ≠ 0 := fun h => ha0 (Subtype.ext h)
    have hn1 := norm_ev_eq_one_of_mem_tLiftField hS a.2 ha0'
    have hP' : ‖S.residueEval (chartVarsAeval S c M p)‖ < 1 := hP
    have : ‖S.residueEval (a : E)‖ ≤ max ‖S.residueEval (chartVarsAeval S c M p)‖ ‖S.residueEval (chartVarsAeval S c M (p - MvPolynomial.C a))‖ := by
      have e2 : S.residueEval (a : E) = S.residueEval (chartVarsAeval S c M p) + -S.residueEval (chartVarsAeval S c M (p - MvPolynomial.C a)) := by
        rw [hsplit]; ring
      rw [e2]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
    rw [hn1] at this
    exact absurd this (not_le.2 (max_lt hP' h1))
  · intro ha0
    have ha : (a : E) = 0 := by rw [show a = 0 from ha0]; rfl
    show ‖S.residueEval (chartVarsAeval S c M p)‖ < 1
    rw [hsplit, ha, ev_map_zero hS, add_zero]
    exact h1

end Foliation.Curves.LocalToGlobal
