import Foliation.AllRanks.Local.TowerCharts.TowerChartHensBasics

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations GradedData RuleLists TowerCharts IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

def towerCoordIdxToVarIdx (S : StrictHenselianSetting k Ω E) (hr : S.numRoots ≤ S.dim) : TowerCoordIdx S → CodimOne.CurvesInputs.ChartVariableIndex S
  | .inl q => .inr (.inl q)
  | .inr l => .inr (.inr ⟨S.numRoots + l, by have := l.isLt; omega⟩)

noncomputable def chartVarIdxToVarIdx (S : StrictHenselianSetting k Ω E) (D : Statement.RationalCharts.UniformizationData k Ω E) (hr : S.numRoots ≤ S.dim) (hD : D.numBoundary = S.numRoots) :
    Fin S.frame.valueRank ⊕ Fin D.numBoundary ⊕ Fin (Fintype.card (TowerCoordIdx S)) → CodimOne.CurvesInputs.ChartVariableIndex S
  | .inl i => .inl i
  | .inr (.inl i) => .inr (.inr ⟨i, by have := i.isLt; omega⟩)
  | .inr (.inr p) => towerCoordIdxToVarIdx S hr (towerCoordIdxOfFin S p)

theorem towerCoordIdxToVarIdx_ne_inl (hr : S.numRoots ≤ S.dim) (q : TowerCoordIdx S) (i : Fin S.frame.valueRank) : towerCoordIdxToVarIdx S hr q ≠ .inl i := by
  rcases q with q | l <;> simp [towerCoordIdxToVarIdx]

theorem towerCoordIdxToVarIdx_ne_lowOmega (hr : S.numRoots ≤ S.dim) (q : TowerCoordIdx S) (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) :
    towerCoordIdxToVarIdx S hr q ≠ .inr (.inr i) := by
  rcases q with q | l
  · simp [towerCoordIdxToVarIdx]
  · simp only [towerCoordIdxToVarIdx, ne_eq, Sum.inr.injEq]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega

theorem towerCoordIdxToVarIdx_injective (hr : S.numRoots ≤ S.dim) : Function.Injective (towerCoordIdxToVarIdx S hr) := by
  rintro (q | l) (q' | l') h
  · simpa [towerCoordIdxToVarIdx] using h
  · simp [towerCoordIdxToVarIdx] at h
  · simp [towerCoordIdxToVarIdx] at h
  · simp only [towerCoordIdxToVarIdx, Sum.inr.injEq, Fin.mk.injEq] at h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem chartVarIdxToVarIdx_injective {D : Statement.RationalCharts.UniformizationData k Ω E} (hr : S.numRoots ≤ S.dim) (hD : D.numBoundary = S.numRoots) :
    Function.Injective (chartVarIdxToVarIdx S D hr hD) := by
  have hu : Function.Injective (towerCoordIdxOfFin S) := (Fintype.equivFin (TowerCoordIdx S)).symm.injective
  rintro (i | i | p) (j | j | q) h
  · simpa [chartVarIdxToVarIdx] using h
  · simp [chartVarIdxToVarIdx] at h
  · exact absurd h.symm (towerCoordIdxToVarIdx_ne_inl hr _ i)
  · simp [chartVarIdxToVarIdx] at h
  · simp only [chartVarIdxToVarIdx, Sum.inr.injEq, Fin.mk.injEq] at h
    exact congrArg (fun z => Sum.inr (Sum.inl z)) (Fin.ext h)
  · exact absurd h.symm (towerCoordIdxToVarIdx_ne_lowOmega hr _ _ (by simp; omega))
  · exact absurd h (towerCoordIdxToVarIdx_ne_inl hr _ j)
  · exact absurd h (towerCoordIdxToVarIdx_ne_lowOmega hr _ _ (by simp; omega))
  · exact congrArg (fun z => Sum.inr (Sum.inr z)) (hu (towerCoordIdxToVarIdx_injective hr h))

theorem chartVarIdxToVarIdx_surjective {D : Statement.RationalCharts.UniformizationData k Ω E} (hr : S.numRoots ≤ S.dim) (hD : D.numBoundary = S.numRoots) :
    Function.Surjective (chartVarIdxToVarIdx S D hr hD) := by
  rintro (i | q | i)
  · exact ⟨.inl i, rfl⟩
  · refine ⟨.inr (.inr (Fintype.equivFin (TowerCoordIdx S) (.inl q))), ?_⟩
    simp [chartVarIdxToVarIdx, towerCoordIdxOfFin, towerCoordIdxToVarIdx]
  · by_cases h : (i : ℕ) < S.numRoots
    · exact ⟨.inr (.inl ⟨i, by omega⟩), by simp [chartVarIdxToVarIdx]⟩
    · refine ⟨.inr (.inr (Fintype.equivFin (TowerCoordIdx S) (.inr ⟨i - S.numRoots, by omega⟩))), ?_⟩
      simp only [chartVarIdxToVarIdx, towerCoordIdxOfFin, Equiv.symm_apply_apply, towerCoordIdxToVarIdx, Sum.inr.injEq]
      exact Fin.ext (by simp; omega)

theorem scaledBoundaryNat_eq_omega (i : ℕ) (h : i < S.dim) : scaledBoundaryNat S M i = S.scaledParam M ⟨i, h⟩ := by
  unfold scaledBoundaryNat; rw [dif_pos h]

theorem scaledBoundaryNat_mem_towerRing (i : ℕ) : scaledBoundaryNat S M i ∈ S.chartScaledHenselization c M := by
  unfold scaledBoundaryNat
  split
  · exact CodimOne.CurvesInputs.omega_mem_R' c M _
  · exact (S.chartScaledHenselization c M).zero_mem

theorem towerChart_vars_eq (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {D : Statement.RationalCharts.UniformizationData k Ω E} (hr : S.numRoots ≤ S.dim)
    (hD : D.numBoundary = S.numRoots) (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (mp : ℕ) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ)
    (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ) (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ)
    (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ) (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
    (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p))))
    (v : Fin S.frame.valueRank ⊕ Fin D.numBoundary ⊕ Fin (Fintype.card (TowerCoordIdx S))) :
    (((towerChartOfRationalType S D c M eps mp qx nexp rh je e P).vars v : S.chartScaledHenselization c M) : E) =
      CodimOne.CurvesInputs.chartVariables S c M (chartVarIdxToVarIdx S D hr hD v) := by
  rcases v with i | i | p
  · show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i) : S.chartScaledHenselization c M) : E) = S.chartMonomialCoord c i
    exact coe_toSubalgebraOrZero (chartMonomialCoord_mem_towerRing hS hP.c1L7 hc i)
  · show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (scaledBoundaryNat S M i) : S.chartScaledHenselization c M) : E) = S.scaledParam M _
    rw [coe_toSubalgebraOrZero (scaledBoundaryNat_mem_towerRing _), scaledBoundaryNat_eq_omega]
  · show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (towerCoordU S c M (towerCoordIdxOfFin S p)) : S.chartScaledHenselization c M) : E) = CodimOne.CurvesInputs.chartVariables S c M (towerCoordIdxToVarIdx S hr (towerCoordIdxOfFin S p))
    generalize towerCoordIdxOfFin S p = q
    rcases q with q | l
    · show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.residueEvalInv (c.normalizedCoord q)) : S.chartScaledHenselization c M) : E) = S.residueEvalInv (c.normalizedCoord q)
      exact coe_toSubalgebraOrZero (up_u_mem_towerRing hS hP.c1L7 hc q)
    · show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (scaledBoundaryNat S M (S.numRoots + l)) : S.chartScaledHenselization c M) : E) = S.scaledParam M _
      rw [coe_toSubalgebraOrZero (scaledBoundaryNat_mem_towerRing _), scaledBoundaryNat_eq_omega]

theorem exists_up_eq_of_mem_adjoin_up_kap (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) :
    ∀ z ∈ IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω)), ∃ a ∈ c.residueField, S.residueEvalInv a = z := by
  let upE : algClosureInCompletion S.residueField →ₐ[k] E := (FTaField_of_isStdRg hS).val.comp (CodimOne.CurvesInputs.upAlgHom hS)
  have hle : c.residueField ≤ algClosureInCompletion S.residueField := fun a ha => CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS hP.c1L7 hc ha
  have h : IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω)) ≤ (IntermediateField.restrict hle).map upE := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact (IntermediateField.mem_map _).2 ⟨⟨a, hle ha⟩, (IntermediateField.mem_restrict _ _).2 ha, rfl⟩
  intro z hz
  obtain ⟨b, hb, rfl⟩ := (IntermediateField.mem_map _).1 (h hz)
  exact ⟨b, (IntermediateField.mem_restrict _ _).1 hb, rfl⟩

theorem t_mem_kap (hc : c.IsTowerChart) (j : Fin S.frame.residueTrdeg) : S.frame.residueCoord j ∈ c.residueField := by
  obtain ⟨S0, hS0⟩ := hc.isBaseChart.residueField_fg
  rw [hS0]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)

theorem isAlgebraic_up_of_mem_kap (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {a : Ω} (ha : a ∈ c.residueField) :
    IsAlgebraic (CodimOne.CurvesInputs.liftedRationalFunctionField S) (S.residueEvalInv a) := by
  have hkK : ∀ {b : Ω}, b ∈ c.residueField → b ∈ algClosureInCompletion S.residueField := fun hb => CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS hP.c1L7 hc hb
  have hKt : IntermediateField.adjoin k (Set.range S.frame.residueCoord) ≤ algClosureInCompletion S.residueField := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hkK (t_mem_kap hc j)
  have halg : IsAlgebraic (IntermediateField.adjoin k (Set.range S.frame.residueCoord)) a := by
    have h0 := hc.isBaseChart.residueField_le ha
    rw [residueCoordAlgClosure, relAlgClosure, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h0
    exact h0
  obtain ⟨p, hp0, hpa⟩ := halg
  let upE : algClosureInCompletion S.residueField →+* E := ((FTaField_of_isStdRg hS).val.comp (CodimOne.CurvesInputs.upAlgHom hS)).toRingHom
  let ι : IntermediateField.adjoin k (Set.range S.frame.residueCoord) →+* algClosureInCompletion S.residueField := (IntermediateField.inclusion hKt).toRingHom
  let f : IntermediateField.adjoin k (Set.range S.frame.residueCoord) →+* CodimOne.CurvesInputs.liftedRationalFunctionField S :=
    (upE.comp ι).codRestrict (CodimOne.CurvesInputs.liftedRationalFunctionField S) (fun b => CodimOne.CurvesInputs.up_mem_liftedRationalFunctionField_of_isStdRg hS b.2)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap (CodimOne.CurvesInputs.liftedRationalFunctionField S) E).comp f = upE.comp ι := RingHom.ext fun b => rfl
  rw [hcomp]
  have e1 : S.residueEvalInv a = upE ⟨a, hkK ha⟩ := rfl
  rw [e1, ← Polynomial.hom_eval₂]
  have h0 : Polynomial.eval₂ ι ⟨a, hkK ha⟩ p = 0 := by
    apply Subtype.ext
    have h2 := Polynomial.hom_eval₂ p ι (algClosureInCompletion S.residueField).val.toRingHom ⟨a, hkK ha⟩
    have h3 : (algClosureInCompletion S.residueField).val.toRingHom.comp ι =
        algebraMap (IntermediateField.adjoin k (Set.range S.frame.residueCoord)) Ω := RingHom.ext fun b => rfl
    rw [h3] at h2
    exact h2.trans hpa
  rw [h0, map_zero]

theorem algebraicIndependent_vars_over_adjoin_up_kap (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    AlgebraicIndependent (IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω))) (CodimOne.CurvesInputs.chartVariables S c M) := by
  have hFt : CodimOne.CurvesInputs.liftedRationalFunctionField S ≤ IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω)) := by
    rw [CodimOne.CurvesInputs.liftedRationalFunctionField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨S.frame.residueCoord j, t_mem_kap hc j, rfl⟩
  have hle : IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω)) ≤
      (algebraicClosure (CodimOne.CurvesInputs.liftedRationalFunctionField S) E).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    exact (IntermediateField.mem_restrictScalars k).2 (mem_algebraicClosure_iff.2 (isAlgebraic_up_of_mem_kap hS hP hc ha))
  have : Algebra.IsAlgebraic (CodimOne.CurvesInputs.liftedRationalFunctionField S) (IntermediateField.extendScalars hFt) :=
    ⟨fun z => IntermediateField.isAlgebraic_iff.2 (mem_algebraicClosure_iff.1
      ((IntermediateField.mem_restrictScalars k).1 (hle ((IntermediateField.mem_extendScalars hFt).1 z.2))))⟩
  exact (CodimOne.CurvesInputs.algebraicIndependent_chartVariables_over_liftedRationalFunctionField_of_isStdRg hS hP.c1L1 hP.c1L7 regularSystemOfParametersAlgebraicIndependent hc hM).extendScalars
    (IntermediateField.extendScalars hFt)

end Foliation.AllRanks.Local.TowerCharts
