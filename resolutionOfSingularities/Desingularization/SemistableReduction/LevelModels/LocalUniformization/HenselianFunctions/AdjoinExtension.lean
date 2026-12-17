import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SeparabilityOfExtendedCoordinates
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace LawPowerSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem isAffineModel_adjoinGenerators (A : FormalFlow L) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) :
    IsAffineModel (normValuation Ω) (adjoinParams L b) (adjoinGenerators A b) := by
  refine isAffineModel_of_fg ?_ (fun x hx => norm_le_one_of_mem_supAdjoinRange A (norm_le_one_of_isGaussTuple hG hr1) (adjoinGenerators_le_supAdjoinRange A hx)) (fun x hx => supAdjoinRange_subset_adjoinParams A (adjoinGenerators_le_supAdjoinRange A hx)) ?_
  · have hfin : (insert ((baseInclusion b A.θ : adjoinParams L b) : Ω) (insert ((baseInclusion b A.x0 : adjoinParams L b) : Ω)
        (Set.range fun i => ((extendedCoords A b i : adjoinParams L b) : Ω)))).Finite :=
      ((Set.finite_range _).insert _).insert _
    exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩
  · have hc : ∀ x ∈ supAdjoinRange A b, x ∈ fractionField (adjoinGenerators A b) := fun x hx => localizationAtCenter_subset_fractionField _ (supAdjoinRange_le_centerSubalgebra A hx)
    refine sup_le (fun f hf => ?_) ?_
    · obtain ⟨B0, hB0, hS⟩ := A.Sg_aff
      obtain ⟨g, hg, h, hh, rfl⟩ := (hB0.2.2 f).1 hf
      have hB0S : ∀ y ∈ B0, y ∈ A.Sg := fun y hy => by
        have : y ∈ localizationAtCenter (normValuation Ω) B0 := le_centerSubalgebra B0 hy
        rw [← hS] at this; exact this
      exact div_mem (hc g ((le_sup_left : A.Sg ≤ supAdjoinRange A b) (hB0S g hg)))
        (hc h ((le_sup_left : A.Sg ≤ supAdjoinRange A b) (hB0S h hh)))
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hc _ ((le_sup_right : _ ≤ supAdjoinRange A b) (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem aeval_extendedCoords_comp_rename (A : FormalFlow L) :
    (MvPolynomial.aeval fun o : Option (Fin (A.D + m)) =>
        o.elim ((baseInclusion b A.x0 : adjoinParams L b) : Ω) fun i => ((extendedCoords A b i : adjoinParams L b) : Ω)).toRingHom.comp
        (MvPolynomial.rename (Option.map (Fin.castAdd m)) :
          MvPolynomial (Option (Fin A.D)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] _).toRingHom =
      (MvPolynomial.aeval fun o : Option (Fin A.D) => o.elim ((A.x0 : L) : Ω) fun i => ((A.tt i : L) : Ω)).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => by simp) (fun o => ?_)
  cases o <;> simp [extendedCoords]

noncomputable def adjoinExtension (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) :
    FormalFlow (adjoinParams L b) where
  τ := extendedSeriesAlgHom A.τ hr hG A.τ0
  τ0 := constantCoeff_extendedSeriesAlgHom A.τ hr hG A.τ0
  cap := A.cap
  cap_pos := A.cap_pos
  cap_lt := A.cap_lt
  Sg := localizationAtCenterSubalgebra (normValuation Ω) (supAdjoinRange A b)
  Sg_aff := ⟨adjoinGenerators A b, isAffineModel_adjoinGenerators A hG hr1, by rw [centerSubalgebra_supAdjoinRange]; rfl⟩
  Sg_co := fun f e hf => seriesCoeff_mem_centerSubalgebra _ (constantCoeff_extendedSeriesAlgHom A.τ hr hG A.τ0) (supAdjoinRange A b) (supAdjoinRange_subset_adjoinParams A)
    (fun y hy e => seriesCoeff_mem_centerSubalgebra_supAdjoinRange A hr hG y hy e) f hf e
  D := A.D + m
  tt := extendedCoords A b
  tt_mem := fun i => by
    rw [centerSubalgebra_supAdjoinRange]
    exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  sepAlg := isSeparable_adjoin_extendedCoords A
  r := A.r
  bd := fun i => Fin.castAdd m (A.bd i)
  bd_inj := fun i j h => A.bd_inj (Fin.castAdd_injective _ _ h)
  bd_lt := fun i => by simpa [extendedCoords] using A.bd_lt i
  ϖ := A.ϖ
  ϖ_ne := A.ϖ_ne
  ϖ_lt := A.ϖ_lt
  x0 := baseInclusion b A.x0
  x0_mem := by
    rw [coe_baseInclusion]; exact le_centerSubalgebra _ ((le_sup_left : A.Sg ≤ supAdjoinRange A b) A.x0_mem)
  x0_lt := by rw [coe_baseInclusion]; exact A.x0_lt
  prod_eq := by
    have h1 : ∀ i, extendedCoords A b (Fin.castAdd m (A.bd i)) = baseInclusion b (A.tt (A.bd i)) := fun i => by simp [extendedCoords]
    simp only [h1, ← map_prod, ← map_mul, A.prod_eq]
    exact Subtype.ext rfl
  ax0 := fun i e => by
    have h1 : extendedCoords A b (Fin.castAdd m (A.bd i)) = baseInclusion b (A.tt (A.bd i)) := by simp [extendedCoords]
    rw [h1, seriesCoeff_extendedSeriesAlgHom_baseInclusion, coe_baseInclusion]
    exact le_centerSubalgebra _ ((le_sup_left : A.Sg ≤ supAdjoinRange A b) (A.ax0 i e))
  θ := baseInclusion b A.θ
  G := A.G.map (MvPolynomial.rename (Option.map (Fin.castAdd m))).toRingHom
  G_monic := A.G_monic.map _
  G_root := by
    rw [Polynomial.map_map, aeval_extendedCoords_comp_rename]; exact A.G_root
  G_unit := by
    rw [Polynomial.map_map, aeval_extendedCoords_comp_rename]; exact A.G_unit
  Sg_std := by rw [centerSubalgebra_supAdjoinRange]; rfl
  poly := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨d, hd⟩ := A.poly i
      refine ⟨d, fun e he => ?_⟩
      have : extendedCoords A b (Fin.castAdd m i) = baseInclusion b (A.tt i) := by simp [extendedCoords]
      rw [this, seriesCoeff_extendedSeriesAlgHom_baseInclusion]; exact hd e he
    · refine ⟨0, fun e he => ?_⟩
      have : extendedCoords A b (Fin.natAdd A.D i) = adjoinedElem b i := by simp [extendedCoords]
      rw [this, seriesCoeff_extendedSeriesAlgHom_adjoinedElem, if_neg (Nat.pos_iff_ne_zero.1 he)]
  lawc := baseInclusion b A.lawc
  law_le := A.law_le
  toPowerSeries_lawConstant := by rw [extendedSeriesAlgHom_baseInclusion, A.toPowerSeries_lawConstant, PowerSeries.map_C]
  law := seriesCoeff_coeff_extendedSeriesAlgHom_eq_sum A hr hG

end LawPowerSeriesCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
