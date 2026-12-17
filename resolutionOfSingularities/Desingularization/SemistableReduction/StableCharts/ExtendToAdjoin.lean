import Desingularization.SemistableReduction.StableCharts.ExtendedCoordinatesSeparable
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace LawPowerSeries
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem isAffineModel_adjoinCoordinates (A : FormalFlow L) (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr1 : ∀ i, r i ≤ 1) :
    IsAffineModel (normValuation Ω) (adjoinTuple L b) (adjoinCoordinates A b) := by
  refine isAffineModel_of_fg ?_ (fun x hx => norm_le_one_of_mem_axisRingSupAdjoin A (norm_le_one_of_isGaussTuple hG hr1) (adjoinCoordinates_le_axisRingSupAdjoin A hx))
    (fun x hx => axisRingSupAdjoin_subset_adjoinTuple A (adjoinCoordinates_le_axisRingSupAdjoin A hx)) ?_
  · have hfin : (insert ((baseInclusion b A.θ : adjoinTuple L b) : Ω)
        (Set.range fun i => ((extendedCoordinates A b i : adjoinTuple L b) : Ω))).Finite :=
      (Set.finite_range _).insert _
    exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩
  · have hc : ∀ x ∈ axisRingSupAdjoin A b, x ∈ fractionField (adjoinCoordinates A b) := fun x hx => localizationAtCenter_subset_fractionField _ (axisRingSupAdjoin_le_centerSubalgebra A hx)
    refine sup_le (fun f hf => ?_) ?_
    · obtain ⟨B0, hB0, hS⟩ := A.Sg_aff
      obtain ⟨g, hg, h, hh, rfl⟩ := (hB0.2.2 f).1 hf
      have hB0S : ∀ y ∈ B0, y ∈ A.Sg := fun y hy => by
        have : y ∈ localizationSetAtCenter (normValuation Ω) B0 := le_centerSubalgebra B0 hy
        rw [← hS] at this
        exact this
      exact div_mem (hc g ((le_sup_left : A.Sg ≤ axisRingSupAdjoin A b) (hB0S g hg)))
        (hc h ((le_sup_left : A.Sg ≤ axisRingSupAdjoin A b) (hB0S h hh)))
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hc _ ((le_sup_right : _ ≤ axisRingSupAdjoin A b) (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem aeval_extendedCoordinates_comp_rename (A : FormalFlow L) :
    (MvPolynomial.aeval fun i => ((extendedCoordinates A b i : adjoinTuple L b) : Ω)).toRingHom.comp
        (MvPolynomial.rename (Fin.castAdd m) : MvPolynomial (Fin A.D) k →ₐ[k] _).toRingHom =
      (MvPolynomial.aeval fun i => ((A.tt i : L) : Ω)).toRingHom := by
  ext1
  · ext c
    simp
  · simp [extendedCoordinates]

noncomputable def extendToAdjoin (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r)
    (hr1 : ∀ i, r i ≤ 1) :
    FormalFlow (adjoinTuple L b) where
  τ := seriesExtensionAlgHom A.τ hr hG A.τ0
  τ0 := constantCoeff_seriesExtensionAlgHom A.τ hr hG A.τ0
  cap := A.cap
  cap_pos := A.cap_pos
  cap_lt := A.cap_lt
  Sg := localizationAtCenterSubalgebra (normValuation Ω) (axisRingSupAdjoin A b)
  Sg_aff := ⟨adjoinCoordinates A b, isAffineModel_adjoinCoordinates A hG hr1, by rw [centerSubalgebra_axisRingSupAdjoin]; rfl⟩
  Sg_co := fun f e hf => powerSeriesCoeff_mem_centerSubalgebra _ (constantCoeff_seriesExtensionAlgHom A.τ hr hG A.τ0) (axisRingSupAdjoin A b) (axisRingSupAdjoin_subset_adjoinTuple A)
    (fun y hy e => powerSeriesCoeff_mem_centerSubalgebra_axisRingSupAdjoin A hr hG y hy e) f hf e
  D := A.D + m
  tt := extendedCoordinates A b
  tt_mem := fun i => by
    rw [centerSubalgebra_axisRingSupAdjoin]
    exact le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  sepAlg := isSeparable_adjoin_extendedCoordinates A
  θ := baseInclusion b A.θ
  G := A.G.map (MvPolynomial.rename (Fin.castAdd m)).toRingHom
  G_monic := A.G_monic.map _
  G_root := by
    rw [Polynomial.map_map, aeval_extendedCoordinates_comp_rename]; exact A.G_root
  G_unit := by
    rw [Polynomial.map_map, aeval_extendedCoordinates_comp_rename]; exact A.G_unit
  Sg_std := by rw [centerSubalgebra_axisRingSupAdjoin]; rfl
  poly := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨d, hd⟩ := A.poly i
      refine ⟨d, fun e he => ?_⟩
      have : extendedCoordinates A b (Fin.castAdd m i) = baseInclusion b (A.tt i) := by simp [extendedCoordinates]
      rw [this, powerSeriesCoeff_seriesExtensionAlgHom_baseInclusion]
      exact hd e he
    · refine ⟨0, fun e he => ?_⟩
      have : extendedCoordinates A b (Fin.natAdd A.D i) = adjoinedElement b i := by simp [extendedCoordinates]
      rw [this, powerSeriesCoeff_seriesExtensionAlgHom_adjoinedElement, if_neg (Nat.pos_iff_ne_zero.1 he)]
  lawc := baseInclusion b A.lawc
  law_le := A.law_le
  toPowerSeries_lawConst := by rw [seriesExtensionAlgHom_baseInclusion, A.toPowerSeries_lawConst, PowerSeries.map_C]
  law := powerSeriesCoeff_coeff_seriesExtensionAlgHom_eq_sum A hr hG

end LawPowerSeries
end Desingularization.SemistableReduction.FormalFlows
