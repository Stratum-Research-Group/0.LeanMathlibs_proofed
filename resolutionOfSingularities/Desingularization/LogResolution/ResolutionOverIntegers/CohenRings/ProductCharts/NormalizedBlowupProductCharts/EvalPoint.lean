import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IntegralResidueMap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPowerSeries NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  [IsDomain O] {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
  {π : IdealSheaf kb K} {R : Subalgebra kb K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R)) (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K)
  (h0 : ∀ f, constantCoeff (τT f) = f) (hco : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) (τT f))
  {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hzζ : LiesOverSeminormPoint z ζ) (hc : ζ.HasCenterOn R)
  (ψ : R →+* FractionRing O) (hψ : IsUnitBallPoint Vp π R z ψ)

include hψ hzζ hc in
theorem exists_algebraMap_eq_apply_sub_residueMap (f : R) : ∃ c : O, algebraMap O (FractionRing O) c = ψ f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩ ∧
    Vp.v c < 1 := by
  have h := (IsUnitBallPoint.fractionNorm_sub_residueMap_lt_one Vp hψ) f
  obtain ⟨c, hc'⟩ := ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp (ψ f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) (by exact_mod_cast h.le)
  refine ⟨c, hc', ?_⟩
  have : (fractionNorm Vp (algebraMap O (FractionRing O) c) : ℝ) < 1 := by rw [hc']; exact h
  rw [ExistsChartFormOfTiltPoint.norm_algebraMap] at this; exact_mod_cast this

include hψ hzζ hc in
theorem fractionNorm_apply_le_one (f : R) : fractionNorm Vp (ψ f) ≤ 1 := by
  have h1 := seminorm_le_one_of_mem Vp hzζ hc f f.2
  rw [seminorm_eq_fractionNorm_of_mem Vp _ (le_support_of_liesOverSeminormPoint Vp hzζ hc f.2)] at h1
  exact fractionNorm_le_one_of_sub_lt_one Vp ((IsUnitBallPoint.fractionNorm_sub_residueMap_lt_one Vp hψ) f) h1

noncomputable def toIntegralHom : R →+* O :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.ringHomOfInjective (algebraMap O (FractionRing O)) ExistsChartFormOfTiltPoint.inj ψ fun f => by
    obtain ⟨c, hc'⟩ := ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp _ (fractionNorm_apply_le_one Vp hzζ hc ψ hψ f)
    exact ⟨c, hc'.symm⟩

theorem algebraMap_toIntegralHom (f : R) : algebraMap O (FractionRing O) (toIntegralHom Vp hzζ hc ψ hψ f) = ψ f :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.apply_ringHomOfInjective _ _ _ _ f

variable (hmz : ∀ m ∈ boundaryMonoid π R, z.seminorm m ≠ 0) (hπR : π R ⊆ (R : Set K))

noncomputable def evalPoint : TaylorVars C → O
  | Sum.inl i => (exists_algebraMap_eq_extendedCharacter_single_sub_one Vp C (le_support_of_liesOverSeminormPoint Vp hzζ hc) ψ hψ hmz hπR i).choose
  | Sum.inr (Sum.inl j) => (exists_algebraMap_eq_apply_sub_residueMap Vp hzζ hc ψ hψ ⟨C.y j, freeParams_mem C j⟩).choose
  | Sum.inr (Sum.inr k) => (exists_algebraMap_eq_apply_sub_residueMap Vp hzζ hc ψ hψ ⟨C.W k, residueBasisLift_mem C k⟩).choose

noncomputable def evalPointFin (x : Fin (numVars C)) : O := evalPoint Vp C hzζ hc ψ hψ hmz hπR ((varsEquivFin C).symm x)

theorem evalPointFin_varsEquivFin (s : TaylorVars C) : evalPointFin Vp C hzζ hc ψ hψ hmz hπR (varsEquivFin C s) = evalPoint Vp C hzζ hc ψ hψ hmz hπR s := by
  simp [evalPointFin]

theorem v_evalPointFin_lt_one (x : Fin (numVars C)) : Vp.v (evalPointFin Vp C hzζ hc ψ hψ hmz hπR x) < 1 := by
  unfold evalPointFin
  rcases (varsEquivFin C).symm x with i | j | k
  · exact (exists_algebraMap_eq_extendedCharacter_single_sub_one Vp C (le_support_of_liesOverSeminormPoint Vp hzζ hc) ψ hψ hmz hπR i).choose_spec.2
  · exact (exists_algebraMap_eq_apply_sub_residueMap Vp hzζ hc ψ hψ ⟨C.y j, freeParams_mem C j⟩).choose_spec.2
  · exact (exists_algebraMap_eq_apply_sub_residueMap Vp hzζ hc ψ hψ ⟨C.W k, residueBasisLift_mem C k⟩).choose_spec.2

end ResidueExpansion

namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPowerSeries NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  [IsDomain O] {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
  {π : IdealSheaf kb K} {R : Subalgebra kb K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R)) (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K)
  (h0 : ∀ f, constantCoeff (τT f) = f) (hco : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) (τT f))
  (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT)
  {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hzζ : LiesOverSeminormPoint z ζ) (hc : ζ.HasCenterOn R)
  (ψ : R →+* FractionRing O) (hψ : IsUnitBallPoint Vp π R z ψ)
  (hmz : ∀ m ∈ boundaryMonoid π R, z.seminorm m ≠ 0) (hπR : π R ⊆ (R : Set K))
  (ev : MvPowerSeries (Fin (numVars C)) O →+* O) (hev : IsPowerSeriesEval Vp (evalPointFin Vp C hzζ hc ψ hψ hmz hπR) ev)

include hT hev in
theorem apply_freeParams_eq_evalResidueExpansion (j : Fin C.c) :
    ψ ⟨C.y j, freeParams_mem C j⟩ = evalResidueExpansion Vp C τT h0 hco hzζ hc ev ⟨C.y j, freeParams_mem C j⟩ := by
  rw [evalResidueExpansion, RingHom.comp_apply, RingHom.comp_apply,
    eval_residueExpansion_eq_add_of_eq_C_add_X Vp C τT h0 hco hzζ hc _ _ (numberedTaylorMap_freeParams C τT hT j) _ ev hev, evalPointFin_varsEquivFin, map_add, algebraMap_integralResidueMap,
    show evalPoint Vp C hzζ hc ψ hψ hmz hπR (Sum.inr (Sum.inl j)) =
      (exists_algebraMap_eq_apply_sub_residueMap Vp hzζ hc ψ hψ ⟨C.y j, freeParams_mem C j⟩).choose from rfl,
    (exists_algebraMap_eq_apply_sub_residueMap Vp hzζ hc ψ hψ ⟨C.y j, freeParams_mem C j⟩).choose_spec.1]
  ring

include hT hev in
theorem apply_residueBasisLift_eq_evalResidueExpansion (k : Fin C.d) :
    ψ ⟨C.W k, residueBasisLift_mem C k⟩ = evalResidueExpansion Vp C τT h0 hco hzζ hc ev ⟨C.W k, residueBasisLift_mem C k⟩ := by
  rw [evalResidueExpansion, RingHom.comp_apply, RingHom.comp_apply,
    eval_residueExpansion_eq_add_of_eq_C_add_X Vp C τT h0 hco hzζ hc _ _ (numberedTaylorMap_residueBasisLift C τT hT k) _ ev hev, evalPointFin_varsEquivFin, map_add, algebraMap_integralResidueMap,
    show evalPoint Vp C hzζ hc ψ hψ hmz hπR (Sum.inr (Sum.inr k)) =
      (exists_algebraMap_eq_apply_sub_residueMap Vp hzζ hc ψ hψ ⟨C.W k, residueBasisLift_mem C k⟩).choose from rfl,
    (exists_algebraMap_eq_apply_sub_residueMap Vp hzζ hc ψ hψ ⟨C.W k, residueBasisLift_mem C k⟩).choose_spec.1]
  ring

include hT hev in
theorem apply_laurentMonomial_eq_evalResidueExpansion {q : Fin C.r → ℤ} (hq : q ∈ C.Q) :
    ψ ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ = evalResidueExpansion Vp C τT h0 hco hzζ hc ev ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ := by
  rw [evalResidueExpansion, RingHom.comp_apply, RingHom.comp_apply, residueExpansion_laurentMonomial Vp C τT h0 hco hzζ hc hT hq, map_mul, hev.2.1,
    map_mul, algebraMap_integralResidueMap, algebraMap_eval_prodOnePlusXPow Vp C _ ev hev q, apply_laurentMonomial_eq_residueMap_mul_prod Vp C (le_support_of_liesOverSeminormPoint Vp hzζ hc) ψ hψ hmz hπR hq]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rw [evalPointFin_varsEquivFin, map_add, map_one,
    show evalPoint Vp C hzζ hc ψ hψ hmz hπR (Sum.inl i) = (exists_algebraMap_eq_extendedCharacter_single_sub_one Vp C (le_support_of_liesOverSeminormPoint Vp hzζ hc) ψ hψ hmz hπR i).choose from rfl,
    (exists_algebraMap_eq_extendedCharacter_single_sub_one Vp C (le_support_of_liesOverSeminormPoint Vp hzζ hc) ψ hψ hmz hπR i).choose_spec.1]
  ring

end ResidueExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
