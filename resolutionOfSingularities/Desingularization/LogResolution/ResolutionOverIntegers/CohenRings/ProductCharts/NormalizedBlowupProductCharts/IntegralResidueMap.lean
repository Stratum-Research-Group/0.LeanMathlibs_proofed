import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ExtendedCharacter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPowerSeries NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
  {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR) (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K)
  (h0 : ∀ f, constantCoeff (τT f) = f) (hco : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) (τT f))
  {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hzζ : LiesOverSeminormPoint z ζ) (hc : ζ.HasCenterOn R)

theorem freeParams_mem (j : Fin C.c) : C.y j ∈ R := by
  have : C.y j ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R := by
    rw [C.maxl]; exact Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)
  exact this.1

theorem residueBasisLift_mem (k : Fin C.d) : C.W k ∈ R := C.res.1 k

noncomputable abbrev integralResidueMap : R →+* O := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.integralResidueMap Vp R z (le_support_of_liesOverSeminormPoint Vp hzζ hc) (exists_residueMap_eq_algebraMap Vp hzζ hc)

theorem algebraMap_integralResidueMap (f : R) : algebraMap O (FractionRing O) (integralResidueMap Vp hzζ hc f) = z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.algebraMap_integralResidueMap Vp R z _ _ f

theorem residueExpansion_eq_map (f : R) (G : MvPowerSeries (Fin (numVars C)) R)
    (hG : MvPowerSeries.map (algebraMap R K) G = numberedTaylorMap C τT f) :
    residueExpansion Vp C τT h0 hco hzζ hc f = MvPowerSeries.map (integralResidueMap Vp hzζ hc) G := by
  show MvPowerSeries.map (integralResidueMap Vp hzζ hc) (GaussNormEqSupOpenMoves.expansionIn R (numberedPresentation C τT h0) (hasCoeffsIn_numberedPresentation_expansion C τT h0 hco) f) = _
  congr 1
  apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.map_algebraMap_injective R (numVars C)
  rw [hG]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.apply_ringHomOfInjective _ _ _ _ f

theorem eval_residueExpansion_eq_add_of_eq_C_add_X (g : R) (s : Fin (numVars C)) (hg : numberedTaylorMap C τT g = MvPowerSeries.C (g : K) + X s)
    (a : Fin (numVars C) → O) (ev : MvPowerSeries (Fin (numVars C)) O →+* O) (hev : IsPowerSeriesEval Vp a ev) :
    ev (residueExpansion Vp C τT h0 hco hzζ hc g) = integralResidueMap Vp hzζ hc g + a s := by
  rw [residueExpansion_eq_map Vp C τT h0 hco hzζ hc g (MvPowerSeries.C g + X s) (by rw [map_add, map_C, map_X, hg]; rfl),
    map_add, map_C, map_X, map_add, hev.2.1, hev.1]

theorem numberedTaylorMap_freeParams (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT) (j : Fin C.c) :
    numberedTaylorMap C τT (C.y j) = MvPowerSeries.C (C.y j) + X (varsEquivFin C (Sum.inr (Sum.inl j))) := by
  rw [numberedTaylorMap_apply, hT.2.1 j, map_add, map_mul, rename_C, rename_C, rename_X, map_one, one_mul]

theorem numberedTaylorMap_residueBasisLift (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT) (k : Fin C.d) :
    numberedTaylorMap C τT (C.W k) = MvPowerSeries.C (C.W k) + X (varsEquivFin C (Sum.inr (Sum.inr k))) := by
  rw [numberedTaylorMap_apply, hT.2.2 k, map_add, map_mul, rename_C, rename_C, rename_X, map_one, one_mul]

theorem numberedTaylorMap_laurentMonomial (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT) (q : Fin C.r → ℤ) :
    numberedTaylorMap C τT (laurentMonomial C q) = MvPowerSeries.C (laurentMonomial C q) * map (Int.castRingHom K) (rename (varsEquivFin C) (prodOnePlusXPow C q)) := by
  rw [numberedTaylorMap_apply, apply_laurentMonomial_of_isLogTaylorTranslation C τT hT, map_mul, rename_C, rename_map]

theorem residueExpansion_laurentMonomial (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT) {q : Fin C.r → ℤ} (hq : q ∈ C.Q) :
    residueExpansion Vp C τT h0 hco hzζ hc ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ =
      MvPowerSeries.C (integralResidueMap Vp hzζ hc ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩) * map (Int.castRingHom O) (rename (varsEquivFin C) (prodOnePlusXPow C q)) := by
  rw [residueExpansion_eq_map Vp C τT h0 hco hzζ hc _ (MvPowerSeries.C ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ *
    map (Int.castRingHom R) (rename (varsEquivFin C) (prodOnePlusXPow C q)))]
  · have hi : (integralResidueMap Vp hzζ hc).comp (Int.castRingHom R) = Int.castRingHom O := RingHom.ext_int _ _
    rw [map_mul, map_C, MvPowerSeries.map_map, hi]
  · have hi : (algebraMap R K).comp (Int.castRingHom R) = Int.castRingHom K := RingHom.ext_int _ _
    rw [map_mul, map_C, MvPowerSeries.map_map, hi, numberedTaylorMap_laurentMonomial C τT hT]
    rfl

end ResidueExpansion

namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPowerSeries NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  [IsDomain O] {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
  {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)

theorem algebraMap_eval_prodOnePlusXPow (a : Fin (numVars C) → O) (ev : MvPowerSeries (Fin (numVars C)) O →+* O) (hev : IsPowerSeriesEval Vp a ev)
    (q : Fin C.r → ℤ) :
    algebraMap O (FractionRing O) (ev (MvPowerSeries.map (Int.castRingHom O) (rename (varsEquivFin C) (prodOnePlusXPow C q)))) =
      ∏ i, (algebraMap O (FractionRing O) (1 + a (varsEquivFin C (Sum.inl i)))) ^ (q i) := by
  let ρ : MvPowerSeries (TaylorVars C) ℤ →+* FractionRing O := (algebraMap O (FractionRing O)).comp
    (ev.comp ((MvPowerSeries.map (Int.castRingHom O)).comp (rename (R := ℤ) (varsEquivFin C)).toRingHom))
  have h1 : ∀ i, ρ (onePlusXUnit C i : MvPowerSeries (TaylorVars C) ℤ) = algebraMap O (FractionRing O) (1 + a (varsEquivFin C (Sum.inl i))) := by
    intro i
    rw [onePlusXUnit, IsUnit.unit_spec]
    simp only [ρ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, rename_X,
      map_X, hev.1]
  calc algebraMap O (FractionRing O) (ev (MvPowerSeries.map (Int.castRingHom O) (rename (varsEquivFin C) (prodOnePlusXPow C q))))
      = ((Units.map ρ.toMonoidHom (∏ i, onePlusXUnit C i ^ q i) : (FractionRing O)ˣ) : FractionRing O) := rfl
    _ = ∏ i, ((Units.map ρ.toMonoidHom (onePlusXUnit C i) : (FractionRing O)ˣ) : FractionRing O) ^ (q i) := by
      rw [map_prod]; simp only [map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    _ = _ := by
      congr 1; funext i; rw [Units.coe_map]; exact congrArg (· ^ q i) (h1 i)

end ResidueExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
