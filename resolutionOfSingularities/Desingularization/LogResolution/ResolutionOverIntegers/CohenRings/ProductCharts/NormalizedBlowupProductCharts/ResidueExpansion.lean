import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.UnitBallHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.IntegralResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

def UniformBallGaussNormBound (kb : Type u) [Field kb] : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] [CharP kb p] (Vp : PerfectCompleteValuation p O) (K : Type u) [Field K] [Algebra kb K]
  (π : IdealSheaf kb K) (R : Subalgebra kb K) (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R))
  (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (z : TiltPoint Vp kb K) (ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K),
  Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsPoint R → (∀ f, MvPowerSeries.constantCoeff (τT f) = f) → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT →
  (∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) (τT f)) → LiesOverSeminormPoint z ζ → ζ.HasCenterOn R →
  π R ⊆ (R : Set K) → (∀ m ∈ boundaryMonoid π R, z.seminorm m ≠ 0) → (∃ ϖ : O, Vp.v ϖ < 1 ∧ ∀ f ∈ π R, z.seminorm f ≤ (Vp.v ϖ : ℝ)) →
  (∀ ψ : R →+* FractionRing O, IsUnitBallPoint Vp π R z ψ → ∀ f : R,
      (fractionNorm Vp (ψ f) : ℝ) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f) ∧
      (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f) ≤ ζ.v f → (fractionNorm Vp (ψ f) : ℝ) = ζ.v f)) ∧
  ∀ (f : R) (c : ℝ), (∀ ψ : R →+* FractionRing O, IsUnitBallPoint Vp π R z ψ → (fractionNorm Vp (ψ f) : ℝ) ≤ c) →
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f) ≤ c

theorem IsUnitBallPoint.fractionNorm_sub_residueMap_lt_one {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    {k K : Type u} [Field k] [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K} {z : TiltPoint Vp k K}
    {φ : R →+* FractionRing O} (h : IsUnitBallPoint Vp π R z φ) (f : R) :
    (fractionNorm Vp (φ f - z.η (Subalgebra.inclusion h.1 f)) : ℝ) < 1 := by
  obtain ⟨hR, ϖ, h1, -, -, h2, -⟩ := h
  exact (h2 f).trans_lt (by exact_mod_cast h1)

theorem IsUnitBallPoint.fractionNorm_sub_lt_seminorm_of_mem_boundaryMonoid {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    {k K : Type u} [Field k] [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K} {z : TiltPoint Vp k K}
    {φ : R →+* FractionRing O} (h : IsUnitBallPoint Vp π R z φ) (f : R) (hf : (f : K) ∈ boundaryMonoid π R) :
    (fractionNorm Vp (φ f - z.η (Subalgebra.inclusion h.1 f)) : ℝ) < z.seminorm f := by
  obtain ⟨hR, ϖ, -, -, -, -, h2⟩ := h
  exact h2 f hf

namespace ResidueExpansion

open MvPowerSeries NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

abbrev TaylorVars {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR) : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.d

abbrev numVars {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR) : ℕ := Fintype.card (TaylorVars C)

noncomputable def varsEquivFin {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR) : TaylorVars C ≃ Fin (numVars C) :=
  Fintype.equivFin _

noncomputable def numberedTaylorMap {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)
    (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (Fin (numVars C)) K :=
  ((renameEquiv K (varsEquivFin C)).toAlgHom.restrictScalars (⊥ : Subfield kb)).comp τT

theorem numberedTaylorMap_apply {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)
    (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) (f : K) : numberedTaylorMap C τT f = rename (varsEquivFin C) (τT f) := rfl

theorem coeff_embDomain_numberedTaylorMap {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)
    (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) (f : K) (d : TaylorVars C →₀ ℕ) :
    coeff (Finsupp.embDomain (varsEquivFin C).toEmbedding d) (numberedTaylorMap C τT f) = coeff d (τT f) := by
  rw [numberedTaylorMap_apply]; exact coeff_embDomain_rename _ _ _

theorem exists_embDomain_varsEquivFin_eq {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)
    (x : Fin (numVars C) →₀ ℕ) : ∃ d : TaylorVars C →₀ ℕ, Finsupp.embDomain (varsEquivFin C).toEmbedding d = x := by
  refine ⟨Finsupp.equivMapDomain (varsEquivFin C).symm x, ?_⟩
  ext j
  obtain ⟨i, rfl⟩ := (varsEquivFin C).surjective j
  rw [show (varsEquivFin C) i = (varsEquivFin C).toEmbedding i from rfl, Finsupp.embDomain_apply_self]
  simp [Finsupp.equivMapDomain_apply]

theorem exists_coeff_numberedTaylorMap_eq {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)
    (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) (f : K) (x : Fin (numVars C) →₀ ℕ) :
    ∃ d, coeff x (numberedTaylorMap C τT f) = coeff d (τT f) := by
  obtain ⟨d, rfl⟩ := exists_embDomain_varsEquivFin_eq C x
  exact ⟨d, coeff_embDomain_numberedTaylorMap C τT f d⟩

noncomputable def numberedPresentation {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)
    (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K) (h0 : ∀ f, constantCoeff (τT f) = f) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb K where
  N := numVars C
  τ := numberedTaylorMap C τT
  id0 f := by rw [numberedTaylorMap_apply, constantCoeff_rename, h0]
  T := 1
  ε _ := true
  apply_radius := by rw [map_one, map_one]

end ResidueExpansion

namespace ResidueExpansion

open MvPowerSeries NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

section
variable {R : Subalgebra kb K} {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K}

theorem seminorm_eq_fractionNorm_of_mem (f : K) (hf : f ∈ z.R) : z.seminorm f = (fractionNorm Vp (z.η ⟨f, hf⟩) : ℝ) := by
  rw [TiltPoint.seminorm, dif_pos hf]

theorem le_support_of_liesOverSeminormPoint (hzζ : LiesOverSeminormPoint z ζ) (hc : ζ.HasCenterOn R) : R ≤ z.R := fun _ hx => hzζ.1 ▸ hc.1 hx

theorem seminorm_le_one_of_mem (hzζ : LiesOverSeminormPoint z ζ) (hc : ζ.HasCenterOn R) (f : K) (hf : f ∈ R) : z.seminorm f ≤ 1 := by
  rw [← hzζ.2 f]; exact (hc.2 f hf).1

theorem exists_residueMap_eq_algebraMap (hzζ : LiesOverSeminormPoint z ζ) (hc : ζ.HasCenterOn R) :
    ∀ x : R, ∃ c : O, z.η ⟨x, le_support_of_liesOverSeminormPoint Vp hzζ hc x.2⟩ = algebraMap O (FractionRing O) c := fun x => by
  have h1 := seminorm_le_one_of_mem Vp hzζ hc x x.2
  rw [seminorm_eq_fractionNorm_of_mem Vp (x : K) (le_support_of_liesOverSeminormPoint Vp hzζ hc x.2)] at h1
  obtain ⟨c, hc'⟩ := ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp _ (by exact_mod_cast h1)
  exact ⟨c, hc'.symm⟩

end

theorem v_eval_sub_constantCoeff_le {N : ℕ} (a : Fin N → O) (ev : MvPowerSeries (Fin N) O →+* O) (hev : IsPowerSeriesEval Vp a ev)
    (F : MvPowerSeries (Fin N) O) (s : ℝ≥0) (hs : s ≤ 1) (hF : ∀ d, Vp.v (coeff d F) ≤ s) :
    Vp.v (ev F - constantCoeff F) ≤ s * (Finset.univ.sup fun i => Vp.v (a i)) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from zero_le) with h0 | hpos
  · have hF0 : F = 0 := by
      ext d; apply Vp.eq_zero; have := hF d; rw [← h0] at this; exact le_antisymm this zero_le
    subst hF0; simp
  obtain ⟨ς, hς⟩ := Vp.exists_val s hpos hs
  have : ∀ d, ∃ e, coeff d F = ς * e := fun d => Vp.dvd_of_le _ _ (hς ▸ hF d)
  choose e he using this
  let E : MvPowerSeries (Fin N) O := fun d => e d
  have hFE : F = C ς * E := by
    ext d; rw [coeff_C_mul]; exact he d
  have hE : ∀ d : Fin N →₀ ℕ, ∑ i, d i < 1 → coeff d (E - C (constantCoeff E)) = 0 := by
    intro d hd
    have hd0 : d = 0 := by
      ext i
      have : d i ≤ ∑ j, d j := Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    subst hd0; simp
  have key := hev.2.2 1 _ hE
  rw [pow_one, map_sub, hev.2.1] at key
  rw [hFE, map_mul, map_mul, hev.2.1, constantCoeff_C, ← mul_sub, map_mul, hς]
  gcongr

end ResidueExpansion

namespace ResidueExpansion

open MvPowerSeries NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem residueMap_congr (z : TiltPoint Vp kb K) {u w : K} (h : u = w) (hu : u ∈ z.R) (hw : w ∈ z.R) :
    z.η ⟨u, hu⟩ = z.η ⟨w, hw⟩ := by subst h; rfl

section
variable {R : Subalgebra kb K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR) (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K)
  (h0 : ∀ f, constantCoeff (τT f) = f) (hco : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) (τT f))
  {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hzζ : LiesOverSeminormPoint z ζ) (hc : ζ.HasCenterOn R)

include hco in
theorem hasCoeffsIn_numberedPresentation_expansion : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) ((numberedPresentation C τT h0).τ f) := fun f hf x => by
  obtain ⟨d, hd⟩ := exists_coeff_numberedTaylorMap_eq C τT f (x : Fin (numVars C) →₀ ℕ)
  have := hco f hf d
  rw [← hd] at this
  exact this

noncomputable def residueExpansion : R →+* MvPowerSeries (Fin (numVars C)) O :=
  (MvPowerSeries.map (GaussNormEqSupOpenMoves.integralResidueMap Vp R z (le_support_of_liesOverSeminormPoint Vp hzζ hc) (exists_residueMap_eq_algebraMap Vp hzζ hc))).comp
    (GaussNormEqSupOpenMoves.expansionIn R (numberedPresentation C τT h0) (hasCoeffsIn_numberedPresentation_expansion C τT h0 hco))

theorem algebraMap_coeff_residueExpansion (f : R) (x : Fin (numVars C) →₀ ℕ) :
    algebraMap O (FractionRing O) (coeff x (residueExpansion Vp C τT h0 hco hzζ hc f)) =
      z.η ⟨coeff x (numberedTaylorMap C τT f), le_support_of_liesOverSeminormPoint Vp hzζ hc (hasCoeffsIn_numberedPresentation_expansion C τT h0 hco f f.2 x)⟩ :=
  GaussNormEqSupOpenMoves.coeff_expansionSeries Vp R (numberedPresentation C τT h0) z (le_support_of_liesOverSeminormPoint Vp hzζ hc) (exists_residueMap_eq_algebraMap Vp hzζ hc) (hasCoeffsIn_numberedPresentation_expansion C τT h0 hco) f x _

theorem v_coeff_residueExpansion_eq_seminorm (f : R) (x : Fin (numVars C) →₀ ℕ) :
    (Vp.v (coeff x (residueExpansion Vp C τT h0 hco hzζ hc f)) : ℝ) = z.seminorm (coeff x (numberedTaylorMap C τT f)) := by
  rw [seminorm_eq_fractionNorm_of_mem Vp (coeff x (numberedTaylorMap C τT f)) (le_support_of_liesOverSeminormPoint Vp hzζ hc (hasCoeffsIn_numberedPresentation_expansion C τT h0 hco f f.2 x)), ← algebraMap_coeff_residueExpansion,
    ExistsChartFormOfTiltPoint.norm_algebraMap]

include hco hc in
theorem bddAbove_range_toFun_coeff (f : R) : BddAbove (Set.range fun d => ζ.v (coeff d (τT f))) :=
  ⟨1, by rintro _ ⟨d, rfl⟩; exact (hc.2 _ (hco f f.2 d)).1⟩

theorem v_coeff_residueExpansion_le_gaussNorm (f : R) (x : Fin (numVars C) →₀ ℕ) :
    (Vp.v (coeff x (residueExpansion Vp C τT h0 hco hzζ hc f)) : ℝ) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f) := by
  rw [v_coeff_residueExpansion_eq_seminorm]
  obtain ⟨d, hd⟩ := exists_coeff_numberedTaylorMap_eq C τT f x
  rw [hd, ← hzζ.2]
  exact le_ciSup (bddAbove_range_toFun_coeff C τT hco hc f) d

theorem exists_lt_v_coeff_residueExpansion_of_lt_gaussNorm (f : R) (t : ℝ) (ht : t < Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f)) :
    ∃ x, t < Vp.v (coeff x (residueExpansion Vp C τT h0 hco hzζ hc f)) := by
  obtain ⟨d, hd⟩ := exists_lt_of_lt_ciSup ht
  refine ⟨Finsupp.embDomain (varsEquivFin C).toEmbedding d, ?_⟩
  rw [v_coeff_residueExpansion_eq_seminorm, coeff_embDomain_numberedTaylorMap, ← hzζ.2]; exact hd

include hco hc in
theorem gaussNorm_nonneg (f : R) : 0 ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f) :=
  le_trans (ζ.nonneg _) (le_ciSup (bddAbove_range_toFun_coeff C τT hco hc f) 0)

theorem algebraMap_constantCoeff_residueExpansion (f : R) : algebraMap O (FractionRing O) (constantCoeff (residueExpansion Vp C τT h0 hco hzζ hc f)) =
    z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩ := by
  rw [← coeff_zero_eq_constantCoeff_apply, algebraMap_coeff_residueExpansion]
  exact residueMap_congr Vp z (by rw [coeff_zero_eq_constantCoeff_apply]; exact (numberedPresentation C τT h0).id0 f) _ _

noncomputable def evalResidueExpansion (ev : MvPowerSeries (Fin (numVars C)) O →+* O) : R →+* FractionRing O :=
  (algebraMap O (FractionRing O)).comp (ev.comp (residueExpansion Vp C τT h0 hco hzζ hc))

theorem fractionNorm_evalResidueExpansion_sub_le (a : Fin (numVars C) → O) (ev : MvPowerSeries (Fin (numVars C)) O →+* O) (hev : IsPowerSeriesEval Vp a ev)
    (f : R) (s : ℝ≥0) (hs : s ≤ 1) (hF : ∀ x, Vp.v (coeff x (residueExpansion Vp C τT h0 hco hzζ hc f)) ≤ s) :
    fractionNorm Vp (evalResidueExpansion Vp C τT h0 hco hzζ hc ev f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) ≤
      s * (Finset.univ.sup fun i => Vp.v (a i)) := by
  rw [← algebraMap_constantCoeff_residueExpansion, evalResidueExpansion, RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ExistsChartFormOfTiltPoint.norm_algebraMap]
  exact v_eval_sub_constantCoeff_le Vp a ev hev _ s hs hF

theorem sup_v_lt_one {N : ℕ} (a : Fin N → O) (ha : ∀ i, Vp.v (a i) < 1) :
    (Finset.univ.sup fun i => Vp.v (a i)) < 1 := by
  rw [Finset.sup_lt_iff (by norm_num)]; intro i _; exact ha i

end
end ResidueExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
