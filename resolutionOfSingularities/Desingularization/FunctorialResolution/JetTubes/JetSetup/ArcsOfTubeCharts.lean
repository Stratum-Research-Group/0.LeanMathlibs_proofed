import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalAndJacobianNorms
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeConstants
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct

noncomputable section

private lemma ChartFittingNorms.coverAlgebraMap_apply {R A X : Type u} [CommRing R] [CommRing A] [CommRing X] [Algebra R A] [Algebra R X]
    (T : A) {ι : Type} (u : ι → SmoothCoverDescent.TensorFiber R A X) (a : A) (α : ι) :
    (algebraMap A (SmoothCoverDescent.CoverProduct T u) a) (some α) =
      algebraMap (SmoothCoverDescent.TensorFiber R A X) (Localization.Away (u α)) (algebraMap A (SmoothCoverDescent.TensorFiber R A X) a) := rfl

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

lemma shiftedCoord_eq {Λ : Type u} [CommRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ) (l : Fin S.L) :
    S.constantValues ξ l = ξ (S.parameterSubstitution (MvPolynomial.X (Sum.inl l))) := by
  simp only [constantValues, coefficientMapValues, tValue, aValues, parameterSubstitution, MvPolynomial.aeval_X,
    Sum.elim_inl, map_add, map_mul, map_pow]

section

variable (T6 : S.TubeCover) (h : MvPolynomial (Fin S.L) k) {R Aa : Type u} [CommRing R] [CommRing Aa]
  [Algebra R Aa] [Algebra R (S.AwayShiftedCoord h)] [Algebra k Aa] (T : Aa)

variable {κ : Type u} [Field κ] [Algebra k κ]

private lemma arc_factors_through_tube_chart (z : HahnArc k κ (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) (algebraMap Aa _ T)) (α : S.TubeIndex)
    (g : Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α) →+* HahnRing κ)
    (hg : ∀ x, z.toAlgHom x = g (x (some α))) (a : Aa) :
    g (algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) _ (algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) a)) =
      z.toAlgHom (algebraMap Aa (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) a) := by
  exact (hg (algebraMap Aa _ a)).symm

def arcOfTubeChart (Hk : ∀ c : k, algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap k Aa c) = S.toTensorChart h (algebraMap k S.ParameterRing c))
    (z : HahnArc k κ (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) (algebraMap Aa _ T)) (α : S.TubeIndex)
    (g : Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α) →+* HahnRing κ)
    (hg : ∀ x, z.toAlgHom x = g (x (some α))) :
    S.ParameterRing →ₐ[k] HahnRing κ where
  toRingHom := (g.comp (algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) _)).comp (S.toTensorChart h)
  commutes' c :=
    ((RingHom.comp_apply _ _ _).trans (RingHom.comp_apply _ _ _)).trans
      ((congrArg (fun x => g (algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h))
          (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α)) x)) (Hk c).symm).trans
        ((S.arc_factors_through_tube_chart h T z α g hg _).trans
          ((congrArg z.toAlgHom (IsScalarTower.algebraMap_apply k Aa (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) c).symm).trans
            (z.toAlgHom.commutes c))))

private lemma frameCoord_mul_eq_map (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (α : S.TubeIndex) :
    S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1 = ξ (S.frameCoordHom (MvPolynomial.X (some α.1.1) * MvPolynomial.X (some α.1.2.1))) := by
  rw [frameCoordHom_X_mul_X, map_mul, frameCoordinates_eq_eval, frameCoordinates_eq_eval]

private lemma arcOfTubeChart_apply (Hk : ∀ c : k, algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap k Aa c) = S.toTensorChart h (algebraMap k S.ParameterRing c))
    (z : HahnArc k κ (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) (algebraMap Aa _ T)) (α : S.TubeIndex)
    (g : Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α) →+* HahnRing κ)
    (hg : ∀ x, z.toAlgHom x = g (x (some α))) (x : S.ParameterRing) :
    S.arcOfTubeChart h T Hk z α g hg x = g (algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) _ (S.toTensorChart h x)) := by
  rfl

def PointDataProperty : Prop :=
  ∀ (_HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (MvPolynomial.X none))
      (_Hk : ∀ c : k, algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap k Aa c) = S.toTensorChart h (algebraMap k S.ParameterRing c))
      (_HIn : ∀ (κ : Type u) [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] HahnRing κ),
        (∃ w : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) →+* HahnRing κ, (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h)) →
        S.tValue ξ ≠ 0 → hahnNorm (S.tValue ξ) < 1 →
        S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
          (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
          (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)))
      (z : HahnArc k κ (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) (algebraMap Aa _ T)),
      ∃ (α : S.TubeIndex) (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1)
        (hxu : IsUnit (S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1)),
        (∀ (a : Aa) (x : S.ParameterRing), algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) a = S.toTensorChart h x →
          ξ x = z.toAlgHom (algebraMap Aa (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) a)) ∧
        supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
            ((S.tubeChartAt T6 α).embeddingData.vanishingIdeal S.innerBound) ≤ hahnNorm (S.tValue ξ) ^ S.innerBound ∧
        supNorm z (SetLike.coe (S.coverJacobianIdeal h (R := R) T T6)) =
          supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
            ((S.tubeChartAt T6 α).embeddingData.jacobianIdeal S.tubeLevel) ∧
        supNorm z (SetLike.coe (S.coverNormalIdeal h (R := R) T T6)) =
          max (supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
              ((S.tubeChartAt T6 α).embeddingData.newtonIdeal S.tubeLevel))
            (hahnNorm (S.tValue ξ) ^ S.M *
              supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
                ((S.tubeChartAt T6 α).embeddingData.jacobianIdeal S.tubeLevel))

private lemma generator_congr {ν ν' : ℕ × ℕ} (e : ν = ν') {x : K} (hx : x ∈ Q.piece ν) (hx' : x ∈ Q.piece ν') :
    Q.generator hx' = Q.generator hx := by
  subst e
  rfl

private lemma index_eq_of_factors {R₀ A₀ X₀ : Type u} [CommRing R₀] [CommRing A₀] [CommRing X₀] [Algebra R₀ A₀]
    [Algebra R₀ X₀] (T₀ : A₀) {ι : Type} (u : ι → SmoothCoverDescent.TensorFiber R₀ A₀ X₀)
    (φ : SmoothCoverDescent.CoverProduct T₀ u → HahnRing κ) {α α' : ι}
    (g : Localization.Away (SmoothCoverDescent.coverFamily T₀ u (some α)) →+* HahnRing κ)
    (g' : Localization.Away (SmoothCoverDescent.coverFamily T₀ u (some α')) →+* HahnRing κ)
    (hg : ∀ x, φ x = g (x (some α))) (hg' : ∀ x, φ x = g' (x (some α'))) : α' = α := by
  classical
  by_contra hne
  let e : SmoothCoverDescent.CoverProduct T₀ u :=
    Pi.single (M := fun o => Localization.Away (SmoothCoverDescent.coverFamily T₀ u o)) (some α) 1
  have h1 : e (some α) = 1 := Pi.single_eq_same _ _
  have h2 : e (some α') = 0 :=
    Pi.single_eq_of_ne (fun h => hne (Option.some_injective _ h)) _
  have h3 : g (e (some α)) = g' (e (some α')) := (hg e).symm.trans (hg' e)
  rw [h1, h2, map_one, map_zero] at h3
  exact one_ne_zero h3

private lemma hom_eq_of_factors {R₀ A₀ X₀ : Type u} [CommRing R₀] [CommRing A₀] [CommRing X₀] [Algebra R₀ A₀]
    [Algebra R₀ X₀] (T₀ : A₀) {ι : Type} (u : ι → SmoothCoverDescent.TensorFiber R₀ A₀ X₀)
    (φ : SmoothCoverDescent.CoverProduct T₀ u → HahnRing κ) {α : ι}
    (g g' : Localization.Away (SmoothCoverDescent.coverFamily T₀ u (some α)) →+* HahnRing κ)
    (hg : ∀ x, φ x = g (x (some α))) (hg' : ∀ x, φ x = g' (x (some α))) : g' = g := by
  classical
  refine RingHom.ext fun y => ?_
  let e : SmoothCoverDescent.CoverProduct T₀ u :=
    Pi.single (M := fun o => Localization.Away (SmoothCoverDescent.coverFamily T₀ u o)) (some α) y
  have h1 : e (some α) = y := Pi.single_eq_same _ _
  have h3 : g' (e (some α)) = g (e (some α)) := (hg' e).symm.trans (hg e)
  rwa [h1] at h3

private lemma sSup_congr_of_factors {R₀ A₀ X₀ : Type u} [CommRing R₀] [CommRing A₀] [CommRing X₀] [Algebra R₀ A₀]
    [Algebra R₀ X₀] (T₀ : A₀) {ι : Type} (u : ι → SmoothCoverDescent.TensorFiber R₀ A₀ X₀)
    (φ : SmoothCoverDescent.CoverProduct T₀ u → HahnRing κ) (I : (α : ι) → Ideal (Localization.Away (u α))) {α α' : ι}
    (g : Localization.Away (SmoothCoverDescent.coverFamily T₀ u (some α)) →+* HahnRing κ)
    (g' : Localization.Away (SmoothCoverDescent.coverFamily T₀ u (some α')) →+* HahnRing κ)
    (hg : ∀ x, φ x = g (x (some α))) (hg' : ∀ x, φ x = g' (x (some α'))) :
    sSup ((fun x => hahnNorm (g' x)) '' (I α' : Set (Localization.Away (u α')))) =
      sSup ((fun x => hahnNorm (g x)) '' (I α : Set (Localization.Away (u α)))) := by
  obtain rfl := index_eq_of_factors T₀ u φ g g' hg hg'
  obtain rfl := hom_eq_of_factors T₀ u φ g g' hg hg'
  rfl

private lemma supNorm_vanishingIdeal_le (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (α : S.TubeIndex)
    (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1) (hxu : IsUnit (S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1))
    (hIn : S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
      (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
      (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))) :
    supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
        ((S.tubeChartAt T6 α).embeddingData.vanishingIdeal S.innerBound) ≤ hahnNorm (S.tValue ξ) ^ S.innerBound := by
  classical
  obtain ⟨lam, hlam, hlev⟩ := hIn
  let I : Ideal (HahnRing κ) := Ideal.span {S.tValue ξ ^ S.innerBound}
  let σ := (S.baseMap ((Ideal.Quotient.mkₐ k I).comp ξ)).toRingHom
  let Pb := jetHomToLevelPoint S.isJetOf S.presented σ lam
  have hcoord : ∀ l, Pb.1.eval (Q.generator (S.isJetOf.1 l)) = lam.coords l := fun l =>
    jetHomToRingHom_generator S.isJetOf S.presented σ lam l
  have hx : ∀ l, Pb.1.eval (Q.generator (S.isJetOf.1 l)) = Ideal.Quotient.mk I (S.uValues ξ l) := by
    intro l
    rw [hcoord, hlam, frameCoordinates_eq_eval, frameCoordinates_eq_eval]
    rfl
  have hbase : ∀ c, Pb.1.eval ((algebraMap A Q.bigradedAlgebra) (quotientLift (Q.baseIdeal ^ m) (S.truncatedJetMap c))) =
      Ideal.Quotient.mk I ((S.baseMap ξ).toRingHom c) := fun c => Pb.2.2 c
  have hg₁ : Q.generator (α.2.1 ▸ S.isJetOf.1 α.1.1) = Q.generator (S.isJetOf.1 α.1.1) :=
    generator_congr α.2.1 _ _
  have hg₂ : Q.generator (α.2.2 ▸ S.isJetOf.1 α.1.2.1) = Q.generator (S.isJetOf.1 α.1.2.1) :=
    generator_congr α.2.2 _ _
  have hu : IsUnit (Pb.1.eval (Q.generator (α.2.1 ▸ S.isJetOf.1 α.1.1) * Q.generator (α.2.2 ▸ S.isJetOf.1 α.1.2.1))) := by
    rw [map_mul, hg₁, hg₂, hx, hx, ← map_mul]
    exact hxu.map _
  have hfl : Pb.1.eval (Q.generator (Q.piece_step 0 α.1.2.2.2 (α.2.2 ▸ S.isJetOf.1 α.1.2.1))) =
      Ideal.Quotient.mk I (S.tValue ξ) * Pb.1.eval (Q.generator (α.2.2 ▸ S.isJetOf.1 α.1.2.1)) := by
    have hs := S.eval_generator_shift σ Pb.1.eval Pb.2.1 Pb.2.2 α.1.2.1 0 α.1.2.2.2 α.2.2
    refine hs.trans ?_
    simp only [hcoord, hlam]
    rw [hlev α.1.2.1 0 α.1.2.2.2 α.2.2, hg₂, hcoord, hlam]
    rfl
  have hfac : ∀ e, Ideal.Quotient.mk I
      (S.chartEvaluation α.1.1 α.1.2.1 (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu e) =
      IsLocalization.Away.lift _ hu ((S.tubeChartAt T6 α).embeddingData.restriction e) := by
    intro e
    have hext : (Ideal.Quotient.mk I).comp
        (S.chartEvaluation α.1.1 α.1.2.1 (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu).toRingHom =
        (IsLocalization.Away.lift _ hu).comp (S.tubeChartAt T6 α).embeddingData.restriction.toRingHom := by
      refine IsLocalization.ringHom_ext (Submonoid.powers
        (MvPolynomial.X (some α.1.1) * MvPolynomial.X (some α.1.2.1) :
          _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q
            S.jetData.rank))
        (RingHom.ext fun y => ?_)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [chartEvaluation_algebraMap, TubeChart.embeddingData_map]
      exact S.ambientEvaluation_mod (S.baseMap ξ).toRingHom (S.tValue ξ) (S.uValues ξ) I Pb.1 Pb.2.1 hbase hx
        _ _ hu hfl y
    exact congrArg (fun f => f e) hext
  have hpar : (S.tubeChartAt T6 α).fiberData.parameter =
      (S.tubeChartAt T6 α).embeddingData.restriction (S.tubeChartAt T6 α).embeddingData.parameter := by
    rw [(S.tubeChartAt T6 α).embeddingData_parameter, TubeChart.embeddingData_map,
      (S.tubeChartAt T6 α).fiberData_parameter, chartPolynomialEval.eq_1, MvPolynomial.eval₂Hom_X']
  apply ValuativeCriterion.supNorm_le
  intro a ha
  rw [tubePoint_apply]
  have hres : (S.tubeChartAt T6 α).embeddingData.restriction a ∈
      Ideal.span {(S.tubeChartAt T6 α).fiberData.parameter ^ S.innerBound} := by
    rw [FormalTubes.EtaleCoordinateChart.vanishingIdeal.eq_1] at ha
    exact ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hres
  have hzero : Ideal.Quotient.mk I
      (S.chartEvaluation α.1.1 α.1.2.1 (S.baseMap ξ) (S.tValue ξ) (S.uValues ξ) hxu a) = 0 := by
    rw [hfac, ← hc, map_mul, map_pow, hpar, ← hfac, chartEvaluation_parameter, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  rw [← hd, HahnNorm.hahnNorm_mul, TruncatedLifts.norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (HahnNorm.hahnNorm_nonneg _) _) (HahnNorm.hahnNorm_le_one _)

private theorem point_data_property_of_hypotheses (HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (MvPolynomial.X none))
    (Hk : ∀ c : k, algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap k Aa c) = S.toTensorChart h (algebraMap k S.ParameterRing c))
    (HIn : ∀ (κ : Type u) [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] HahnRing κ),
      (∃ w : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) →+* HahnRing κ, (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h)) →
      S.tValue ξ ≠ 0 → hahnNorm (S.tValue ξ) < 1 →
      S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
        (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
        (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)))
    (z : HahnArc k κ (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) (algebraMap Aa _ T)) :
    ∃ (α : S.TubeIndex) (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1)
      (hxu : IsUnit (S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1)),
      (∀ (a : Aa) (x : S.ParameterRing), algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) a = S.toTensorChart h x →
        ξ x = z.toAlgHom (algebraMap Aa (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) a)) ∧
      supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
          ((S.tubeChartAt T6 α).embeddingData.vanishingIdeal S.innerBound) ≤ hahnNorm (S.tValue ξ) ^ S.innerBound ∧
      supNorm z (SetLike.coe (S.coverJacobianIdeal h (R := R) T T6)) =
        supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
          ((S.tubeChartAt T6 α).embeddingData.jacobianIdeal S.tubeLevel) ∧
      supNorm z (SetLike.coe (S.coverNormalIdeal h (R := R) T T6)) =
        max (supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
            ((S.tubeChartAt T6 α).embeddingData.newtonIdeal S.tubeLevel))
          (hahnNorm (S.tValue ξ) ^ S.M *
            supNorm (S.tubePoint T6 α.2.1 α.2.2 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) ξ ht0 ht1 hxu)
              ((S.tubeChartAt T6 α).embeddingData.jacobianIdeal S.tubeLevel)) := by
  refine (ChartFittingNorms.arc_on_cover_factors_through_chart (k := k) (κ := κ) (R := R) (A := Aa)
    (X := S.AwayShiftedCoord h) T (S.tubeChartUnit h (R := R) (Aa := Aa)) (S.tubeJacobianIdeal h (R := R) (Aa := Aa) T6)
    z).elim fun α hα => hα.elim fun g hgJ => ?_
  refine (ChartFittingNorms.arc_on_cover_factors_through_chart (k := k) (κ := κ) (R := R) (A := Aa)
    (X := S.AwayShiftedCoord h) T (S.tubeChartUnit h (R := R) (Aa := Aa)) (S.tubeNormalIdeal h (R := R) (Aa := Aa) T6)
    z).elim fun α' hα' => hα'.elim fun g' hgN => ?_
  obtain ⟨hg, hJ⟩ := hgJ
  obtain ⟨hg', hN⟩ := hgN
  let ξ := S.arcOfTubeChart h T Hk z α g hg
  have hξ : ∀ x, ξ x = g (algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) _ (S.toTensorChart h x)) :=
    fun x => S.arcOfTubeChart_apply h T Hk z α g hg x
  have hpt : ∀ (a : Aa) (x : S.ParameterRing),
      algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) a = S.toTensorChart h x →
        ξ x = z.toAlgHom (algebraMap Aa (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) a) :=
    fun a x hax => (hξ x).trans ((congrArg (fun w => g (algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h))
      (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α)) w)) hax.symm).trans
        (S.arc_factors_through_tube_chart h T z α g hg a))
  have htv : S.tValue ξ = z.toAlgHom (algebraMap Aa _ T) := hpt T (MvPolynomial.X none) HT
  have ht0 : S.tValue ξ ≠ 0 := fun h0 => z.parameter_ne_zero (htv.symm.trans h0)
  have ht1 : hahnNorm (S.tValue ξ) < 1 := lt_of_eq_of_lt (congrArg hahnNorm htv) z.hahnNorm_parameter_lt_one
  have hxu : IsUnit (S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1) :=
    (congrArg IsUnit ((S.frameCoord_mul_eq_map ξ α).trans (hξ _))).mpr
      ((IsLocalization.Away.algebraMap_isUnit (S.tubeChartUnit h (R := R) (Aa := Aa) α)).map g)
  exact ⟨α, ξ, ht0, ht1, hxu, hpt,
    S.supNorm_vanishingIdeal_le T6 ξ α ht0 ht1 hxu
      (HIn κ ξ ⟨g.comp (algebraMap _ _), RingHom.ext fun x => hξ x⟩ ht0 ht1),
    hJ.trans (S.norm_tubeJacobianIdeal T6 h α g ξ hξ ht0 ht1 hxu),
    (hN.trans (sSup_congr_of_factors T _ z.toAlgHom (S.tubeNormalIdeal h (R := R) (Aa := Aa) T6) g g' hg hg')).trans
      (S.norm_tubeNormalIdeal T6 h α g ξ hξ ht0 ht1 hxu)⟩

theorem point_data_property : S.PointDataProperty T6 h T (R := R) (κ := κ) := by
  unfold PointDataProperty
  intro HT Hk HIn z
  exact S.point_data_property_of_hypotheses T6 h T HT Hk HIn z

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
