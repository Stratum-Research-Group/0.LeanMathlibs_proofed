import Desingularization.FunctorialResolution.JetTubes.PointNorms.ChartPointsOfTubes
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Polynomial

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {κ : Type u} [Field κ] [Algebra k κ]

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}

lemma ChartComparison.distance_chart_point_at_tube (TA : S.TubeChart i j h₁ h₂) (yf : S.TubeRing i j →ₐ[k] HahnRing κ) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hyX : ∀ l, yf (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) = S.uValues ξ l)
    (hyC : ∀ c, yf (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) = S.baseMap ξ c)
    (hyN : yf (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)) = S.tValue ξ)
    (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) (hT : P.HasParameter (S.tValue ξ))
    (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1) :
    arcDist TA.embeddingData.coord yf ((S.chartPointOfTube TA P hu hPk hT ht0 ht1).toAlgHom.comp TA.embeddingData.restriction) =
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) := by
  have hg : (S.chartPointOfTube TA P hu hPk hT ht0 ht1).toAlgHom (Q.chartParameter h₁ h₂) = S.tValue ξ := by
    rw [← TA.fiberData_parameter]
    exact S.chartPointOfTube_parameter TA P hu hPk hT ht0 ht1
  rw [S.tube_distance_eq TA yf ξ hyX hyC hyN _ hg]
  have e : JetSetup.pointOfChart h₁ h₂ (S.chartPointOfTube TA P hu hPk hT ht0 ht1).toAlgHom.toRingHom =
      JetSetup.pointOfChart h₁ h₂ (P.toChart h₁ h₂ hu) := rfl
  rw [e, S.jetCoordinates_pointOfChart h₁ h₂ P hu, S.baseEval_pointOfChart h₁ h₂ P hu]

theorem ChartComparison.chart_point_at_tube (hκ : IsAlgClosed κ) (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hi : S.jetData.degree i = (a' + 1, 0))
    (hj : S.jetData.degree j = (0, b' + 1)) (TA : S.TubeChart i j h₁ h₂) (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j))
    (y : HahnArc k κ (S.TubeRing i j) TA.embeddingData.parameter)
    (hyX : ∀ l, y.toAlgHom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) = S.uValues ξ l)
    (hyC : ∀ c, y.toAlgHom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) = S.baseMap ξ c)
    (hyN : y.toAlgHom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)) = S.tValue ξ)
    (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (TA.embeddingData.vanishingIdeal S.innerBound) ≤ hahnNorm (S.tValue ξ) ^ S.innerBound) :
    hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (TA.embeddingData.jacobianIdeal S.tubeLevel) ∧
    (∀ P : Q.FibrePoint (HahnRing κ), P.HasParameter (S.tValue ξ) →
      (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < hahnNorm (S.tValue ξ) ^ S.fittingExponent →
      ∀ {n₁ n₁' : ℕ} {a₁ a₂ : K} (h₁' : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂' : a₂ ∈ Q.piece (0, n₁' + 1))
        (hP : IsUnit (P.eval (Q.generator h₁' * Q.generator h₂'))),
        fittingValueAtArc k P h₁' h₂' hP TA.fiberData.relativeDimension = _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (TA.embeddingData.jacobianIdeal S.tubeLevel) ∧
        (1 ≤ TA.fiberData.relativeDimension → fittingValueAtArc k P h₁' h₂' hP (TA.fiberData.relativeDimension - 1) = 0)) ∧
    max (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (TA.embeddingData.newtonIdeal S.tubeLevel)) (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (TA.embeddingData.jacobianIdeal S.tubeLevel) * hahnNorm (S.tValue ξ) ^ S.M) =
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (TA.embeddingData.jacobianIdeal S.tubeLevel) * max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M) ∧
    ∃ P₀ : Q.FibrePoint (HahnRing κ), P₀.HasParameter (S.tValue ξ) ∧
      (∀ c : k, P₀.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) ∧
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ) (S.formalPointSectionValues P₀) ≤ hahnNorm (S.tValue ξ) ^ (S.innerBound - S.fittingExponent) ∧
      max (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ) (S.formalPointSectionValues P₀)) (hahnNorm (S.tValue ξ) ^ S.M) =
        max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M) := by
  have hyT : y.toAlgHom TA.embeddingData.parameter = S.tValue ξ :=
    (congrArg (fun a => y.toAlgHom a) TA.embeddingData_parameter).trans hyN
  have ht0 : S.tValue ξ ≠ 0 := hyT ▸ y.parameter_ne_zero
  have ht1 : hahnNorm (S.tValue ξ) < 1 := hyT ▸ y.hahnNorm_parameter_lt_one
  have hAA := S.tube_chart_conclusion TA κ y hκ (by rw [hyT]; exact hI)
  simp only [hyT, TA.fiberData_height] at hAA
  obtain ⟨hA1, hA2, ⟨P₀, hP₀t, hP₀d, hP₀min, hP₀eq⟩, -⟩ := hAA
  have hfe1 : hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ 1 :=
    pow_le_one₀ (HahnNorm.hahnNorm_nonneg _) ht1.le
  have hdist : ∀ (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
      (hPk : ∀ c : k, P.eval ((algebraMap A Q.bigradedAlgebra) ((algebraMap k A) c)) = (algebraMap k (HahnRing κ)) c)
      (hT : P.HasParameter (S.tValue ξ)),
      arcDist TA.embeddingData.coord y.toAlgHom
          ((S.chartPointOfTube TA P hu hPk hT ht0 ht1).toAlgHom.comp TA.embeddingData.restriction) =
        S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) :=
    fun P hu hPk hT => ChartComparison.distance_chart_point_at_tube S TA y.toAlgHom ξ hyX hyC hyN P hu hPk hT ht0 ht1
  let P₁ := JetSetup.pointOfChart h₁ h₂ P₀.toAlgHom.toRingHom
  have hP₀c : P₀.toAlgHom (Q.chartParameter h₁ h₂) = S.tValue ξ :=
    (congrArg (fun a => P₀.toAlgHom a) TA.fiberData_parameter.symm).trans hP₀t
  have hd₁ : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₁) (S.arcSectionValues ξ) (S.formalPointSectionValues P₁) = arcDist TA.embeddingData.coord y.toAlgHom (P₀.toAlgHom.comp TA.embeddingData.restriction) :=
    (S.tube_distance_eq TA y.toAlgHom ξ hyX hyC hyN P₀.toAlgHom hP₀c).symm
  have hP₁T : P₁.HasParameter (S.tValue ξ) := JetSetup.pointOfChart_isParameter h₁ h₂ _ _ hP₀c
  have hP₁k : ∀ c : k, P₁.eval ((algebraMap A Q.bigradedAlgebra) ((algebraMap k A) c)) = (algebraMap k (HahnRing κ)) c := by
    intro c
    rw [JetSetup.pointOfChart_eval]
    exact P₀.toAlgHom.commutes c
  have hmin : ∀ P ∈ {P : Q.FibrePoint (HahnRing κ) | P.HasParameter (S.tValue ξ) ∧ ∀ c : k, P.eval ((algebraMap A Q.bigradedAlgebra) ((algebraMap k A) c)) = (algebraMap k (HahnRing κ)) c},
      max (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₁) (S.arcSectionValues ξ) (S.formalPointSectionValues P₁)) (hahnNorm (S.tValue ξ) ^ S.M) ≤ max (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P)) (hahnNorm (S.tValue ξ) ^ S.M) := by
    rintro P ⟨hT, hPk⟩
    rcases lt_or_ge (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P)) 1 with hlt | hge
    · have hu := S.isUnit_chart_of_jetDistance_lt_one hi hj h₁ h₂ ξ hxu P hlt
      rw [hd₁, ← hdist P hu hPk hT]
      exact hP₀min _ (S.chartPointOfTube_parameter TA P hu hPk hT ht0 ht1)
    · have h1 : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₁) (S.arcSectionValues ξ) (S.formalPointSectionValues P₁) ≤ 1 := by
        rw [hd₁]; exact hP₀d.trans (pow_le_one₀ (HahnNorm.hahnNorm_nonneg _) ht1.le)
      exact max_le_max (h1.trans hge) le_rfl
  have hne : (((fun P => S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P)) '' {P : Q.FibrePoint (HahnRing κ) | P.HasParameter (S.tValue ξ) ∧ ∀ c : k, P.eval ((algebraMap A Q.bigradedAlgebra) ((algebraMap k A) c)) = (algebraMap k (HahnRing κ)) c})).Nonempty := ⟨_, P₁, ⟨hP₁T, hP₁k⟩, rfl⟩
  have hbdd : BddBelow ((fun P => S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P)) '' {P : Q.FibrePoint (HahnRing κ) | P.HasParameter (S.tValue ξ) ∧ ∀ c : k, P.eval ((algebraMap A Q.bigradedAlgebra) ((algebraMap k A) c)) = (algebraMap k (HahnRing κ)) c}) := ⟨0, by rintro _ ⟨P, -, rfl⟩; exact S.distance_nonneg _ _ _ _⟩
  have hffd : S.formalFiberDistance ξ = sInf ((fun P => S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P)) '' {P : Q.FibrePoint (HahnRing κ) | P.HasParameter (S.tValue ξ) ∧ ∀ c : k, P.eval ((algebraMap A Q.bigradedAlgebra) ((algebraMap k A) c)) = (algebraMap k (HahnRing κ)) c}) := rfl
  have hkey : max (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₁) (S.arcSectionValues ξ) (S.formalPointSectionValues P₁)) (hahnNorm (S.tValue ξ) ^ S.M) = max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M) := by
    apply le_antisymm
    · refine not_lt.mp fun hcon => ?_
      rcases le_or_gt (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₁) (S.arcSectionValues ξ) (S.formalPointSectionValues P₁)) (hahnNorm (S.tValue ξ) ^ S.M) with hle | hc
      · rw [max_eq_right hle] at hcon
        exact absurd hcon (not_lt.mpr (le_max_right _ _))
      rw [max_eq_left hc.le] at hcon
      have hs : sInf ((fun P => S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P)) '' {P : Q.FibrePoint (HahnRing κ) | P.HasParameter (S.tValue ξ) ∧ ∀ c : k, P.eval ((algebraMap A Q.bigradedAlgebra) ((algebraMap k A) c)) = (algebraMap k (HahnRing κ)) c}) < S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₁) (S.arcSectionValues ξ) (S.formalPointSectionValues P₁) := by
        rw [← hffd]; exact lt_of_le_of_lt (le_max_left _ _) hcon
      obtain ⟨_, ⟨P, hP, rfl⟩, hPlt⟩ := exists_lt_of_csInf_lt hne hs
      have h2 := hmin P hP
      rw [max_eq_left hc.le] at h2
      exact absurd h2 (not_le.mpr (max_lt hPlt hc))
    · rw [hffd]
      exact max_le_max (csInf_le hbdd ⟨P₁, ⟨hP₁T, hP₁k⟩, rfl⟩) le_rfl
  refine ⟨hA1, ?_, ?_, ?_⟩
  · intro P hT hPk hd n₁ n₁' a₁ a₂ h₁' h₂' hP
    have hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)) :=
      S.isUnit_chart_of_jetDistance_lt_one hi hj h₁ h₂ ξ hxu P (lt_of_lt_of_le hd hfe1)
    have hind : ∀ D, fittingValueAtArc k P h₁' h₂' hP D = fittingValueAtArc k P h₁ h₂ hu D := fun D =>
      ChartFittingNorms.fittingNorm_chart_independent S.finiteType S.reesAlgebra_fg P h₁' h₂' h₁ h₂ hP hu D
    have hfit : ∀ D, fittingValueAtArc k P h₁ h₂ hu D =
        FormalTubes.supNorm (S.chartPointOfTube TA P hu hPk hT ht0 ht1) ↑(chartFittingIdeal k Q h₁ h₂ D) :=
      fun D => rfl
    constructor
    · rw [hind, hfit, ← JetSetup.fitting_chart_instance (k := k) h₁ h₂ TA.fiberData.parameter TA.fiberData_parameter]
      exact hA2 _ (S.chartPointOfTube_parameter TA P hu hPk hT ht0 ht1) (by rw [hdist]; exact hd)
    · intro hD
      rw [hind, hfit, ← JetSetup.fitting_chart_instance (k := k) h₁ h₂ TA.fiberData.parameter TA.fiberData_parameter,
        NewtonFamilies.fittingIdeal_below_rank_eq_bot k (Q.Chart h₁ h₂) TA.fiberData hD]
      exact ChartFittingNorms.sSup_norm_bot (P.toChart h₁ h₂ hu)
  · rw [hP₀eq, ← hd₁, hkey]
  · exact ⟨P₁, hP₁T, hP₁k, by rw [hd₁]; exact hP₀d, hkey⟩

private lemma hahnNorm_pow_eq {κ : Type u} [Field κ] (x : HahnRing κ) (n : ℕ) :
    hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, HahnNorm.hahnNorm_one]
  | succ n ih => rw [pow_succ, HahnNorm.hahnNorm_mul, ih, pow_succ]

private lemma generator_eq_of_degree_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (Q : BigradedData A K) {ν ν' : ℕ × ℕ} {x : K} (h : x ∈ Q.piece ν) (h' : x ∈ Q.piece ν') (e : ν = ν') :
    Q.generator h = Q.generator h' := by
  subst e; rfl

theorem ChartComparison.tube_condition_at_chart (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht1 : hahnNorm (S.tValue ξ) < 1)
    (hInFF : S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
      (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
      (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)))
    (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1)) (TA : S.TubeChart i j h₁ h₂)
    (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j)) (y : HahnArc k κ (S.TubeRing i j) TA.embeddingData.parameter)
    (hyX : ∀ l, y.toAlgHom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) = S.uValues ξ l)
    (hyC : ∀ c, y.toAlgHom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) = S.baseMap ξ c)
    (hyN : y.toAlgHom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)) = S.tValue ξ) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (TA.embeddingData.vanishingIdeal S.innerBound) ≤ hahnNorm (S.tValue ξ) ^ S.innerBound := by
  classical
  obtain ⟨lam, hlam, hlev⟩ := hInFF
  let J : Ideal (HahnRing κ) := Ideal.span {S.tValue ξ ^ S.innerBound}
  let σ := (S.baseMap ((Ideal.Quotient.mkₐ k J).comp ξ)).toRingHom
  let Pb := (Rees.jetHomToLevelPoint S.isJetOf S.presented σ lam).1
  have hPbLev : Pb.LiesOnLevel m := (Rees.jetHomToLevelPoint S.isJetOf S.presented σ lam).2.1
  have hPbσ : ∀ c, Pb.eval ((algebraMap A Q.bigradedAlgebra) (Rees.quotientLift (Q.baseIdeal ^ m) (S.truncatedJetMap c))) = σ c :=
    (Rees.jetHomToLevelPoint S.isJetOf S.presented σ lam).2.2
  have hcoord' : ∀ l, Pb.eval (Q.generator (S.isJetOf.left l)) = S.uValues ((Ideal.Quotient.mkₐ k J).comp ξ) l := by
    intro l
    have h1 : Pb.eval (Q.generator (S.isJetOf.left l)) = lam.coords l :=
      Rees.jetHomToRingHom_generator S.isJetOf S.presented σ lam l
    rw [h1, hlam]
  have hcoord : ∀ l, Pb.eval (Q.generator (S.isJetOf.left l)) = Ideal.Quotient.mk J (S.uValues ξ l) := by
    intro l
    rw [hcoord', S.frameCoordinates_eq_eval, S.frameCoordinates_eq_eval]
    rfl
  have hunit : IsUnit (Pb.eval (Q.generator h₁ * Q.generator h₂)) := by
    rw [map_mul, generator_eq_of_degree_eq Q h₁ (S.isJetOf.left i) hi.symm,
      generator_eq_of_degree_eq Q h₂ (S.isJetOf.left j) hj.symm, hcoord, hcoord, ← map_mul]
    exact hxu.map _
  have hpar : Pb.eval (Q.generator (Q.piece_step 0 b' h₂)) = Ideal.Quotient.mk J (S.tValue ξ) * Pb.eval (Q.generator h₂) := by
    have e1 := S.eval_generator_shift σ Pb.eval hPbLev hPbσ j 0 b' hj
    have e2 := hlev j 0 b' hj
    rw [generator_eq_of_degree_eq Q h₂ (S.isJetOf.left j) hj.symm, hcoord j]
    calc Pb.eval (Q.generator (Q.piece_step 0 b' h₂))
        = ∑ l, σ (S.jetData.levelMap j l) * Pb.eval (Q.generator (S.isJetOf.left l)) := e1
      _ = ∑ l, σ (S.jetData.levelMap j l) * S.uValues ((Ideal.Quotient.mkₐ k J).comp ξ) l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hcoord']
      _ = S.tValue ((Ideal.Quotient.mkₐ k J).comp ξ) * S.uValues ((Ideal.Quotient.mkₐ k J).comp ξ) j := e2
      _ = Ideal.Quotient.mk J (S.tValue ξ) * Ideal.Quotient.mk J (S.uValues ξ j) := by
          rw [S.frameCoordinates_eq_eval, S.frameCoordinates_eq_eval]
          rfl
  have hmod := fun z => S.ambientEvaluation_mod (S.baseMap ξ).toRingHom (S.tValue ξ) (S.uValues ξ) J Pb hPbLev
    (fun c => hPbσ c) hcoord h₁ h₂ hunit hpar z
  have hpoly : ((y.toAlgHom : S.TubeRing i j →+* HahnRing κ)).comp
      (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)) =
      S.ambientEvaluation (S.baseMap ξ).toRingHom (S.tValue ξ) (S.uValues ξ) := by
    rw [JetSetup.ambientEvaluation.eq_1]
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact hyC c
    · intro o
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      cases o with
      | none => exact hyN
      | some l => exact hyX l
  have hloc : (Ideal.Quotient.mk J).comp (y.toAlgHom : S.TubeRing i j →+* HahnRing κ) =
      (IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) hunit).comp
        (TA.embeddingData.restriction : S.TubeRing i j →+* Q.Chart h₁ h₂) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (MvPolynomial.X (some i) * MvPolynomial.X (some j) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank))
    refine RingHom.ext fun z => ?_
    have hz := congrArg (fun f => f z) hpoly
    simp only [RingHom.comp_apply] at hz ⊢
    rw [hz, hmod z]
    exact congrArg _ (TA.embeddingData_map z).symm
  have hzero : ∀ a ∈ TA.embeddingData.vanishingIdeal S.innerBound, Ideal.Quotient.mk J (y.toAlgHom a) = 0 := by
    intro a ha
    have h1 : Ideal.Quotient.mk J (y.toAlgHom a) =
        IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) hunit (TA.embeddingData.restriction a) := by
      have := congrArg (fun f => f a) hloc
      simpa using this
    rw [h1]
    have ha' : TA.embeddingData.restriction a ∈ Ideal.span {TA.fiberData.parameter ^ S.innerBound} := ha
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp ha'
    rw [← he, map_mul, map_pow, TA.fiberData_parameter, S.chartLift_parameter Pb _ h₁ h₂ hunit hpar, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero]
  have hbound : ∀ a ∈ TA.embeddingData.vanishingIdeal S.innerBound,
      hahnNorm (y.toAlgHom a) ≤ hahnNorm (S.tValue ξ) ^ S.innerBound := by
    intro a ha
    have hm : y.toAlgHom a ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (hzero a ha)
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hm
    rw [← he, HahnNorm.hahnNorm_mul, hahnNorm_pow_eq]
    calc hahnNorm e * hahnNorm (S.tValue ξ) ^ S.innerBound ≤ 1 * hahnNorm (S.tValue ξ) ^ S.innerBound :=
          mul_le_mul_of_nonneg_right (HahnNorm.hahnNorm_le_one e) (pow_nonneg (HahnNorm.hahnNorm_nonneg _) _)
      _ = hahnNorm (S.tValue ξ) ^ S.innerBound := one_mul _
  show sSup _ ≤ _
  apply csSup_le
  · exact Set.Nonempty.image _ ⟨0, Ideal.zero_mem _⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hbound a ha

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
