import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeNormBound
import Desingularization.FunctorialResolution.FormalTubes.ChartProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.GenericPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameChartsInFractionField
import Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.MapsIntoNormalCharts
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

namespace PointNorms

variable {κ : Type u} [Field κ]

theorem bddAbove_norm {X : Type*} (F : X → HahnRing κ) (T : Set X) : BddAbove ((fun a => hahnNorm (F a)) '' T) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, -, rfl⟩
  exact HahnNorm.hahnNorm_le_one _

theorem sSup_norm_nonneg {X : Type*} (F : X → HahnRing κ) (T : Set X) : 0 ≤ sSup ((fun a => hahnNorm (F a)) '' T) := by
  apply Real.sSup_nonneg
  rintro _ ⟨a, -, rfl⟩
  exact HahnNorm.hahnNorm_nonneg _

theorem sSup_norm_span {R : Type*} [CommRing R] (f : R →+* HahnRing κ) (G : Set R) :
    sSup ((fun a => hahnNorm (f a)) '' (Ideal.span G : Set R)) = sSup ((fun a => hahnNorm (f a)) '' G) := by
  apply le_antisymm
  · have key : ∀ a ∈ Ideal.span G, hahnNorm (f a) ≤ sSup ((fun a => hahnNorm (f a)) '' G) := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem x hx => exact le_csSup (bddAbove_norm (fun a => f a) G) ⟨x, hx, rfl⟩
      | zero => rw [map_zero, HahnNorm.hahnNorm_zero]; exact sSup_norm_nonneg (fun a => f a) G
      | add x y _ _ hx hy => rw [map_add]; exact (HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx hy)
      | smul r x _ hx =>
          rw [smul_eq_mul, map_mul, HahnNorm.hahnNorm_mul]
          exact (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _)).trans hx
    refine csSup_le ⟨_, 0, (Ideal.span G).zero_mem, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact key a ha
  · rcases Set.eq_empty_or_nonempty G with h | ⟨g, hg⟩
    · subst h
      rw [Set.image_empty, Real.sSup_empty]
      exact sSup_norm_nonneg (fun a => f a) _
    · exact csSup_le_csSup (bddAbove_norm (fun a => f a) _) ⟨_, g, hg, rfl⟩ (Set.image_mono Ideal.subset_span)

theorem supNorm_span_singleton {k A : Type u} [Field k] [Algebra k κ] [CommRing A] [Algebra k A] {T : A} (y : HahnArc k κ A T) (x : A) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (Ideal.span {x} : Set A) = hahnNorm (y.toAlgHom x) := by
  have h := sSup_norm_span (y.toAlgHom : A →+* HahnRing κ) ({x} : Set A)
  rw [Set.image_singleton, csSup_singleton] at h
  exact h

theorem supNorm_span_eq {k A : Type u} [Field k] [Algebra k κ] [CommRing A] [Algebra k A] {T : A} (y : HahnArc k κ A T)
    (G : Set A) : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (Ideal.span G : Set A) = _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y G := by
  exact sSup_norm_span (y.toAlgHom : A →+* HahnRing κ) G

end PointNorms

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}

theorem tube_chart_conclusion (TA : S.TubeChart i j h₁ h₂) : ArcApproximation TA.embeddingData S.innerBound S.M S.tubeLevel := by
  have hc : AdmissibleExponents TA.fiberData.fittingExponent S.h₃ S.innerBound S.M S.tubeLevel := by
    rw [TA.fiberData_height]
    exact S.consts
  exact arcApproximation_of_lemmas
    (unique_hahnSeries_point_lift_of_newton exists_unique_newton_lift
      fittingIdeal_kaehler_eq_jacobian_minors_mod_pow hahnNorm_properties)
    fittingIdeal_kaehler_eq_jacobian_minors_mod_pow hahnNorm_properties exists_unique_taylor_lift
    S.h₃ TA.bound_constant TA.embeddingData hc

variable {κ : Type u} [Field κ] [Algebra k κ]

theorem tube_distance_eq (TA : S.TubeChart i j h₁ h₂) (yf : S.TubeRing i j →ₐ[k] HahnRing κ) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hyX : ∀ l, yf (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) = S.uValues ξ l)
    (hyC : ∀ c, yf (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) = S.baseMap ξ c)
    (hyN : yf (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)) = S.tValue ξ)
    (g : Q.Chart h₁ h₂ →ₐ[k] HahnRing κ) (hgT : g (Q.chartParameter h₁ h₂) = S.tValue ξ) :
    arcDist TA.embeddingData.coord yf (g.comp TA.embeddingData.restriction) =
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates (pointOfChart h₁ h₂ g.toRingHom)) (S.arcSectionValues ξ)
        (S.formalPointSectionValues (pointOfChart h₁ h₂ g.toRingHom)) := by
  have hX : ∀ l, (g.comp TA.embeddingData.restriction) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) =
      S.formalPointCoordinates (pointOfChart h₁ h₂ g.toRingHom) (Sum.inl l) := by
    intro l
    rw [AlgHom.comp_apply, TA.embeddingData_map]
    unfold chartPolynomialEval
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hC : ∀ c, (g.comp TA.embeddingData.restriction) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) =
      S.formalPointSectionValues (pointOfChart h₁ h₂ g.toRingHom) c := by
    intro c
    rw [AlgHom.comp_apply, TA.embeddingData_map]
    unfold chartPolynomialEval
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂)]
    rfl
  have hN : (g.comp TA.embeddingData.restriction) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)) = S.tValue ξ := by
    rw [AlgHom.comp_apply, TA.embeddingData_map]
    unfold chartPolynomialEval
    rw [MvPolynomial.eval₂Hom_X']
    exact hgT
  have hres : FormalTubes.SameResidues yf (g.comp TA.embeddingData.restriction) ↔
      ((∀ s, residue (S.arcCoordinates ξ s) = residue (S.formalPointCoordinates (pointOfChart h₁ h₂ g.toRingHom) s)) ∧
        ∀ c, residue (S.arcSectionValues ξ c) = residue (S.formalPointSectionValues (pointOfChart h₁ h₂ g.toRingHom) c)) := by
    constructor
    · intro h
      refine ⟨?_, fun c => ?_⟩
      · rintro (l | l)
        · have := h (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))
          rw [hyX, hX] at this
          exact this
        · have := h (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C (S.etaleCoordinates l)))
          rw [hyC, hC] at this
          exact this
      · have := h (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c))
        rw [hyC, hC] at this
        exact this
    · rintro ⟨h1, h2⟩
      have hext : (ChartFittingNorms.residueHom.comp yf.toRingHom : S.TubeRing i j →+* κ) =
          ChartFittingNorms.residueHom.comp (g.comp TA.embeddingData.restriction).toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X (some i) * MvPolynomial.X (some j) : (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank)))
        apply MvPolynomial.ringHom_ext
        · intro c
          show residue (yf (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c))) =
            residue ((g.comp TA.embeddingData.restriction) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))
          rw [hyC, hC]
          exact h2 c
        · rintro (_ | l)
          · show residue (yf (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none))) =
              residue ((g.comp TA.embeddingData.restriction) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)))
            rw [hyN, hN]
          · show residue (yf (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))) =
              residue ((g.comp TA.embeddingData.restriction) (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))))
            rw [hyX, hX]
            exact h1 (Sum.inl l)
      intro a
      exact DFunLike.congr_fun hext a
  unfold FormalTubes.arcDist JetSetup.jetDistance
  by_cases hs : FormalTubes.SameResidues yf (g.comp TA.embeddingData.restriction)
  · rw [if_pos hs, if_pos (hres.1 hs)]
    rw [← ChartFittingNorms.iSup_cast TA.embeddingData_rank
      (fun l => hahnNorm (yf (TA.embeddingData.coord l) - (g.comp TA.embeddingData.restriction) (TA.embeddingData.coord l)))]
    simp only [TA.embeddingData_coordinates]
    refine (finSumFinEquiv.iSup_comp).symm.trans (iSup_congr fun s => ?_)
    rcases s with l | l
    · simp only [finSumFinEquiv_apply_left, Fin.append_left]
      rw [hyX, hX]
      rfl
    · simp only [finSumFinEquiv_apply_right, Fin.append_right]
      rw [hyC, hC]
      rfl
  · rw [if_neg hs, if_neg (fun h => hs (hres.2 h))]

def chartPointOfTube (TA : S.TubeChart i j h₁ h₂) (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) {t : HahnRing κ}
    (hT : P.HasParameter t) (ht0 : t ≠ 0) (ht1 : hahnNorm t < 1) : HahnArc k κ (Q.Chart h₁ h₂) TA.fiberData.parameter :=
  ⟨{ toRingHom := P.toChart h₁ h₂ hu
     commutes' := fun c => by
       show P.toChart h₁ h₂ hu (algebraMap A (Q.Chart h₁ h₂) (algebraMap k A c)) = _
       rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂), S.toChart_algebraMap h₁ h₂ P hu]
       exact hPk c },
   by
     show P.toChart h₁ h₂ hu TA.fiberData.parameter ≠ 0
     rw [TA.fiberData_parameter]
     exact (S.chartLift_parameter P t h₁ h₂ hu (hT 0 b' _ h₂)).symm ▸ ht0,
   by
     show hahnNorm (P.toChart h₁ h₂ hu TA.fiberData.parameter) < 1
     rw [TA.fiberData_parameter]
     exact (S.chartLift_parameter P t h₁ h₂ hu (hT 0 b' _ h₂)).symm ▸ ht1⟩

lemma chartPointOfTube_parameter (TA : S.TubeChart i j h₁ h₂) (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) {t : HahnRing κ}
    (hT : P.HasParameter t) (ht0 : t ≠ 0) (ht1 : hahnNorm t < 1) :
    (S.chartPointOfTube TA P hu hPk hT ht0 ht1).toAlgHom TA.fiberData.parameter = t := by
  show P.toChart h₁ h₂ hu TA.fiberData.parameter = t
  rw [TA.fiberData_parameter]
  exact S.chartLift_parameter P t h₁ h₂ hu (hT 0 b' _ h₂)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
