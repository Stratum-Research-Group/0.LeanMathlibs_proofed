import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.BaseMaps
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.LevelIdeals
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.TailGeneration
universe u

section

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.algebraLocalizationAway {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {σ : Type} (x : MvPolynomial σ B) :
    Algebra k (Localization.Away x) :=
  ((algebraMap (MvPolynomial σ B) (Localization.Away x)).comp (MvPolynomial.C.comp (algebraMap k B))).toAlgebra

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.completionChart_tail_generation {k : Type u} [Field k] {B₁ A₁ E₀ : Type u} [CommRing B₁] [CommRing A₁] [CommRing E₀] [Algebra k B₁]
    [Algebra k A₁] (φ₀ : E₀ →+* B₁) (TA T' : A₁) (eT : TA = T') (c : ℕ)
    (θ : B₁ →ₐ[k] AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))
    {σZ : Type} (s : MvPolynomial σZ k) (x : MvPolynomial σZ B₁) (hx : MvPolynomial.map (algebraMap k B₁) s = x)
    (JB : Ideal (Localization.Away x)) (JFF : Ideal A₁)
    (hc : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →+*
          _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (η₁ : A₁ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
        (ξ : @AlgHom k (Localization.Away x) (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) _ _ _ (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.algebraLocalizationAway x) _),
        (∀ a, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ (MvPolynomial.C a)) = η₁ a) →
        (∀ y : E₀, @AlgHom.toRingHom k _ _ _ _ _ (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.algebraLocalizationAway x) _ ξ (algebraMap (MvPolynomial σZ B₁) (Localization.Away x) (MvPolynomial.C (φ₀ y))) =
          ηC (θ (φ₀ y))) →
        0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η₁ T') → _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η₁ T') < 1 →
        @_root_.Desingularization.FunctorialResolution.setNorm k (Localization.Away x) _ _ (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.algebraLocalizationAway x) κ _ _ ξ (JB : Set (Localization.Away x)) = _root_.Desingularization.FunctorialResolution.setNorm η₁ (JFF : Set A₁)) :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
        (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
        (ξ : Localization.Away x →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ),
        (∀ x : MvPolynomial (Fin c) A₁, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ x) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x))) →
        (∀ b : B₁, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b)) = ηC (θ b)) →
        (∀ z : σZ, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z)) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z))) →
        0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) →
        _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) < 1 →
        _root_.Desingularization.FunctorialResolution.setNorm ξ (JB : Set _) = _root_.Desingularization.FunctorialResolution.setNorm η ((JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
          (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
          (MvPolynomial.C.comp MvPolynomial.C)) : Set _)) := by
  intro κ _ _ hκ η ηC ξ hηC hξθ _ ht0 ht1
  subst hx
  subst eT
  have hC : ∀ a, ηC.toRingHom (algebraMap (MvPolynomial (Fin c) A₁) _ (MvPolynomial.C a)) =
      _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.constantsAlgHom c s η a := fun a =>
    (hηC (MvPolynomial.C a)).trans (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.constantsAlgHom_apply _ _ η a).symm
  have hξ : ∀ y : E₀, _root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.baseAlgHom _ ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C (φ₀ y))) =
      ηC.toRingHom (θ (φ₀ y)) := fun y => (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.baseAlgHom_apply _ ξ _).trans (hξθ _)
  have h := hc κ hκ ηC.toRingHom (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.constantsAlgHom c s η) (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.baseAlgHom _ ξ) hC hξ
    (ht0.trans_eq (congrArg _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.constantsAlgHom_apply _ _ η _).symm))
    ((congrArg _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.constantsAlgHom_apply _ _ η _)).trans_lt ht1)
  exact ((_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.supNorm_baseAlgHom _ ξ _).trans h).trans
    (_root_.Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.homSupNorm_map _ η (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.constantsAlgHom c s η) (_root_.Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.constantsAlgHom_apply _ _ η) JFF).symm

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.TailGeneration
