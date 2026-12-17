import Desingularization.FunctorialResolution.FlatRegularParameters.RegularSystems
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.BaseChangeOfCharts
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Desingularization.FunctorialResolution.SmoothFiberRegularity.RadicalPrimeImages
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.Ingredients.RegularFlatPullback
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.LocalizationAway
namespace Desingularization.FunctorialResolution.SncCharts.SmoothBaseChange.SmoothBaseChange
open IsLocalRing TensorProduct

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.SmoothBaseChange.simpleNormalCrossing_atPrime_of_smooth {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime] (hQp : Q.comap (algebraMap R S) = p)
    [IsNoetherianRing (Localization.AtPrime Q)] (t : R)
    (hs : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime p) (Ideal.span {algebraMap R (Localization.AtPrime p) t}) Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q)
      (Ideal.span {algebraMap S (Localization.AtPrime Q) (algebraMap R S t)}) Fin.elim0 := by
  have : Q.LiesOver p := ⟨hQp.symm⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p Q
  have : IsNoetherianRing (Localization.AtPrime p) := hs.1
  have hloc : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) := by
    rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq]; infer_instance
  have hflat : Module.Flat (Localization.AtPrime p) (Localization.AtPrime Q) := inferInstance
  have hφ : (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)).comp
      (algebraMap R (Localization.AtPrime p)) = (algebraMap S (Localization.AtPrime Q)).comp (algebraMap R S) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hF := _root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.isRegularLocalRing_closed_fiber p Q _ hφ _root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber hQp
  obtain ⟨m, z, hz, hdim, -⟩ := hs.2
  obtain ⟨e, w, hw, hdim'⟩ := _root_.Desingularization.FunctorialResolution.FlatRegularParameters.exists_regular_system_of_flat_regular_fiber hF z hz hdim
  have key := _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.isSimpleNormalCrossing_pullback _ _ (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) _
    (RingHom.flat_algebraMap_iff.2 hflat) hloc ⟨e, w, ?_, ?_⟩ hs
  · have ht := RingHom.congr_fun hφ t
    simp only [RingHom.comp_apply] at ht
    rwa [ht] at key
  · rw [← hw, _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.range_fin_append, Ideal.span_union, Ideal.span_union, ← Ideal.map_span, Ideal.span_eq, ← hz,
      Ideal.map_span, ← Set.range_comp]
    rfl
  · rw [hdim', hdim]
    push_cast
    rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.SmoothBaseChange.blowupChart_fg {A : Type u} [CommRing A] (K : Ideal A) (hK : K.FG) (j : A) : (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart K j).FG := by
  classical
  obtain ⟨S, hS⟩ := hK
  refine ⟨S.image fun a => algebraMap A (Localization.Away j) a * IsLocalization.Away.invSelf j, ?_⟩
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨a, hS ▸ Submodule.subset_span ha, rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [← hS] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (by rw [Finset.coe_image]; exact ⟨x, hx, rfl⟩)
    | zero => rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact Subalgebra.add_mem _ hx hy
    | smul b x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b) hx

theorem _root_.Desingularization.FunctorialResolution.SncCharts.SmoothBaseChange.hasNormalCrossingsOnBlowup_map_of_smooth {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [Algebra.Smooth A B] (K : Ideal A) (t : A) (hs : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup K t) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (K.map (algebraMap A B)) (algebraMap A B t) := by
  refine _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.CompletionCharts.hasNormalCrossingsOnBlowup_of_span _ _ (algebraMap A B '' K) rfl ?_
  rintro _ ⟨j, hj, rfl⟩
  set C := _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart K j
  set C' := _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (K.map (algebraMap A B)) (algebraMap A B j)
  intro Q hQ
  let E : C ⊗[A] B ≃ₐ[A] C' :=
    (Algebra.TensorProduct.comm A C B).trans ((_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.blowupChartBaseChangeEquiv (B := B) K j).restrictScalars A)
  let _ : Algebra C C' := (E.toRingHom.comp (algebraMap C (C ⊗[A] B))).toAlgebra
  let E' : C ⊗[A] B ≃ₐ[C] C' := AlgEquiv.ofRingEquiv (f := E.toRingEquiv) (fun _ => rfl)
  have hsm : Algebra.Smooth C C' := Algebra.Smooth.of_equiv E'
  have hψ : ∀ a : A, algebraMap C C' (algebraMap A C a) = algebraMap B C' (algebraMap A B a) := by
    intro a
    apply Subtype.ext
    show ((_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.blowupChartBaseChangeEquiv (B := B) K j) (1 ⊗ₜ algebraMap A C a) : Localization.Away (algebraMap A B j)) = _
    rw [_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.blowupChartBaseChangeEquiv_tmul]
    exact (congrArg (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.awayBaseChange (B := B) j) rfl).trans (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.tensorAwayEquiv_algebraMap j a)
  let P : Ideal C := Q.asIdeal.comap (algebraMap C C')
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hPt : algebraMap A C t ∈ P := by
    show algebraMap C C' (algebraMap A C t) ∈ Q.asIdeal
    rw [hψ]; exact hQ
  have : Algebra.FiniteType A C :=
    (Subalgebra.fg_iff_finiteType C).1 (_root_.Desingularization.FunctorialResolution.SncCharts.SmoothBaseChange.blowupChart_fg K (IsNoetherian.noetherian K) j)
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
  have : Algebra.FinitePresentation C C' := Algebra.Smooth.finitePresentation
  have : IsNoetherianRing C' := Algebra.FiniteType.isNoetherianRing C C'
  have key := _root_.Desingularization.FunctorialResolution.SncCharts.SmoothBaseChange.simpleNormalCrossing_atPrime_of_smooth P Q.asIdeal rfl (algebraMap A C t) (hs j hj ⟨P, inferInstance⟩ hPt)
  rwa [hψ] at key

end

end Desingularization.FunctorialResolution.SncCharts.SmoothBaseChange.SmoothBaseChange
