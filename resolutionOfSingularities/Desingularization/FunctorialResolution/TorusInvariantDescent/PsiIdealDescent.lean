import Desingularization.FunctorialResolution.TorusInvariantDescent.FractionRepresentation
import Desingularization.FunctorialResolution.TorusInvariantDescent.GeneratorChartNoetherian
import Desingularization.FunctorialResolution.TorusInvariantDescent.PsiNormTorusBound
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 16000000

universe u

namespace Desingularization.FunctorialResolution.TorusInvariantDescent

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds Desingularization.FunctorialResolution.ValuativeIdealBounds
  Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts AddMonoidAlgebra

noncomputable section

section

variable {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
  (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)

def boundedValuationSetIdeal (X : Subalgebra A K) : Ideal X where
  carrier := {f | (f : K) ∈ valuationBoundedSet S Ach J d X}
  add_mem' {a b} ha hb := by
    obtain ⟨_, Ha⟩ := ha
    obtain ⟨_, Hb⟩ := hb
    refine ⟨(a + b).2, fun κ _ _ hκ P t P₀ hG hO i₀ y hy => ?_⟩
    show hahnNorm (P₀ (a + b)) ≤ _
    rw [map_add]
    exact (hahnNorm_add_le_max _ _).trans (max_le (Ha κ hκ P t P₀ hG hO i₀ y hy) (Hb κ hκ P t P₀ hG hO i₀ y hy))
  zero_mem' := by
    refine ⟨zero_mem _, fun κ _ _ hκ P t P₀ hG hO i₀ y hy => ?_⟩
    show hahnNorm (P₀ 0) ≤ _
    rw [map_zero, hahnNorm_zero]; exact pow_nonneg (normOnSet_nonneg _ _) _
  smul_mem' r {a} ha := by
    obtain ⟨_, Ha⟩ := ha
    refine ⟨(r • a).2, fun κ _ _ hκ P t P₀ hG hO i₀ y hy => ?_⟩
    show hahnNorm (P₀ (r * a)) ≤ _
    rw [map_mul, hahnNorm_mul]
    calc hahnNorm (P₀ r) * hahnNorm (P₀ a) ≤ 1 * hahnNorm (P₀ a) := mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact Ha κ hκ P t P₀ hG hO i₀ y hy

end

theorem psiIdealDescends_of_lift (hLi : PointLiftsToChart.{u}) : PsiIdealDescends.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d sD eD hR hD hFF hP mc cc
    hspan hnzd c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hXX g hg hgn
  classical
  letI : Algebra k (Q.Chart hc hc') := JetSetup.chartAlgebra hc hc'
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g))).comp (algebraMap k (Q.Chart hc hc'))).toAlgebra
  intro toR Tch
  haveI : Algebra.FiniteType k A := hft
  have hγ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_isTorusCoaction Q hc hc'
  have hρr : ∀ z, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' z = single 0 z ↔ z ∈ Set.range ρ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_eq_single_zero_iff Q hc hc' ρ hXX.2.2
  have hI := tubeFittingIdeal_homogeneous Q hc hc' k S.reesAlgebra_fg sD eD
  have hU₁ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_firstGenerator Q hc hc'
  have hU₂ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.isUnit_secondGenerator Q hc hc'
  have hw₁ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' (hU₁.unit : Q.Chart hc hc') = single (1, 0) (hU₁.unit : Q.Chart hc hc') := by
    rw [IsUnit.unit_spec]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_firstGenerator Q hc hc'
  have hw₂ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' (hU₂.unit : Q.Chart hc hc') = single (0, 1) (hU₂.unit : Q.Chart hc hc') := by
    rw [IsUnit.unit_spec]; exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_secondGenerator Q hc hc'
  have hmap : Ideal.map ρ (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' sD eD)) = weightedFittingIdeal k Q hc hc' sD eD :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.map_comap_eq_of_homogeneous hγ hU₁.unit hU₂.unit hw₁ hw₂ ρ (fun z hz => (hρr z).mp hz) _ hI
  have hN := chartCoaction_isCoaction hρr g (weightedFittingIdeal k Q hc hc' sD eD) hI hγ
  set γN := chartCoaction hρr g (weightedFittingIdeal k Q hc hc' sD eD) hI with hγN
  have hhom : ∀ (z : Q.Chart hc hc') (μ : ℤ × ℤ), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' z = single μ z →
      γN (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) z) =
        single μ (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) z) := by
    intro z μ hz; rw [hγN, chartCoaction_algebraMap, hz, mapRingHom_single]
  have hγk : ∀ r : k, γN (algebraMap k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) r) =
      single 0 (algebraMap k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) r) :=
    fun r => hhom _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_algebraMap_base Q hc hc' (algebraMap k A r))
  have hγA : ∀ x : A, γN (toR (algebraMap A Q.bigradedAlgebra x)) = single 0 (toR (algebraMap A Q.bigradedAlgebra x)) := by
    intro x
    show γN (algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (algebraMap A Q.bigradedAlgebra x))) = single 0
      (algebraMap (Q.Chart hc hc') _ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (algebraMap A Q.bigradedAlgebra x)))
    rw [← IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart hc hc')]
    exact hhom _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_algebraMap_base Q hc hc' x)
  have hγM : ∀ (μ : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece μ),
      γN (toR (Q.generator hx)) = single ((μ.1 : ℤ), (μ.2 : ℤ)) (toR (Q.generator hx)) :=
    fun μ x hx => hhom _ _ (by rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_algebraMap_reesAlgebra, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.reesCoactionToChart_reesMonomial]; rfl)
  have hγT : γN Tch = single (1, -1) Tch := hhom _ _ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_exceptionalGenerator Q hc hc')
  have hUc : IsUnit (toR (Q.generator hc * Q.generator hc')) :=
    (IsLocalization.Away.algebraMap_isUnit (Q.generator hc * Q.generator hc')).map (algebraMap (Q.Chart hc hc') _)
  have hbB : c * c' ∈ 𝔠 * (𝔠 * IS) := Ideal.mul_mem_mul hc𝔠 hc'𝔠
  have hgU : IsUnit (chartInclusion (𝔠 * (𝔠 * IS)) (c * c') hnz g) := _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.isUnit_of_mem_nonZeroDivisors A hgn
  haveI : IsNoetherianRing (normalizedChartSubalgebra k Q 𝔠 IS sD eD cc c c' hc hc' hnz ρ g) :=
    isNoetherianRing_generatorChart (𝔠 * (𝔠 * IS)) (c * c') hnz cc hspan g k hft hred (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' sD eD))
  let e₀ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' sD eD)) g →+* normalizedChartSubalgebra k Q 𝔠 IS sD eD cc c c' hc hc' hnz ρ g :=
    ((_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.fractionMap (𝔠 * (𝔠 * IS)) (c * c') hnz g hgU).comp
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' sD eD)) g).val.toRingHom).codRestrict _
      (fun y => fractionMap_mem (𝔠 * (𝔠 * IS)) (c * c') hnz cc hspan g hgU _ y.1 y.2)
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun y z h => Subtype.val_injective (fractionMap_injective (𝔠 * (𝔠 * IS)) (c * c') hnz g hgU (congrArg Subtype.val h)),
      fun x => ?_⟩
    obtain ⟨y, hy, hyx⟩ := fractionMap_surjective (𝔠 * (𝔠 * IS)) (c * c') hnz cc hspan g hgU _ x.1 x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  let eX := RingEquiv.ofBijective e₀ he₀
  let aw : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' sD eD)) g →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g) :=
    ((Localization.awayMap ρ g).comp (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' sD eD)) g).val.toRingHom).codRestrict _
      (fun y => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.awayMap_mem_normalizedBlowupChartSubalgebra ρ (weightedFittingIdeal k Q hc hc' sD eD) g y.1 y.2)
  let θ : normalizedChartSubalgebra k Q 𝔠 IS sD eD cc c c' hc hc' hnz ρ g →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g) :=
    aw.comp eX.symm.toRingHom
  have hθ : ∀ h : normalizedChartSubalgebra k Q 𝔠 IS sD eD cc c c' hc hc' hnz ρ g, EmbeddingRelation toR (h : K) (θ h) := by
    intro h ν xa xb ha hb hrel
    have hψy : _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.fractionMap (𝔠 * (𝔠 * IS)) (c * c') hnz g hgU ((eX.symm h : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart _ g) : Localization.Away g) = h := by
      have := congrArg Subtype.val (eX.apply_symm_apply h)
      exact this
    apply Subtype.ext
    exact embeddingRelation_fractionMap Q hc hc' hR hbB hnz ρ hXX g hgU ((eX.symm h : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart _ g) : Localization.Away g) ν xa xb ha hb
      (by rw [hψy]; exact hrel)
  obtain ⟨G₀, hG₀⟩ := (IsNoetherian.noetherian (boundedValuationSetIdeal S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS sD eD cc c c' hc hc' hnz ρ g)) :
    (boundedValuationSetIdeal S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS sD eD cc c c' hc hc' hnz ρ g)).FG)
  refine ⟨G₀, fun h hh => ?_, fun φ hφ => ?_⟩
  · have : h ∈ boundedValuationSetIdeal S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS sD eD cc c c' hc hc' hnz ρ g) := hG₀ ▸ Ideal.subset_span hh
    exact this
  set Sp := Ideal.span {r : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g) | ∃ h ∈ G₀, EmbeddingRelation toR (h : K) r}
  have hθSp : ∀ h ∈ boundedValuationSetIdeal S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS sD eD cc c c' hc hc' hnz ρ g), θ h ∈ Sp := by
    intro h hh
    rw [← hG₀] at hh
    have := Ideal.mem_map_of_mem θ hh
    rw [Ideal.map_span] at this
    refine Ideal.span_mono ?_ this
    rintro _ ⟨h', hh', rfl⟩
    exact ⟨h', hh', hθ h'⟩
  have hcomp : ∀ ν, (γN φ).coeff ν ∈ Sp := by
    intro ν
    obtain ⟨cν, hcνdef⟩ : ∃ x, x = (γN φ).coeff ν := ⟨_, rfl⟩
    have hcν : γN cν = single ν cν := by rw [hcνdef]; exact hN.apply_coeff φ ν
    let V : ℤ × ℤ → (Q.Chart hc hc')ˣ := fun μ => hU₁.unit ^ μ.1 * hU₂.unit ^ μ.2
    have hV : ∀ μ, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' (V μ : Q.Chart hc hc') = single μ (V μ : Q.Chart hc hc') :=
      fun μ => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.coaction_units_zpow_homogeneous hU₁.unit hU₂.unit hw₁ hw₂ μ
    let u : ℤ × ℤ → _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g) :=
      fun μ => algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) (V μ : Q.Chart hc hc')
    have hu1 : u (-ν) * u ν = 1 := by
      simp only [u, ← map_mul, ← Units.val_mul, V]
      rw [show hU₁.unit ^ (-ν).1 * hU₂.unit ^ (-ν).2 * (hU₁.unit ^ ν.1 * hU₂.unit ^ ν.2) = 1 by
        rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, Prod.fst_neg, Prod.snd_neg, neg_add_cancel, neg_add_cancel,
          zpow_zero, zpow_zero, one_mul]]
      rw [Units.val_one, map_one]
    obtain ⟨w, hwdef⟩ : ∃ w, w = cν * u (-ν) := ⟨_, rfl⟩
    have hw : γN w = single 0 w := by
      rw [hwdef, map_mul γN, hcν, hhom _ _ (hV (-ν)), single_mul_single, add_neg_cancel]
    have hcw : cν = w * u ν := by rw [hwdef, mul_assoc, hu1, mul_one]
    obtain ⟨y, hy, hyw⟩ := degree_zero_descends hρr g (weightedFittingIdeal k Q hc hc' sD eD) hI hγ hXX.1 hmap w hw
    obtain ⟨h, hhdef⟩ : ∃ h, h = eX ⟨y, hy⟩ := ⟨_, rfl⟩
    have hθh : θ h = w := by
      rw [hhdef]
      apply Subtype.ext
      exact (congrArg (fun z => ((aw z : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g)) : Localization.Away (ρ g)))
        (eX.symm_apply_apply ⟨y, hy⟩)).trans hyw
    have hhI : h ∈ boundedValuationSetIdeal S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS sD eD cc c c' hc hc' hnz ρ g) := by
      refine ⟨h.2, fun κ _ _ hκ P t P₀ hG hO i₀ y₀ hy₀ => ?_⟩
      show hahnNorm (P₀ h) ≤ _
      obtain ⟨η, hη⟩ := hLi k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d sD eD hR hD hFF hP mc cc
        hspan hnzd c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hXX g hg hgn κ hκ P t P₀ hG hO
      have ht : η Tch = t := eval_chartParameter hc hc' P hG.2.1
        ((η.toRingHom).comp (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' sD eD) (ρ g)))) (fun x => hη x)
      have hP₀ : P₀ h = η (θ h) := (eval_of_embeddingRelation toR P P₀ hO η.toRingHom (fun x => hη x) h (θ h) (hθ h)).symm
      have hb := psi_norm_torus_bound S T6 hρ F ι Λ Ach ci cj hh J k₀ d hP hc hc' toR Tch γN hγk hγA hγM hγT hUc φ hφ κ hκ P t hG
        η hη ht i₀ y₀ hy₀ ν
      rw [hP₀, hθh, hwdef, map_mul η, hahnNorm_mul, hcνdef]
      have hu : IsUnit (η (u (-ν))) := ((V (-ν)).isUnit.map (algebraMap (Q.Chart hc hc') _)).map η
      rw [isUnit_iff_hahnNorm_eq_one.1 hu, mul_one]
      exact hb
    rw [← hcνdef, hcw, ← hθh]
    exact Ideal.mul_mem_right _ _ (hθSp h hhI)
  rw [hN.sum_coeff_eq φ, Finsupp.sum]
  exact Sp.sum_mem fun ν _ => hcomp ν

end

end Desingularization.FunctorialResolution.TorusInvariantDescent
