import Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.ChartTransport
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts

private lemma mem_normalizedBlowupChart_of_mem_ideal {C L : Type u} [CommRing C] [CommRing L] [Algebra C L]
    (J : Ideal C) (f : C) {a : C} (ha : a ∈ J) :
    algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L a) *
      IsLocalization.Away.invSelf (algebraMap C L f) ∈
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f := by
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart.eq_1,
    Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  have hmem : algebraMap L (Localization.Away (algebraMap C L f)) (algebraMap C L a) *
      IsLocalization.Away.invSelf (algebraMap C L f) ∈ Algebra.adjoin C {x | ∃ g ∈ J,
        x = algebraMap C (Localization.Away (algebraMap C L f)) g *
          IsLocalization.Away.invSelf (algebraMap C L f)} :=
    Algebra.subset_adjoin ⟨a, ha, by rw [IsScalarTower.algebraMap_apply C L (Localization.Away (algebraMap C L f))]⟩
  exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin C _))

private lemma exists_ringEquiv_away_mul {C Nf Na : Type u} [CommRing C] [CommRing Nf] [CommRing Na]
    [Algebra C Nf] [Algebra C Na] (x : Nf) (w : Na) (g b : C)
    (e₀ : Localization.Away x ≃+* Localization.Away w)
    (he₀ : ∀ c : C, e₀ (algebraMap Nf (Localization.Away x) (algebraMap C Nf c)) =
      algebraMap Na (Localization.Away w) (algebraMap C Na c)) :
    ∃ e : Localization.Away (algebraMap Nf (Localization.Away (algebraMap C Nf g)) (x * algebraMap C Nf b)) ≃+*
        Localization.Away (algebraMap Na (Localization.Away (algebraMap C Na b)) (w * algebraMap C Na g)),
      ∀ c : C, e (algebraMap Nf _ (algebraMap C Nf c)) = algebraMap Na _ (algebraMap C Na c) := by
  have hT₁ : IsLocalization.Away (algebraMap C Nf g * (x * algebraMap C Nf b))
      (Localization.Away (algebraMap Nf (Localization.Away (algebraMap C Nf g)) (x * algebraMap C Nf b))) :=
    IsLocalization.Away.mul' (Localization.Away (algebraMap C Nf g)) _ _ _
  have hP₁ : IsLocalization.Away (algebraMap C Nf g * (x * algebraMap C Nf b))
      (Localization.Away (algebraMap Nf (Localization.Away x) (algebraMap C Nf (g * b)))) := by
    have := IsLocalization.Away.mul' (Localization.Away x)
      (Localization.Away (algebraMap Nf (Localization.Away x) (algebraMap C Nf (g * b)))) x
      (algebraMap C Nf (g * b))
    rwa [show x * algebraMap C Nf (g * b) = algebraMap C Nf g * (x * algebraMap C Nf b) by
      rw [map_mul]; ring] at this
  have hT₂ : IsLocalization.Away (w * algebraMap C Na (g * b))
      (Localization.Away (algebraMap Na (Localization.Away (algebraMap C Na b)) (w * algebraMap C Na g))) := by
    have := IsLocalization.Away.mul' (Localization.Away (algebraMap C Na b))
      (Localization.Away (algebraMap Na (Localization.Away (algebraMap C Na b)) (w * algebraMap C Na g)))
      (algebraMap C Na b) (w * algebraMap C Na g)
    rwa [show algebraMap C Na b * (w * algebraMap C Na g) = w * algebraMap C Na (g * b) by
      rw [map_mul]; ring] at this
  have hP₂ : IsLocalization.Away (w * algebraMap C Na (g * b))
      (Localization.Away (algebraMap Na (Localization.Away w) (algebraMap C Na (g * b)))) :=
    IsLocalization.Away.mul' (Localization.Away w) _ _ _
  have hmap : Submonoid.map e₀.toMonoidHom
      (Submonoid.powers (algebraMap Nf (Localization.Away x) (algebraMap C Nf (g * b)))) =
      Submonoid.powers (algebraMap Na (Localization.Away w) (algebraMap C Na (g * b))) := by
    rw [Submonoid.map_powers]
    exact congrArg Submonoid.powers (he₀ (g * b))
  let e₁ := IsLocalization.algEquiv (Submonoid.powers (algebraMap C Nf g * (x * algebraMap C Nf b)))
    (Localization.Away (algebraMap Nf (Localization.Away (algebraMap C Nf g)) (x * algebraMap C Nf b)))
    (Localization.Away (algebraMap Nf (Localization.Away x) (algebraMap C Nf (g * b))))
  let e₂ := IsLocalization.ringEquivOfRingEquiv
    (Localization.Away (algebraMap Nf (Localization.Away x) (algebraMap C Nf (g * b))))
    (Localization.Away (algebraMap Na (Localization.Away w) (algebraMap C Na (g * b)))) e₀ hmap
  let e₃ := IsLocalization.algEquiv (Submonoid.powers (w * algebraMap C Na (g * b)))
    (Localization.Away (algebraMap Na (Localization.Away (algebraMap C Na b)) (w * algebraMap C Na g)))
    (Localization.Away (algebraMap Na (Localization.Away w) (algebraMap C Na (g * b))))
  refine ⟨e₁.toRingEquiv.trans (e₂.trans e₃.symm.toRingEquiv), fun c => ?_⟩
  have h₁ : e₁ (algebraMap Nf _ (algebraMap C Nf c)) =
      algebraMap (Localization.Away x)
        (Localization.Away (algebraMap Nf (Localization.Away x) (algebraMap C Nf (g * b))))
        (algebraMap Nf (Localization.Away x) (algebraMap C Nf c)) := by
    rw [e₁.commutes, IsScalarTower.algebraMap_apply Nf (Localization.Away x)
      (Localization.Away (algebraMap Nf (Localization.Away x) (algebraMap C Nf (g * b))))]
  have h₂ : e₂ (algebraMap (Localization.Away x)
        (Localization.Away (algebraMap Nf (Localization.Away x) (algebraMap C Nf (g * b))))
        (algebraMap Nf (Localization.Away x) (algebraMap C Nf c))) =
      algebraMap (Localization.Away w)
        (Localization.Away (algebraMap Na (Localization.Away w) (algebraMap C Na (g * b))))
        (algebraMap Na (Localization.Away w) (algebraMap C Na c)) := by
    rw [IsLocalization.ringEquivOfRingEquiv_eq, he₀]
  have h₃ : e₃.symm (algebraMap (Localization.Away w)
        (Localization.Away (algebraMap Na (Localization.Away w) (algebraMap C Na (g * b))))
        (algebraMap Na (Localization.Away w) (algebraMap C Na c))) =
      algebraMap Na _ (algebraMap C Na c) := by
    rw [← IsScalarTower.algebraMap_apply Na (Localization.Away w)
      (Localization.Away (algebraMap Na (Localization.Away w) (algebraMap C Na (g * b)))) (algebraMap C Na c)]
    exact e₃.symm.commutes _
  exact (congrArg e₃.symm (congrArg e₂ h₁)).trans ((congrArg e₃.symm h₂).trans h₃)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma smooth_chart_piece {k C L : Type u} [CommRing k] [CommRing C] [CommRing L] [Algebra k C] [Algebra C L]
    (J : Ideal C) {f a b g : C} (hf : f ∈ J) (ha : a ∈ J)
    (hG : RingHom.Smooth ((algebraMap C (Localization.Away (algebraMap C
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J a) b))).comp (algebraMap k C)))
    (x : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f)
    (hx : (x : Localization.Away (algebraMap C L f)) =
      algebraMap L _ (algebraMap C L a) * IsLocalization.Away.invSelf (algebraMap C L f)) :
    RingHom.Smooth ((algebraMap (Localization.Away (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) g))
      (Localization.Away (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f)
        (Localization.Away (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) g)) (x * algebraMap C _ b)))).comp
      ((algebraMap C (Localization.Away (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) g))).comp (algebraMap k C))) := by
  let w₂ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J a :=
    ⟨_, mem_normalizedBlowupChart_of_mem_ideal J a (a := f * 1) (by rw [mul_one]; exact hf)⟩
  obtain ⟨e₀, he₀⟩ := ChartOverlaps.chart_swap J (F := f * a * 1) (h := 1) rfl hf ha x
    (by rw [mul_one]; exact hx) w₂ rfl (Localization.Away x) (Localization.Away w₂)
  obtain ⟨e, he⟩ := exists_ringEquiv_away_mul x w₂ g b e₀ he₀
  exact smooth_transport_of_ringEquiv e he hG
    (algebraMap _ (Localization.Away (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J a) b)) (w₂ * algebraMap C _ g))

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma smooth_of_cover {k C L : Type u} [CommRing k] [CommRing C] [CommRing L] [Algebra k C] [Algebra C L]
    (J : Ideal C) (S₀ T₀ : Set C) (hS₀ : S₀ ⊆ J)
    (h : ∀ a ∈ S₀, ∀ b ∈ T₀, RingHom.Smooth ((algebraMap C (Localization.Away (algebraMap C
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J a) b))).comp (algebraMap k C)))
    {f g : C} (hf : f ∈ J) (hfS : f ∈ Ideal.span S₀) (hgT : g ∈ Ideal.span T₀) :
    RingHom.Smooth ((algebraMap C (Localization.Away (algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f) g))).comp
      (algebraMap k C)) := by
  classical
  set N := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := L) J f
  set R := Localization.Away (algebraMap C N g)
  let X : Set N := {x | ∃ a ∈ S₀, (x : Localization.Away (algebraMap C L f)) =
    algebraMap L _ (algebraMap C L a) * IsLocalization.Away.invSelf (algebraMap C L f)}
  have key : ∀ y ∈ Ideal.span S₀, ∃ z ∈ Ideal.span X, (z : Localization.Away (algebraMap C L f)) =
      algebraMap L _ (algebraMap C L y) * IsLocalization.Away.invSelf (algebraMap C L f) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem a ha =>
      exact ⟨⟨_, mem_normalizedBlowupChart_of_mem_ideal J f (hS₀ ha)⟩,
        Ideal.subset_span ⟨a, ha, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y y' _ _ h h' =>
      obtain ⟨z, hz, e⟩ := h
      obtain ⟨z', hz', e'⟩ := h'
      exact ⟨z + z', add_mem hz hz', by simp only [Subalgebra.coe_add, e, e', map_add, add_mul]⟩
    | smul c y _ h =>
      obtain ⟨z, hz, e⟩ := h
      refine ⟨algebraMap C N c * z, Ideal.mul_mem_left _ _ hz, ?_⟩
      rw [Subalgebra.coe_mul, e, smul_eq_mul, map_mul, map_mul, mul_assoc]
      congr 1
  have h1 : (1 : N) ∈ Ideal.span X := by
    obtain ⟨z, hz, e⟩ := key f hfS
    have hz1 : z = 1 := Subtype.ext (by rw [e, Subalgebra.coe_one]; exact IsLocalization.Away.mul_invSelf _)
    rwa [hz1] at hz
  open scoped Pointwise in
  apply RingHom.Smooth.ofLocalizationSpanTarget _ ((algebraMap N R '' X) * (algebraMap C R '' T₀))
  · rw [← Ideal.span_mul_span', ← Ideal.map_span, ← Ideal.map_span]
    have hX : Ideal.map (algebraMap N R) (Ideal.span X) = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← map_one (algebraMap N R)]
      exact Ideal.mem_map_of_mem _ h1
    have hT : Ideal.map (algebraMap C R) (Ideal.span T₀) = ⊤ := by
      refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hgT) ?_
      rw [IsScalarTower.algebraMap_apply C N R]
      exact IsLocalization.Away.algebraMap_isUnit _
    rw [hX, hT, Ideal.top_mul]
  · rintro ⟨r, hr⟩
    obtain ⟨_, ⟨x, ⟨a, haS, hxa⟩, rfl⟩, _, ⟨b, hb, rfl⟩, hrr⟩ := hr
    have hr' : algebraMap N R x * algebraMap C R b = algebraMap N R (x * algebraMap C N b) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
    have hrr' : algebraMap N R (x * algebraMap C N b) = r := by rw [← hr']; exact hrr
    subst hrr'
    exact smooth_chart_piece J hf (hS₀ haS) (h a haS b hb) x hxa

end Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange

namespace Desingularization.FunctorialResolution.SetupOverBase

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem normalizedBlowupSmoothOffBaseChange : Desingularization.FunctorialResolution.SetupOverBase.NormalizedBlowupSmoothOffBaseChange.{u} := by
  unfold Desingularization.FunctorialResolution.SetupOverBase.NormalizedBlowupSmoothOffBaseChange
  intro k _ _ A C _ _ _ _ _ _ _ _ _ _ hAC 𝔞 IS h
  unfold NormalizedBlowupSmoothAway at h ⊢
  intro f hf g hg
  haveI : Algebra.Smooth A C := RingHom.smooth_algebraMap.mp hAC
  refine FlatBaseChange.smooth_of_cover (Ideal.map (algebraMap A C) 𝔞) (algebraMap A C '' 𝔞)
    (algebraMap A C '' IS) (fun _ ⟨a, ha, e⟩ => e ▸ Ideal.mem_map_of_mem _ ha) ?_ hf hf hg
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact FlatBaseChange.smooth_chart_baseChange k A C 𝔞 a b (h a ha b hb)

end Desingularization.FunctorialResolution.SetupOverBase
