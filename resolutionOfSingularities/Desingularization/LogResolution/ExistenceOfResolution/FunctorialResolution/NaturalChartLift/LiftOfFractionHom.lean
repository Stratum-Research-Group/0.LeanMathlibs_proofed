import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.AwayLiftToFraction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.CommonDenominators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalizedIntegersExt
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LiftOfFractionHom
section

universe u

set_option maxHeartbeats 1000000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.natural_lift_of_fraction_hom {p : ℕ} [Fact p.Prime] {n nB l N : ℕ} {S SB : Type u} [CommRing S] [CommRing SB]
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB} {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C} {S₁ : Type u} [CommRing S₁] (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁)
    [IsDomain (S ⧸ Ideal.span {C.equation p})] (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S) (hf : f.FiniteType)
    (g₀ : S₁) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g₀ = 1) [IsDomain (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))]
    (T : S →+* FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)))
    (hFF : T (C.equation p) = 0)
    (hΦ : ∀ sB, T (B.L.Φ sB) = algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
        (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ψ sB))))
    (hreg : ∀ (s : S) (u : Ideal (S ⧸ Ideal.span {C.equation p})) [u.IsPrime],
        ∃ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀),
          y ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) ∧
          _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg x = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg y * Ideal.Quotient.mk _ s ∧
          T s * algebraMap _ _ y = algebraMap _ _ x)
    (hunit : ∀ i ∈ C.xs,
        algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (C.coord i))) ≠ 0 ∧
        ∀ (u : Ideal (S ⧸ Ideal.span {C.equation p})) [u.IsPrime],
          ∃ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀),
            y ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) ∧ x ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) ∧
            _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg x = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg y ∧
            T (C.coord i) * algebraMap _ _ y =
              algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
                (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (C.coord i)))) * algebraMap _ _ x) :
    ∃ (g : S₁) (tS : S →+* Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g))
    (uu : Fin n → Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G g = 1 ∧ tS (C.equation p) = 0 ∧
    (∀ sB, tS (B.L.Φ sB) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ψ sB))) ∧
    (∀ i ∈ C.xs, IsUnit (uu i) ∧
      tS (C.coord i) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (C.coord i))) * uu i) ∧
    (∀ s, ∃ (z : S₁) (m : ℕ), tS s * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) g) ^ m =
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G z = Ideal.Quotient.mk _ s) ∧
    (∀ i ∈ C.xs, ∃ (z : S₁) (m : ℕ), uu i * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) g) ^ m =
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G z = 1) := by
  classical
  have he := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.restrictionAway_surjective G g₀ hg
  haveI hbot : (⊥ : Ideal (S ⧸ Ideal.span {C.equation p})).IsPrime := Ideal.isPrime_bot
  have hinjF := IsFractionRing.injective (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
    (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)))
  let ιF : Fin n → FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)) := fun i =>
    algebraMap _ _ (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
      (Ideal.Quotient.mk (Ideal.span {G.FFn}) (G.ι₁ (C.coord i))))
  have hne : ∀ i ∈ C.xs, ιF i ≠ 0 := fun i hi h =>
    (hunit i hi).1 (hinjF (h.trans (map_zero _).symm))
  let uF : Fin n → FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀)) :=
    fun i => T (C.coord i) / ιF i
  have huF : ∀ i ∈ C.xs, ∀ (u : Ideal (S ⧸ Ideal.span {C.equation p})) [u.IsPrime],
      ∃ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀),
        y ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) ∧ x ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg x = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg y ∧ uF i * algebraMap _ _ y = algebraMap _ _ x := by
    intro i hi u _
    obtain ⟨x, y, hy, hx, hxy, hT⟩ := (hunit i hi).2 u
    refine ⟨x, y, hy, hx, hxy, ?_⟩
    simp only [uF]
    rw [div_mul_eq_mul_div, hT, mul_div_cancel_left₀ _ (hne i hi)]
  have huF0 : ∀ i ∈ C.xs, uF i ≠ 0 := by
    intro i hi h0
    obtain ⟨x, y, -, hx, -, h⟩ := huF i hi ⊥
    rw [h0, zero_mul] at h
    have : x = 0 := hinjF (h.symm.trans (map_zero _).symm)
    exact hx (by rw [this]; exact Ideal.zero_mem _)
  obtain ⟨s0, hs0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_finset_generating_range f hf T
  let W : Finset (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))) :=
    s0.image T ∪ C.xs.image uF ∪ C.xs.image (fun i => (uF i)⁻¹)
  have hWreg : ∀ w ∈ W, ∀ (u : Ideal (S ⧸ Ideal.span {C.equation p})) [u.IsPrime],
      ∃ x y : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀),
        y ∉ u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) ∧ w * algebraMap _ _ y = algebraMap _ _ x := by
    intro w hw u _
    simp only [W, Finset.mem_union, Finset.mem_image] at hw
    rcases hw with (⟨s, -, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · obtain ⟨x, y, hy, -, h⟩ := hreg s u
      exact ⟨x, y, hy, h⟩
    · obtain ⟨x, y, hy, -, -, h⟩ := huF i hi u
      exact ⟨x, y, hy, h⟩
    · obtain ⟨x, y, -, hx, -, h⟩ := huF i hi u
      refine ⟨y, x, hx, ?_⟩
      rw [← h, ← mul_assoc, inv_mul_cancel₀ (huF0 i hi), one_mul]
  obtain ⟨hh, hh1, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_common_denominator (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) he W hWreg
  have hh0 : hh ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1; exact zero_ne_one hh1
  obtain ⟨m, q, hq⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) hh
  obtain ⟨z₀, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hc : Ideal.Quotient.mk (Ideal.span {G.FFn}) (g₀ * z₀) =
      Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀ * Ideal.Quotient.mk (Ideal.span {G.FFn}) z₀ := map_mul _ _ _
  have hg' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G (g₀ * z₀) = 1 := by
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G z₀ = 1 := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk G g₀ hg, ← hq, map_mul, map_pow, hh1, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, hg, one_pow, one_mul]
    rw [map_mul, hg, h1, one_mul]
  refine ⟨g₀ * z₀, ?_⟩
  have hjinj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_injective (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc hh m hq hh0
  have hjκ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_comp_awayLiftOfDvd (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc hh m hq hh0
  have hjalg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction_algebraMap (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc hh m hq hh0
  have hmemW : ∀ w ∈ W, w ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc hh m hq hh0).range := by
    intro w hw
    obtain ⟨y, x, c', hyc, hwy⟩ := hW w hw
    have hhF : algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))) hh ≠ 0 :=
      fun h => hh0 (hinjF (h.trans (map_zero _).symm))
    have : w = algebraMap _ _ x * algebraMap _ _ c' *
        (algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))) hh)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hhF, hyc, map_mul, ← mul_assoc, hwy]
    rw [this]
    exact mul_mem (mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.algebraMap_mem_range_awayLiftToFraction _ _ _ hc hh m hq hh0 x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.algebraMap_mem_range_awayLiftToFraction _ _ _ hc hh m hq hh0 c'))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.inv_mem_range_awayLiftToFraction _ _ _ hc hh m hq hh0)
  have hZ : ∀ c, T (f c) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc hh m hq hh0).range := by
    intro c
    have : T.comp f = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc hh m hq hh0).comp
        ((algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) (g₀ * z₀)))).comp
          ((Ideal.Quotient.mk (Ideal.span {G.FFn})).comp (G.ι₁.comp f))) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ringHom_ext_localizedIntegers _ _
    exact ⟨_, (RingHom.congr_fun this c).symm⟩
  have hall := hs0 _ hZ (fun s hs => hmemW _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem T hs))))
  generalize _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftToFraction (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) (Ideal.Quotient.mk (Ideal.span {G.FFn}) (g₀ * z₀))
    (Ideal.Quotient.mk (Ideal.span {G.FFn}) z₀) hc hh m hq hh0 = j at hjinj hjκ hjalg hmemW hall
  let jr : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) (g₀ * z₀)) ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict ⟨fun x y hxy => hjinj (congrArg Subtype.val hxy), j.rangeRestrict_surjective⟩
  have hpre : ∀ w (hw : w ∈ j.range), j (jr.symm ⟨w, hw⟩) = w := fun w hw =>
    congrArg Subtype.val (jr.apply_symm_apply ⟨w, hw⟩)
  let tS : S →+* Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) (g₀ * z₀)) :=
    jr.symm.toRingHom.comp (T.codRestrict j.range hall)
  have hjt : ∀ s, j (tS s) = T s := fun s => hpre _ _
  let uu : Fin n → Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) (g₀ * z₀)) := fun i =>
    if h : uF i ∈ j.range then jr.symm ⟨uF i, h⟩ else 0
  have huu : ∀ i ∈ C.xs, j (uu i) = uF i := by
    intro i hi
    have hm : uF i ∈ j.range :=
      hmemW _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem uF hi)))
    simp only [uu, dif_pos hm]
    exact hpre _ _
  have heκ : ∀ o, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G (g₀ * z₀) hg' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc o) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg o := by
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G (g₀ * z₀) hg').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀))
      apply Ideal.Quotient.ringHom_ext
      ext z
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk]
    exact RingHom.congr_fun this
  have hegen : ∀ (w : Localization.Away (Ideal.Quotient.mk (Ideal.span {G.FFn}) (g₀ * z₀))) v,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G (g₀ * z₀) hg' w = v → ∃ (z : S₁) (m : ℕ),
        w * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) (g₀ * z₀)) ^ m =
          algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G.FFn}) z) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSection G z = v := by
    intro w v hv
    obtain ⟨m', q', hq'⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (Ideal.span {G.FFn}) (g₀ * z₀)) w
    obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective q'
    refine ⟨z', m', hq', ?_⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk G _ hg', ← hq', map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient_mk, hg', one_pow, mul_one, hv]
  have hy0 : ∀ y, y ∉ (⊥ : Ideal (S ⧸ Ideal.span {C.equation p})).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg y ≠ 0 := fun y hy h => hy (by rw [Ideal.mem_comap, h]; exact Ideal.zero_mem _)
  refine ⟨tS, uu, hg', ?_, ?_, ?_, ?_, ?_⟩
  · apply hjinj
    rw [hjt, hFF, map_zero]
  · intro sB
    apply hjinj
    rw [hjt, hΦ, hjalg]
  · intro i hi
    refine ⟨?_, ?_⟩
    · have hm : (uF i)⁻¹ ∈ j.range :=
        hmemW _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (uF i)⁻¹) hi))
      refine IsUnit.of_mul_eq_one (jr.symm ⟨_, hm⟩) (hjinj ?_)
      rw [map_mul, huu i hi, hpre, mul_inv_cancel₀ (huF0 i hi), map_one]
    · apply hjinj
      rw [hjt, map_mul, huu i hi, hjalg]
      simp only [uF, ιF]
      rw [mul_comm, div_mul_cancel₀ _ (hne i hi)]
  · intro s
    obtain ⟨x, y, hy, hxy, hT⟩ := hreg s ⊥
    have h1 : tS s * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc y =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc x := hjinj (by rw [map_mul, hjt, hjκ, hjκ, hT])
    have h3 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G _ hg') h1
    rw [map_mul, heκ, heκ, hxy, mul_comm (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G g₀ hg y)] at h3
    exact hegen _ _ (mul_right_cancel₀ (hy0 y hy) h3)
  · intro i hi
    obtain ⟨x, y, hy, -, hxy, hT⟩ := huF i hi ⊥
    have h1 : uu i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc y =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.awayLiftOfDvd (Ideal.Quotient.mk (Ideal.span {G.FFn}) g₀) _ _ hc x := hjinj (by rw [map_mul, huu i hi, hjκ, hjκ, hT])
    have h3 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G _ hg') h1
    rw [map_mul, heκ, heκ, hxy] at h3
    exact hegen _ _ (mul_right_cancel₀ (hy0 y hy) (h3.trans (one_mul _).symm))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LiftOfFractionHom
