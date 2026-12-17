import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.ReesGrading
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.ChartRingElements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.LocalizationAtPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.ChartSwitch
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.Existence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocusAffine
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.ReesSwitch
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.exists_chart_of_rees_switch {R A : Type u} [CommRing R] [CommRing A] (J : Ideal R) (a : J)
    (Q : Ideal (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J a))) [Q.IsPrime] [Algebra R A]
    [IsLocalization.AtPrime A (Q.comap (_root_.Desingularization.Blowup.chartRingHom J a))] [IsLocalRing A] (s : Finset A)
    (hs : Ideal.span (s : Set A) = J.map (algebraMap R A)) :
    ∃ k ∈ s, ∃ (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k)) (_ : P.IsPrime),
      Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime P) ∧
        P.comap (algebraMap A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k)) = IsLocalRing.maximalIdeal A :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.exists_chart_of_switch J (a : R) (_root_.Desingularization.Blowup.chartRingHom J a) Q a.2 (_root_.Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J a)
    (fun g hg => ⟨_root_.Desingularization.Blowup.chartFraction J a ⟨g, hg⟩, _root_.Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J a ⟨g, hg⟩⟩)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.exists_pow_mul_eq_chart J a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.exists_pow_mul_eq_zero_of_chart_eq_zero J a) s hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.blowup_local_chart_stalk (V : Scheme.{u}) [IsNoetherian V] (I : V.IdealSheafData) (B : Scheme.{u}) (π : B ⟶ V)
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (b : B) (s : Finset (V.presheaf.stalk (π.base b)))
    (hs : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I (π.base b) = Ideal.span ↑s) :
    ∃ k ∈ s, ∃ (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k)) (_ : P.IsPrime),
      Nonempty (B.presheaf.stalk b ≃+* Localization.AtPrime P) ∧
        P.comap (algebraMap (V.presheaf.stalk (π.base b)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.adjoinFractionsSubalgebra s k)) =
          IsLocalRing.maximalIdeal (V.presheaf.stalk (π.base b)) := by
  obtain ⟨_, ⟨U', hU', rfl⟩, hxU, -⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π.base b)) isOpen_univ
  obtain ⟨U, hxU⟩ : ∃ U : V.affineOpens, π.base b ∈ U.1 := ⟨⟨U', hU'⟩, hxU⟩
  have : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
  have hbU : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (pullback.snd π U.2.fromSpec) (_root_.Desingularization.Blowup.specIdealSheaf (I.ideal U)) := by
    have h1 := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.pullback_snd_of_isOpenImmersion hb U.2.fromSpec
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.comap_fromSpec_eq_specIdealSheaf U] at h1
    exact h1
  obtain ⟨e, he⟩ := _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso hbU (_root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (I.ideal U))
  have hbrange : b ∈ (pullback.fst π U.2.fromSpec).opensRange := by
    rw [Scheme.Hom.opensRange_pullbackFst, U.2.opensRange_fromSpec]
    exact hxU
  obtain ⟨b1, rfl⟩ := hbrange
  obtain ⟨a, q, hq⟩ : ∃ (a : I.ideal U) (q : Spec (CommRingCat.of
      (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading (I.ideal U)) (_root_.Desingularization.Blowup.reesGenerator (I.ideal U) a)))),
      (_root_.Desingularization.Blowup.affineBlowupChart (I.ideal U) a).base q = e.hom.base b1 :=
    ⟨(_root_.Desingularization.Blowup.affineBlowupAffineOpenCover (I.ideal U)).idx _, (_root_.Desingularization.Blowup.affineBlowupAffineOpenCover (I.ideal U)).covers _⟩
  have hqP : q.asIdeal.IsPrime := q.isPrime
  let iso := asIso ((pullback.fst π U.2.fromSpec).stalkMap b1) ≪≫ (asIso (e.hom.stalkMap b1)).symm ≪≫
    (_root_.Desingularization.Blowup.affineBlowup (I.ideal U)).presheaf.stalkCongr (Inseparable.of_eq hq.symm) ≪≫
    asIso ((_root_.Desingularization.Blowup.affineBlowupChart (I.ideal U) a).stalkMap q) ≪≫
    Spec.stalkIso (CommRingCat.of (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading (I.ideal U)) (_root_.Desingularization.Blowup.reesGenerator (I.ideal U) a))) q
  have hpt : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.Blowup.chartRingHom (I.ideal U) a))).base q =
      (pullback.snd π U.2.fromSpec).base b1 := by
    have h1 := congrArg (fun f => f.base q) (_root_.Desingularization.Blowup.affineBlowupChart_comp_toSpec (I.ideal U) a)
    have h2 := congrArg (fun f => f.base b1) he
    have h4 := congrArg (_root_.Desingularization.Blowup.AffineBlowup.toSpec (I.ideal U)).base hq
    exact h1.symm.trans (h4.trans h2)
  have hp : q.asIdeal.comap (_root_.Desingularization.Blowup.chartRingHom (I.ideal U) a) = (U.2.primeIdealOf ⟨_, hxU⟩).asIdeal := by
    have h3 : U.2.fromSpec.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.Blowup.chartRingHom (I.ideal U) a))).base q) =
        U.2.fromSpec.base (U.2.primeIdealOf ⟨_, hxU⟩) := by
      have h5 := congrArg (fun f => f.base b1) (pullback.condition (f := π) (g := U.2.fromSpec))
      exact (congrArg U.2.fromSpec.base hpt).trans (h5.symm.trans
        (IsAffineOpen.fromSpec_primeIdealOf U.2 ⟨_, hxU⟩).symm)
    exact congrArg PrimeSpectrum.asIdeal (U.2.fromSpec.isOpenEmbedding.injective h3)
  letI alg : Algebra Γ(V, U.1) (V.presheaf.stalk (π.base ((pullback.fst π U.2.fromSpec).base b1))) :=
    TopCat.Presheaf.algebra_section_stalk V.presheaf ⟨_, hxU⟩
  have hloc : IsLocalization.AtPrime (V.presheaf.stalk (π.base ((pullback.fst π U.2.fromSpec).base b1)))
      (q.asIdeal.comap (_root_.Desingularization.Blowup.chartRingHom (I.ideal U) a)) := by
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartLocalization.isLocalization_atPrime_congr hp.symm (U.2.isLocalization_stalk ⟨_, hxU⟩)
  have hs' : Ideal.span (s : Set _) = (I.ideal U).map
      (algebraMap Γ(V, U.1) (V.presheaf.stalk (π.base ((pullback.fst π U.2.fromSpec).base b1)))) := by
    rw [← hs, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I _ U hxU]
    rfl
  have hsw := @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.exists_chart_of_rees_switch _ _ _ _ (I.ideal U) a q.asIdeal hqP alg hloc inferInstance s hs'
  obtain ⟨k, hk, hrest⟩ := hsw
  obtain ⟨P, hP, heq, hPm⟩ := hrest
  exact ⟨k, hk, P, hP, heq.map (fun eqv => iso.commRingCatIsoToRingEquiv.trans eqv), hPm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.stalk_ideal_of_stalks (V : Scheme.{u}) (J : ∀ x : V, Ideal (V.presheaf.stalk x)) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsLocallyGenerated V J)
    (x : V) : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J) x = J x := by
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheavesFromStalks.idealSheafOfStalks_exists V J hJ
  apply le_antisymm
  · obtain ⟨_, ⟨U', hU', rfl⟩, hxU, -⟩ :=
      V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    obtain ⟨U, hxU⟩ : ∃ U : V.affineOpens, x ∈ U.1 := ⟨⟨U', hU'⟩, hxU⟩
    rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ _ x U hxU, Ideal.map_le_iff_le_comap]
    intro g hg
    have h := Scheme.IdealSheafData.ideal_ofIdeals_le _ U hg
    rw [Ideal.mem_iInf] at h
    exact h ⟨x, hxU⟩
  · rw [← hI x]
    apply _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_mono
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks, Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U g hg
    rw [Ideal.mem_iInf]
    intro y
    rw [Ideal.mem_comap, ← hI y.1, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I y.1 U y.2]
    exact Ideal.mem_map_of_mem _ hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.blowup_chart_stalks : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.BlowupCharts.{u} := by
  intro V _ J hJ
  obtain ⟨B, π, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J)
  refine ⟨B, π, hb, fun b s hs => ?_⟩
  obtain ⟨k, hk, P, hP, ⟨e⟩, hPm⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.blowup_local_chart_stalk V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V J) B π hb b s (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.stalk_ideal_of_stalks V J hJ]; exact hs)
  exact ⟨k, hk, P, hP, e, hPm⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupChartStalks.ReesSwitch
