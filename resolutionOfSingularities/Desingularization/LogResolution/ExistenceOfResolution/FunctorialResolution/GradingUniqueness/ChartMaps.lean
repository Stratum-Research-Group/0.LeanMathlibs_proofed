import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.HomogeneousUnitsAtPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.ChartMaps
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMaps_comp_eq {X X' S : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S)
    (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) (hgS : gS.IsGradedCover) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a) (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a))
    {V' : X'.affineOpens} (hV' : V' ∈ gX'.St) {U : X.affineOpens} (hU : U ∈ gX.St)
    [GradedRing (gX'.wt V')] [GradedRing (gX.wt U)]
    (f : Γ(X', V'.1)) (hf : X'.basicOpen f ≤ e ⁻¹ᵁ U.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromCoaction e V' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')) f ≫ a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromTarget e V' f U hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt U)) ≫ a := by
  classical
  let good : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) := {d | Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) (Localization.Away d))) ≫
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromCoaction e V' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')) f ≫ a =
      Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) (Localization.Away d))) ≫
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromTarget e V' f U hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt U)) ≫ a}
  let s : good → CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) := Subtype.val
  have hs : Ideal.span (Set.range s) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨d, hd, hgood⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.exists_localization_comp_eq gX gX' gS e a hgX hgX' hgS ha hea hV' hU f hf M (h𝔮 := hM.isPrime)
    exact hd (hle (Ideal.subset_span ⟨⟨d, hgood⟩, rfl⟩))
  refine Scheme.Cover.hom_ext (Scheme.affineOpenCoverOfSpanRangeEqTop s hs).openCover _ _ fun i => ?_
  exact i.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.map_point_mem_chart {n : ℕ} {X X' S : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S)
    (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) (hgS : gS.IsGradedCover) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a) (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a))
    [IsReduced X'] (hn : ∀ x : X', ((n : ℕ) : X'.presheaf.stalk x) ≠ 0)
    (hmono : ∀ (Z : Scheme.{u}) (b1 b2 : Z ⟶ X), IsReduced Z → (∀ z : Z, ((n : ℕ) : Z.presheaf.stalk z) ≠ 0) →
      b1 ≫ a = b2 ≫ a → b1 = b2)
    {V' : X'.affineOpens} (hV' : V' ∈ gX'.St) {U : X.affineOpens} (hU : U ∈ gX.St) [GradedRing (gX'.wt V')]
    (f : Γ(X', V'.1)) (hf : X'.basicOpen f ≤ e ⁻¹ᵁ U.1) (Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V')) [hQ : Q.IsPrime]
    (hfQ : AddMonoidAlgebra.single 0 f ∉ Q) :
    e (V'.2.fromSpec (⟨Q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')), Ideal.comap_isPrime _ _⟩ : PrimeSpectrum Γ(X', V'.1))) ∈ U.1 := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX.wt U) (hgX.2.2.1 U hU).1 (hgX.2.2.1 U hU).2
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMaps_comp_eq gX gX' gS e a hgX hgX' hgS ha hea hV' hU f hf
  obtain ⟨hred, hnz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.spec_localization_reduced_and_char_ne_zero hn V'.2 (AddMonoidAlgebra.single 0 f)
  have h12 := hmono _ _ _ hred hnz hb
  have hd : Disjoint (Submonoid.powers (AddMonoidAlgebra.single 0 f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V')) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hfQ (hQ.mem_of_pow_mem k hk)
  have hPL : (Q.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) Q hQ hd
  have hc : (Q.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f))).comap (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) hQ hd
  let 𝔮 : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)) := (⟨Q.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)), hPL⟩ : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f))
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromCoaction e V' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')) f 𝔮 =
      e (V'.2.fromSpec (⟨Q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')), Ideal.comap_isPrime _ _⟩ : PrimeSpectrum Γ(X', V'.1))) := by
    show e (V'.2.fromSpec (Spec.map _ 𝔮)) = _
    congr 2
    apply PrimeSpectrum.ext
    show (Q.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f))).comap ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V'))) = _
    rw [← Ideal.comap_comap, hc]
  rw [← e1, h12]
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromTarget e V' f U hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX.wt U))) 𝔮 ∈ Set.range U.2.fromSpec := ⟨_, rfl⟩
  rwa [U.2.range_fromSpec] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.ChartMaps
