import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.ChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.EvaluationAtT
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.ReducedSpectra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.GradingHomOfComposition
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.exists_homogeneous_chart_in_preimage {n : ℕ} {X X' S : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S)
    (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) (hgS : gS.IsGradedCover) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a) (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a))
    [IsReduced X'] (hn : ∀ x : X', ((n : ℕ) : X'.presheaf.stalk x) ≠ 0)
    (hmono : ∀ (Z : Scheme.{u}) (b1 b2 : Z ⟶ X), IsReduced Z → (∀ z : Z, ((n : ℕ) : Z.presheaf.stalk z) ≠ 0) →
      b1 ≫ a = b2 ≫ a → b1 = b2)
    {y : X'} {V' : X'.affineOpens} (hV' : V' ∈ gX'.St) (hyV : y ∈ V'.1) {U : X.affineOpens} (hU : U ∈ gX.St)
    (hyU : e y ∈ U.1) : ∃ W' ∈ gX'.St, y ∈ W'.1 ∧ W'.1 ≤ V'.1 ∧ W'.1 ≤ e ⁻¹ᵁ U.1 := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX'.wt V') (hgX'.2.2.1 V' hV').1 (hgX'.2.2.1 V' hV').2
  obtain ⟨f, hfle, hyf⟩ := V'.2.exists_basicOpen_le (V := V'.1 ⊓ e ⁻¹ᵁ U.1) ⟨y, ⟨hyV, hyU⟩⟩ hyV
  have hf : X'.basicOpen f ≤ e ⁻¹ᵁ U.1 := fun z hz => (hfle hz).2
  let P := V'.2.primeIdealOf ⟨y, hyV⟩
  have hPy : V'.2.fromSpec P = y := V'.2.fromSpec_primeIdealOf _
  have hfP : f ∉ P.asIdeal := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 f P).mp (hPy ▸ hyf)
  obtain ⟨j, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_component_not_mem (gX'.wt V') hfP
  let s : Γ(X', V'.1) := (DirectSum.decompose (gX'.wt V') f j : Γ(X', V'.1))
  refine ⟨X'.affineBasicOpen s, hgX'.2.2.2.2 V' hV' j s (SetLike.coe_mem _), ?_, X'.basicOpen_le s, ?_⟩
  · show y ∈ X'.basicOpen s
    rw [← hPy]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 s P).mpr hj
  · intro z hz
    have hzV : z ∈ V'.1 := X'.basicOpen_le s hz
    let Pz := V'.2.primeIdealOf ⟨z, hzV⟩
    have hPz : V'.2.fromSpec Pz = z := V'.2.fromSpec_primeIdealOf _
    have hsz : s ∉ Pz.asIdeal := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff V'.2 s Pz).mp (hPz ▸ hz)
    obtain ⟨Q, hQ, hQc, hQf⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.exists_prime_over_of_coaction (gX'.wt V') Pz.asIdeal
    have hfc : f ∉ (Pz.asIdeal.homogeneousCore (gX'.wt V')).toIdeal :=
      fun h0 => hsz ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.mem_homogeneousPart_iff (gX'.wt V') Pz.asIdeal f).mp h0 j)
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.map_point_mem_chart gX gX' gS e a hgX hgX' hgS ha hea hn hmono hV' hU f hf Q (hQ := hQ) (hQf f hfc)
    have e2 : (⟨Q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction (gX'.wt V')), Ideal.comap_isPrime _ _⟩ : PrimeSpectrum Γ(X', V'.1)) = Pz :=
      PrimeSpectrum.ext hQc
    rw [e2, hPz] at this
    exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.map_mem_weight_space {n : ℕ} {X X' S : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S)
    (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) (hgS : gS.IsGradedCover) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a) (hea : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a))
    [IsReduced X'] (hn : ∀ x : X', ((n : ℕ) : X'.presheaf.stalk x) ≠ 0)
    (hmono : ∀ (Z : Scheme.{u}) (b1 b2 : Z ⟶ X), IsReduced Z → (∀ z : Z, ((n : ℕ) : Z.presheaf.stalk z) ≠ 0) →
      b1 ≫ a = b2 ≫ a → b1 = b2)
    {U : X.affineOpens} (hU : U ∈ gX.St) {U' : X'.affineOpens} (hU' : U' ∈ gX'.St) (h : U'.1 ≤ e ⁻¹ᵁ U.1) (l : ℤ)
    (s : Γ(X, U.1)) (hs : s ∈ gX.wt U l) :
    X'.presheaf.map (homOfLE h).op (e.app U.1 s) ∈ gX'.wt U' l := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.mem_weight_of_locally_mem gX' hgX' U' hU' l
  intro y hy
  obtain ⟨V1, hV1, US1, hUS1, heyV1, hV1a⟩ := ha.1 (e y)
  obtain ⟨W, hW, heyW, hWU, hWV1⟩ := hgX.2.1 U hU V1 hV1 (e y) (h hy) heyV1
  obtain ⟨W1, hW1, hyW1, hW1U', hW1e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.exists_homogeneous_chart_in_preimage gX gX' gS e a hgX hgX' hgS ha hea hn hmono hU' hy hW heyW
  have hFy : (e ≫ a) y ∈ US1.1 := by
    rw [Scheme.Hom.comp_apply]; exact hV1a heyV1
  obtain ⟨W'', hW'', hyW'', hW''W1, hW''F⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_chart_le_preimage gS gX' hgS hgX' (e ≫ a) hea y US1 hUS1 hFy W1 hW1 hyW1
  have hWe : W''.1 ≤ e ⁻¹ᵁ W.1 := hW''W1.trans hW1e
  have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.appLE_mem_weight_space gX gX' gS e a hgX hgX' hgS ha hea hn hmono hW hUS1 (hWV1.trans hV1a) hW'' hWe hW''F l
    (X.presheaf.map (homOfLE hWU).op s) (hgX.2.2.2.1 U hU W hW hWU l s hs)
  have hV : W''.1 ≤ U'.1 := hW''W1.trans hW1U'
  refine ⟨W'', hW'', hyW'', hV, ?_⟩
  have L : X'.presheaf.map (homOfLE hV).op (X'.presheaf.map (homOfLE h).op (e.app U.1 s)) =
      (e.appLE U.1 U'.1 h ≫ X'.presheaf.map (homOfLE hV).op) s := rfl
  have R : e.appLE W.1 W''.1 hWe (X.presheaf.map (homOfLE hWU).op s) =
      (X.presheaf.map (homOfLE hWU).op ≫ e.appLE W.1 W''.1 hWe) s := rfl
  rw [L, Scheme.Hom.appLE_map]
  rw [R, Scheme.Hom.map_appLE] at hg
  exact hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.grading_hom_of_comp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomOfComp.{u} := by
  intro n X X' S gX gX' gS e a hgX hgX' hgS ha hea hred hn hmono
  refine ⟨fun y => ?_, fun U hU U' hU' h l s hs => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.map_mem_weight_space gX gX' gS e a hgX hgX' hgS ha hea hn hmono hU hU' h l s hs⟩
  obtain ⟨V', hV', hyV⟩ := hgX'.1 y
  obtain ⟨U, hU, hyU⟩ := hgX.1 (e y)
  obtain ⟨W', hW', hyW', -, hW'e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.exists_homogeneous_chart_in_preimage gX gX' gS e a hgX hgX' hgS ha hea hn hmono hV' hyV hU hyU
  exact ⟨W', hW', U, hU, hyW', hW'e⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.GradingHomOfComposition
