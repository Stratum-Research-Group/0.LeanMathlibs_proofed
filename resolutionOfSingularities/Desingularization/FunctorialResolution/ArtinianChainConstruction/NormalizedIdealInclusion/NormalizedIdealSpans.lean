import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.ChartMembership
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImages
import Desingularization.FunctorialResolution.ChainConstruction.ChartSetInSpan
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.NormalizedChartGluing.DenominatorAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealInclusion.NormalizedIdealSpans
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma mul_ofIdeal_le (𝔈 : Submodule A K) (IS : Ideal A) : 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ≤ 𝔈 := by
  have h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ≤ (1 : Submodule A K) := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := Submodule.mem_map.1 hx
    rw [Submodule.one_eq_range]
    exact ⟨b, rfl⟩
  calc 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ≤ 𝔈 * 1 := Submodule.mul_le.2 (fun m hm n hn => Submodule.mul_mem_mul hm (h1 hn))
    _ = 𝔈 := mul_one 𝔈

private lemma reesElement_mem_map {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {x : K}
    (hx : x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (h : x ∈ Q.piece (0 + 1, 0)) : Q.generator h ∈ IS.map (algebraMap A Q.bigradedAlgebra) := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    obtain ⟨b₀, hb₀, rfl⟩ := Submodule.mem_map.1 hb
    have ha' := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.mem_reesDegree_one_zero hR ha
    have e : Q.generator h = algebraMap A Q.bigradedAlgebra b₀ * Q.generator ha' := by
      apply Subtype.ext
      show AddMonoidAlgebra.single (0 + 1, 0) (a * algebraMap A K b₀) =
        AddMonoidAlgebra.single 0 (algebraMap A K b₀) * AddMonoidAlgebra.single (0 + 1, 0) a
      rw [AddMonoidAlgebra.single_mul_single, mul_comm]
      simp only [zero_add]
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb₀)
  | add x hx y hy ihx ihy =>
    have hx' := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.mem_reesDegree_one_zero hR (mul_ofIdeal_le 𝔈 IS hx)
    have hy' := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.mem_reesDegree_one_zero hR (mul_ofIdeal_le 𝔈 IS hy)
    have e : Q.generator h = Q.generator hx' + Q.generator hy' := by
      apply Subtype.ext
      show AddMonoidAlgebra.single (0 + 1, 0) (x + y) =
        AddMonoidAlgebra.single (0 + 1, 0) x + AddMonoidAlgebra.single (0 + 1, 0) y
      rw [AddMonoidAlgebra.single_add]
    rw [e]
    exact add_mem (ihx hx') (ihy hy')

private lemma chartT_mem_map {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {c c' : K}
    (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hc'm : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) :
    Q.chartParameter hc hc' ∈ IS.map (algebraMap A (Q.Chart hc hc')) := by
  have h1 := reesElement_mem_map hR hc'm (Q.piece_step 0 0 hc')
  have h2 : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (Q.piece_step 0 0 hc')) ∈ IS.map (algebraMap A (Q.Chart hc hc')) := by
    have := Ideal.mem_map_of_mem (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) h1
    rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.chartParameter, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h2)

private lemma weightedFittingIdeal_le_span_chartT (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {c c' : K}
    (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (s : Finset ℕ) (e : ℕ → K) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e ≤ Ideal.span {Q.chartParameter hc hc'} := by
  unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal
  refine Finset.sum_induction _ (fun I => I ≤ Ideal.span {Q.chartParameter hc hc'}) (fun a b ha hb => ?_) bot_le
    (fun D _ => Ideal.mul_le_right.trans Ideal.mul_le_left)
  rw [Submodule.add_eq_sup]; exact sup_le ha hb

private lemma chartMap_algebraMap {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} {c c' : K}
    {hc : c ∈ Q.piece (0 + 1, 0)} {hc' : c' ∈ Q.piece (0, 0 + 1)}
    {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'} (hX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ) (a : A) :
    ρ (algebraMap A _ a) = algebraMap A (Q.Chart hc hc') a := by
  have hx : algebraMap A K a ∈ Q.piece (0, 0) := by
    have h := (Q.piece 0).smul_mem a Q.one_mem_piece
    rw [Algebra.smul_def, mul_one] at h
    exact h
  have h := hX.2.1 0 (algebraMap A K a) hx (algebraMap A _ a) (by
    rw [pow_zero, mul_one, Subalgebra.coe_algebraMap]; exact IsScalarTower.algebraMap_apply A K _ a)
  rw [h, pow_zero, mul_one, IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart hc hc')]
  congr 1

private lemma mem_map_of_chartMap {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} {c c' : K}
    {hc : c ∈ Q.piece (0 + 1, 0)} {hc' : c' ∈ Q.piece (0, 0 + 1)}
    {ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'} (hX : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ)
    (y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) (hy : ρ y ∈ IS.map (algebraMap A (Q.Chart hc hc'))) :
    y ∈ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))) := by
  classical
  have hdeg : ∀ z, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' z = AddMonoidAlgebra.single 0 z → z ∈ Set.range ρ := fun z hz =>
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_eq_single_zero_iff Q hc hc' ρ hX.2.2 z).1 hz
  rw [Ideal.map, Submodule.mem_span_set'] at hy
  obtain ⟨n, f, g, hfg⟩ := hy
  choose a ha hag using fun i => (g i).2
  have hz : ∀ i, ∃ w : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'), ρ w = (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' (f i)).coeff (0 : ℤ × ℤ) :=
    fun i => hdeg _ ((_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_isTorusCoaction Q hc hc').apply_coeff (f i) 0)
  choose w hw using hz
  have hy0 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' (ρ y) = AddMonoidAlgebra.single 0 (ρ y) :=
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_eq_single_zero_iff Q hc hc' ρ hX.2.2 (ρ y)).2 ⟨y, rfl⟩
  have key : ρ y = ρ (∑ i, w i * algebraMap A _ (a i)) := by
    have e1 : ρ y = (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction Q hc hc' (ρ y)).coeff 0 := by rw [hy0]; simp
    rw [e1, ← hfg, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_eq_mul, map_mul, map_mul, ← hag i, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.chartCoaction_algebraMap_base, AddMonoidAlgebra.coeff_mul_single_zero, ← hw i,
      chartMap_algebraMap hX]
  rw [hX.1 key]
  exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (ha i)))

private lemma awayLift_algebraMap_base (x : K) (hx : IsUnit x) (a : A) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (algebraMap A (Localization.Away x) a) = algebraMap A K a := by
  rw [IsScalarTower.algebraMap_apply A K (Localization.Away x), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_algebraMap]

private lemma awayLift_mem_span_of_mem_map {mc : ℕ} (cc : Fin mc → K) {𝔟 : Submodule A K} (hspan : Submodule.span A (Set.range cc) = 𝔟)
    (x : K) (hx : IsUnit x) (IS : Ideal A) (y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 x) (hy : y ∈ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 x))) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (y : Localization.Away x) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc x) (algebraMap A K '' (IS : Set A)) := by
  rw [Ideal.map] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    rw [Subalgebra.coe_algebraMap, awayLift_algebraMap_base]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => simp
  | add z w _ _ hz hw => simpa using add_mem hz hw
  | smul r z _ hz =>
    rw [smul_eq_mul, Subalgebra.coe_mul, map_mul]
    exact _root_.Desingularization.FunctorialResolution.NormalizedChartGluing.mul_mem_span_of_mem (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_mem_chart cc hspan x hx r) hz

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.normalizedIdealSet_subset_span : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImageSubsetCenterSpan.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ _ 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR _ _ _ mc cc
    hspan _ c c' hc hc' _ hc'm hu ρ hX
  rintro _ ⟨y, hy, rfl⟩
  have h0 : ρ y ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e := Ideal.mem_comap.1 hy
  have h1 : ρ y ∈ IS.map (algebraMap A (Q.Chart hc hc')) :=
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (chartT_mem_map hR.2.2.1 hc hc' hc'm))) (weightedFittingIdeal_le_span_chartT k Q hc hc' s e h0)
  exact awayLift_mem_span_of_mem_map cc hspan (c * c') hu IS y (mem_map_of_chartMap hX y h1)

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.NormalizedIdealInclusion.NormalizedIdealSpans
