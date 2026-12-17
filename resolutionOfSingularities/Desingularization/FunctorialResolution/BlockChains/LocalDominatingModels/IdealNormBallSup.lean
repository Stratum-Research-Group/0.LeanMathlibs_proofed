import Desingularization.SemistableReduction.LocalDominatingModels.IdealNormBallSup
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.MonomialGenerators
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_mulIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} {X' : Desingularization.LogRegularModels.Model k K'} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    (hX' : Desingularization.LogRegularModels.IsNormalVariety X') {R : Subalgebra k K} (hR : R ∈ X) {R' : Subalgebra k K'} (hR' : R' ∈ X')
    (hR'd : Desingularization.LogRegularModels.Dominates R' (R.map i)) {S : Subalgebra k K'} (hS : BirationalAlgebra.IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R') (I J : Desingularization.LogRegularModels.IdealSheaf k K) :
    Desingularization.LogRegularModels.pullback X' (pullAlong i X (mulIdeal I J)) S = mulIdeal (Desingularization.LogRegularModels.pullback X' (pullAlong i X I)) (Desingularization.LogRegularModels.pullback X' (pullAlong i X J)) S := by
  have hRS : ∀ r ∈ R, i r ∈ S := fun r hr => (dominates_trans hSR' hR'd).1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_image L i hX hX' hR hR' hR'd hS hSR']
  conv_rhs => unfold mulIdeal
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_image L i hX hX' hR hR' hR'd hS hSR', _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_image L i hX hX' hR hR' hR'd hS hSR']
  unfold mulIdeal
  rw [spanIn_image_spanIn i hRS, spanIn_mul_spanIn]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨i a, ⟨a, ha, rfl⟩, i b, ⟨b, hb, rfl⟩, (map_mul i a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul i a b⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isOpenSubspace_self (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => L.var.pt hX hR⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.subset_of_isCoherentIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) :
    ∀ R ∈ X, J R ⊆ R := fun R hR => (L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isOpenSubspace_self L hX) hJ hR).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_principalIdeal_eq_toFun (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (hc : w.HasCenter R₀) {m : K} (hm : m ∈ R₀) : Desingularization.LogRegularModels.idealNorm X (principalIdeal m) w = w.v m := by
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal m) hX hR₀ hc (Set.finite_singleton m) (Set.singleton_nonempty m)
    (Set.singleton_subset_iff.2 hm) rfl
  rw [Set.mem_singleton_iff] at hg
  rw [e, hg]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.ballSup_eq_idealNorm_of_le_idealNorm (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s J : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ Desingularization.LogRegularModels.idealNorm F.X J w) (hr1 : r ≤ 1) :
    ballSup F s J r w = Desingularization.LogRegularModels.idealNorm F.X J w := by
  obtain ⟨hD0, -, -, hDB, hB1, -, hmax, -⟩ := (C.num K j F s J hs hJ w hw).2 hg
  obtain ⟨hle, n, hn⟩ := hmax r h0 hr1
  apply le_antisymm
  · rw [← hn]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [hD0]
    · calc maxDerivNorm F s J n w * r ^ n ≤ 1 * r ^ 1 := by
            apply mul_le_mul ((hDB n).trans hB1) _ (pow_nonneg h0 n) zero_le_one
            calc r ^ n ≤ r ^ 1 := pow_le_pow_of_le_one h0 hr1 hn0
              _ = r ^ 1 := rfl
        _ ≤ Desingularization.LogRegularModels.idealNorm F.X J w := by simpa using h1
  · have := hle 0
    simpa [hD0] using this

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_le_ballSup (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s J : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) {r : ℝ} (h0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Desingularization.LogRegularModels.idealNorm F.X J w ≤ ballSup F s J r w := by
  obtain ⟨hD0, -, -, -, -, -, hmax, -⟩ := (C.num K j F s J hs hJ w hw).2 hg
  have := (hmax r h0 hr1).1 0
  simpa [hD0] using this
end

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
