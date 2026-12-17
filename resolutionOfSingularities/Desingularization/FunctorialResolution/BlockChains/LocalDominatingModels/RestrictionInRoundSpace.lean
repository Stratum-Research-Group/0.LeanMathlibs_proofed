import Desingularization.SemistableReduction.LocalDominatingModels.RestrictionInRoundSpace
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.NormalVarietyPoints
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.idealNorm_eq_toFun_of_pullback_eq_spanIn (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J X : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hX : Desingularization.LogRegularModels.IsCoherentIdeal W X)
    {z : Subalgebra k K} (hz : z ∈ Desingularization.LogRegularModels.normalizedBlowup W J) {u : Desingularization.LogRegularModels.SeminormPoint k K} (hu : u.HasCenter z) {g : K}
    (hpull : Desingularization.LogRegularModels.pullback W X z = Desingularization.LogRegularModels.spanIn z {g}) (hg : g ∈ z) : Desingularization.LogRegularModels.idealNorm W X u = u.v g := by
  have hvar := (L.normalizedBlowupChartDescription.var hW hJ).1
  have hover : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup W J) W := by
    intro R' hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'
    exact ⟨R, hR, hd⟩
  rw [← L.valuation_point.norm_pull hW hvar hover hX ⟨z, hz, hu⟩]
  obtain ⟨⟨g', hg', h⟩, -⟩ := L.valuation_point.norm hvar hz hu (Set.finite_singleton g) (Set.singleton_nonempty g)
    (Set.singleton_subset_iff.2 hg) hpull
  rw [h, Set.mem_singleton_iff.1 hg']

end

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.pullAlong_apply_subset (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {g : Desingularization.LogRegularModels.IdealSheaf k A.K} (hg : Desingularization.LogRegularModels.IsCoherentIdeal A.space g)
    {z : Subalgebra k B.K} (hzl : BirationalAlgebra.IsLocalSubalgebra z) {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hd : Desingularization.LogRegularModels.Dominates z R') :
    pullAlong i A.space g z ⊆ z := by
  obtain ⟨R₀, hR₀, h₀⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_dominates_map_of_isOneVariableCube hcube R' hR'
  rw [pullAlong_apply_eq_spanIn_image L.var A.F.var hR₀ hzl (dominates_trans hd h₀)]
  apply spanIn_subset_self
  rintro _ ⟨x, hx, rfl⟩
  exact (dominates_trans hd h₀).1 ((apply_mem_map_iff (i := i)).2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.apply_subset_of_isCoherentIdeal L A.F.var hg hR₀ hx))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_restriction_of_mem_tube_roundSpace (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {s H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {V : Desingularization.LogRegularModels.Model k A.K} {M e : ℕ} (hrad : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s V H a b c M e) {z : Subalgebra k B.K}
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M) {u : Desingularization.LogRegularModels.SeminormPoint k B.K} (hu : u ∈ B.F.tube {z}) :
    ∃ R' ∈ B.space, Desingularization.LogRegularModels.Dominates z R' ∧ u ∈ B.F.tube B.space ∧ u.HasCenter z ∧ T ∈ z ∧ ∃ w ∈ A.F.tube A.space, IsRestriction i u w ∧
      (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → B.idealNorm (pullAlong i A.space J) u = A.idealNorm J w) ∧ u.v T ^ M * A.idealNorm b w = A.idealNorm a w ∧
      B.idealNorm (principalIdeal (T ^ M)) u = u.v T ^ M := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  have hz1 := hz.1
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz1
  have hzl : BirationalAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
  obtain ⟨huX, hπ, _, hzz, huz⟩ := hu
  rw [Set.mem_singleton_iff] at hzz
  subst hzz
  have huB : u ∈ B.F.tube B.space := ⟨huX, hπ, R', hR', hasCenter_of_dominates huz hd⟩
  have hTz : T ∈ _ := hd.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mem_monomials_boundaryIdeal_of_isOneVariableCube Fm hcube R' hR').1
  obtain ⟨w, hw, hr, -, hnm, -⟩ := (Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.2.1 u huB
  refine ⟨R', hR', hd, huB, huz, hTz, w, hw, hr, hnm, ?_, ?_⟩
  · obtain ⟨f, g, hf, hg, hU⟩ := hz.2.2
    have hJ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_roundIdeal Fm C hcube hs ha hb hc M
    have hE := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isDeterminedBelow_pullAlong_of_isOneVariableCube L hcube hzl
    have hfz : f ∈ _ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.pullAlong_apply_subset L hcube ha.1.1 hzl hR' hd (by rw [hf]; exact mem_spanIn_of_mem rfl)
    have hgz : g ∈ _ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.pullAlong_apply_subset L hcube hb.1.1 hzl hR' hd (by rw [hg]; exact mem_spanIn_of_mem rfl)
    rw [← hnm a ha.1.1, ← hnm b hb.1.1]
    unfold _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.idealNorm
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJ.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube ha).1.1 hz.1 huz
        (by rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (hE a)]; exact hf) hfz,
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJ.1.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hb).1.1 hz.1 huz
        (by rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (hE b)]; exact hg) hgz]
    have h1 := toFun_eq_one_of_isUnitIn huz hU
    have hf0 : f ≠ 0 := by rintro rfl; exact hU.2.1 (by simp)
    have e1 : T ^ M * g = (T ^ M * g / f) * f := by field_simp
    have := u.mul _ (huz.1 hU.1) _ (huz.1 hfz)
    rw [← e1, h1, one_mul, u.mul _ (u.R.pow_mem (huz.1 hTz) M) _ (huz.1 hgz), toFun_pow u (huz.1 hTz)] at this
    exact this
  · have hJ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_pow Fm C hcube M
    have hJr := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_roundIdeal Fm C hcube hs ha hb hc M
    exact (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJr.1.1 hJ.1.1 hz.1 huz (by
      rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (isDeterminedBelow_principalIdeal _ _ _)]; rfl) (Subalgebra.pow_mem _ hTz M)).trans
      (toFun_pow u (huz.1 hTz) M)

end
end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
