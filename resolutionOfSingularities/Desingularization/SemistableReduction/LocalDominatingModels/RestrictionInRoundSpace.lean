import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.NormalVarietyPoints
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem degree_equivMapDomain {σ τ : Type*} (e : σ ≃ τ) (d : σ →₀ ℕ) :
    Finsupp.degree (Finsupp.equivMapDomain e d) = Finsupp.degree d := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

theorem hasCenter_of_dominates {u : Desingularization.LogRegularModels.SeminormPoint k K} {z R : Subalgebra k K} (hu : u.HasCenter z) (hd : Desingularization.LogRegularModels.Dominates z R) : u.HasCenter R := by
  refine ⟨hd.1.trans hu.1, fun f hf => ⟨(hu.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hu.2 f (hd.1 hf)).2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h hU
    exact (hd.2 ⟨hf, h⟩).2 hU

theorem hasCenter_of_isRestriction {i : K →ₐ[k] K'} {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hr : IsRestriction i u w) {z : Subalgebra k K'}
    {y : Subalgebra k K} (hu : u.HasCenter z) (hyz : Desingularization.LogRegularModels.Dominates z (y.map i)) : w.HasCenter y := by
  refine ⟨?_, fun f hf => ?_⟩
  · intro x hx
    rw [hr.1, Subalgebra.mem_comap]
    exact hu.1 (hyz.1 ((apply_mem_map_iff (i := i)).2 hx))
  · have hfz : i f ∈ z := hyz.1 ((apply_mem_map_iff (i := i)).2 hf)
    rw [hr.2]
    refine ⟨(hu.2 _ hfz).1, ?_⟩
    rw [(hu.2 _ hfz).2]
    constructor
    · intro h hU
      apply h
      have := (isUnitIn_map_iff (i := i) (R := y)).2 hU
      exact ⟨hyz.1 this.1, this.2.1, hyz.1 this.2.2⟩
    · intro h hU
      have : i f ∈ Desingularization.LogRegularModels.nonUnits (y.map i) := ⟨(apply_mem_map_iff (i := i)).2 hf, by rw [isUnitIn_map_iff]; exact h⟩
      exact (hyz.2 this).2 hU

theorem toFun_pow (u : Desingularization.LogRegularModels.SeminormPoint k K) {x : K} (hx : x ∈ u.R) (n : ℕ) : u.v (x ^ n) = u.v x ^ n := by
  induction n with
  | zero => simp [u.one]
  | succ n ih => rw [pow_succ, u.mul _ (u.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem idealNorm_eq_toFun_of_pullback_eq_spanIn (L : LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {J X : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hX : Desingularization.LogRegularModels.IsCoherentIdeal W X)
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

theorem spanIn_subset_self {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [smul_eq_coe_mul]; exact R.mul_mem r.2 hx

theorem toFun_eq_one_of_isUnitIn {u : Desingularization.LogRegularModels.SeminormPoint k K} {z : Subalgebra k K} (hu : u.HasCenter z) {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn z x) : u.v x = 1 := by
  have h := hu.2 x hx.1
  exact le_antisymm h.1 (not_lt.1 (fun hl => h.2.1 hl hx))
end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem pullAlong_apply_subset (L : LocalAlgebraInputs k) (hcube : IsOneVariableCube A B i T N) {g : Desingularization.LogRegularModels.IdealSheaf k A.K} (hg : Desingularization.LogRegularModels.IsCoherentIdeal A.space g)
    {z : Subalgebra k B.K} (hzl : BirationalAlgebra.IsLocalSubalgebra z) {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hd : Desingularization.LogRegularModels.Dominates z R') :
    pullAlong i A.space g z ⊆ z := by
  obtain ⟨R₀, hR₀, h₀⟩ := exists_dominates_map_of_isOneVariableCube hcube R' hR'
  rw [pullAlong_apply_eq_spanIn_image L.var A.F.var hR₀ hzl (dominates_trans hd h₀)]
  apply spanIn_subset_self
  rintro _ ⟨x, hx, rfl⟩
  exact (dominates_trans hd h₀).1 ((apply_mem_map_iff (i := i)).2 (apply_subset_of_isCoherentIdeal L A.F.var hg hR₀ hx))

theorem exists_restriction_of_mem_tube_roundSpace (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (hcube : IsOneVariableCube A B i T N) {s H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {V : Desingularization.LogRegularModels.Model k A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) {z : Subalgebra k B.K}
    (hz : z ∈ roundSpace A B i T s V a b c M) {u : Desingularization.LogRegularModels.SeminormPoint k B.K} (hu : u ∈ B.F.tube {z}) :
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
  have hTz : T ∈ _ := hd.1 (mem_monomials_boundaryIdeal_of_isOneVariableCube Fm hcube R' hR').1
  obtain ⟨w, hw, hr, -, hnm, -⟩ := (Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.2.1 u huB
  refine ⟨R', hR', hd, huB, huz, hTz, w, hw, hr, hnm, ?_, ?_⟩
  · obtain ⟨f, g, hf, hg, hU⟩ := hz.2.2
    have hJ := isStable_roundIdeal Fm C hcube hs ha hb hc M
    have hE := isDeterminedBelow_pullAlong_of_isOneVariableCube L hcube hzl
    have hfz : f ∈ _ := pullAlong_apply_subset L hcube ha.1.1 hzl hR' hd (by rw [hf]; exact mem_spanIn_of_mem rfl)
    have hgz : g ∈ _ := pullAlong_apply_subset L hcube hb.1.1 hzl hR' hd (by rw [hg]; exact mem_spanIn_of_mem rfl)
    rw [← hnm a ha.1.1, ← hnm b hb.1.1]
    unfold LocalizedFrame.idealNorm
    rw [idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJ.1.1 (isStable_pullAlong_of_isOneVariableCube Fm hcube ha).1.1 hz.1 huz
        (by rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (hE a)]; exact hf) hfz,
      idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJ.1.1 (isStable_pullAlong_of_isOneVariableCube Fm hcube hb).1.1 hz.1 huz
        (by rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (hE b)]; exact hg) hgz]
    have h1 := toFun_eq_one_of_isUnitIn huz hU
    have hf0 : f ≠ 0 := by rintro rfl; exact hU.2.1 (by simp)
    have e1 : T ^ M * g = (T ^ M * g / f) * f := by field_simp
    have := u.mul _ (huz.1 hU.1) _ (huz.1 hfz)
    rw [← e1, h1, one_mul, u.mul _ (u.R.pow_mem (huz.1 hTz) M) _ (huz.1 hgz), toFun_pow u (huz.1 hTz)] at this
    exact this
  · have hJ := isStable_principalIdeal_pow Fm C hcube M
    have hJr := isStable_roundIdeal Fm C hcube hs ha hb hc M
    exact (idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJr.1.1 hJ.1.1 hz.1 huz (by
      rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (isDeterminedBelow_principalIdeal _ _ _)]; rfl) (Subalgebra.pow_mem _ hTz M)).trans
      (toFun_pow u (huz.1 hTz) M)

end
end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
