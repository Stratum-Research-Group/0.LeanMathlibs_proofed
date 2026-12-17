import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.ExpansionCoefficients
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem degree_equivMapDomain {σ τ : Type*} (e : σ ≃ τ) (d : σ →₀ ℕ) :
    Finsupp.degree (Finsupp.equivMapDomain e d) = Finsupp.degree d := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

theorem hasCenter_of_dominates {u : SeminormPoint k K} {z R : Subalgebra k K} (hu : u.HasCenterOn z) (hd : Dominates z R) : u.HasCenterOn R := by
  refine ⟨hd.1.trans hu.1, fun f hf => ⟨(hu.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hu.2 f (hd.1 hf)).2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h hU
    exact (hd.2 ⟨hf, h⟩).2 hU

theorem hasCenter_of_isRestriction {i : K →ₐ[k] K'} {u : SeminormPoint k K'} {w : SeminormPoint k K} (hr : IsRestriction i u w) {z : Subalgebra k K'}
    {y : Subalgebra k K} (hu : u.HasCenterOn z) (hyz : Dominates z (y.map i)) : w.HasCenterOn y := by
  refine ⟨?_, fun f hf => ?_⟩
  · intro x hx
    rw [hr.1, Subalgebra.mem_comap]
    exact hu.1 (hyz.1 ((map_mem_map_iff (i := i)).2 hx))
  · have hfz : i f ∈ z := hyz.1 ((map_mem_map_iff (i := i)).2 hf)
    rw [hr.2]
    refine ⟨(hu.2 _ hfz).1, ?_⟩
    rw [(hu.2 _ hfz).2]
    constructor
    · intro h hU
      apply h
      have := (isUnitIn_map_iff (i := i) (R := y)).2 hU
      exact ⟨hyz.1 this.1, this.2.1, hyz.1 this.2.2⟩
    · intro h hU
      have : i f ∈ nonUnitsIn (y.map i) := ⟨(map_mem_map_iff (i := i)).2 hf, by rw [isUnitIn_map_iff]; exact h⟩
      exact (hyz.2 this).2 hU

theorem toFun_pow (u : SeminormPoint k K) {x : K} (hx : x ∈ u.R) (n : ℕ) : u.v (x ^ n) = u.v x ^ n := by
  induction n with
  | zero => simp [u.one]
  | succ n ih => rw [pow_succ, u.mul _ (u.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem idealNorm_eq_toFun_of_pullback_eq_spanIn (L : CommutativeAlgebraHypotheses k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J X : IdealSheaf k K} (hJ : IsCoherentIdeal W J) (hX : IsCoherentIdeal W X)
    {z : Subalgebra k K} (hz : z ∈ normalizedBlowup W J) {u : SeminormPoint k K} (hu : u.HasCenterOn z) {g : K}
    (hpull : pullback W X z = spanIn z {g}) (hg : g ∈ z) : idealNorm W X u = u.v g := by
  have hvar := (L.normalizedBlowup.var hW hJ).1
  have hover : BirationalSubalgebras.LiesOver (normalizedBlowup W J) W := by
    intro R' hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'
    exact ⟨R, hR, hd⟩
  rw [← L.valuation_point.norm_pull hW hvar hover hX ⟨z, hz, hu⟩]
  obtain ⟨⟨g', hg', h⟩, -⟩ := L.valuation_point.norm hvar hz hu (Set.finite_singleton g) (Set.singleton_nonempty g)
    (Set.singleton_subset_iff.2 hg) hpull
  rw [h, Set.mem_singleton_iff.1 hg']

theorem spanIn_subset_self_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [smul_eq_coe_mul]; exact R.mul_mem r.2 hx

theorem toFun_eq_one_of_isUnitIn {u : SeminormPoint k K} {z : Subalgebra k K} (hu : u.HasCenterOn z) {x : K} (hx : IsUnitIn z x) : u.v x = 1 := by
  have h := hu.2 x hx.1
  exact le_antisymm h.1 (not_lt.1 (fun hl => h.2.1 hl hx))
end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem pullbackIdeal_subset_of_dominates (L : CommutativeAlgebraHypotheses k) (hcube : IsCubeOneVariable A B i T N) {g : IdealSheaf k A.K} (hg : IsCoherentIdeal A.space g)
    {z : Subalgebra k B.K} (hzl : BirationalSubalgebras.IsLocalSubalgebra z) {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hd : Dominates z R') :
    pullbackIdeal i A.space g z ⊆ z := by
  obtain ⟨R₀, hR₀, h₀⟩ := exists_dominates_map_of_isCubeOneVariable hcube R' hR'
  rw [pullbackIdeal_apply_eq_spanIn_image L.var A.F.var hR₀ hzl (dominates_trans hd h₀)]
  apply spanIn_subset_self_of_subset
  rintro _ ⟨x, hx, rfl⟩
  exact (dominates_trans hd h₀).1 ((map_mem_map_iff (i := i)).2 (apply_subset_of_isCoherentIdeal L A.F.var hg hR₀ hx))

theorem exists_isRestriction_of_mem_tube_roundSpace (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hcube : IsCubeOneVariable A B i T N) {s H a b c : IdealSheaf k A.K}
    {V : BirationalSpace k A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) {z : Subalgebra k B.K}
    (hz : z ∈ roundSpace A B i T s V a b c M) {u : SeminormPoint k B.K} (hu : u ∈ B.F.tube {z}) :
    ∃ R' ∈ B.space, Dominates z R' ∧ u ∈ B.F.tube B.space ∧ u.HasCenterOn z ∧ T ∈ z ∧ ∃ w ∈ A.F.tube A.space, IsRestriction i u w ∧
      (∀ J, IsCoherentIdeal A.space J → B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J w) ∧ u.v T ^ M * A.idealNorm b w = A.idealNorm a w ∧
      B.idealNorm (principalIdeal (T ^ M)) u = u.v T ^ M := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  have hz1 := hz.1
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz1
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
  obtain ⟨huX, hπ, _, hzz, huz⟩ := hu
  rw [Set.mem_singleton_iff] at hzz
  subst hzz
  have huB : u ∈ B.F.tube B.space := ⟨huX, hπ, R', hR', hasCenter_of_dominates huz hd⟩
  have hTz : T ∈ _ := hd.1 (mem_monomials_boundaryIdeal_of_isCubeOneVariable Fm hcube R' hR').1
  obtain ⟨w, hw, hr, -, hnm, -⟩ := (Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.2.1 u huB
  refine ⟨R', hR', hd, huB, huz, hTz, w, hw, hr, hnm, ?_, ?_⟩
  · obtain ⟨f, g, hf, hg, hU⟩ := hz.2.2
    have hJ := isStable_roundIdeal Fm C hcube hs ha hb hc M
    have hE := isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hzl
    have hfz : f ∈ _ := pullbackIdeal_subset_of_dominates L hcube ha.1.1 hzl hR' hd (by rw [hf]; exact mem_spanIn_of_mem rfl)
    have hgz : g ∈ _ := pullbackIdeal_subset_of_dominates L hcube hb.1.1 hzl hR' hd (by rw [hg]; exact mem_spanIn_of_mem rfl)
    rw [← hnm a ha.1.1, ← hnm b hb.1.1]
    unfold LocalizedFrame.idealNorm
    rw [idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJ.1.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube ha).1.1 hz.1 huz
        (by rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (hE a)]; exact hf) hfz,
      idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJ.1.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hb).1.1 hz.1 huz
        (by rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (hE b)]; exact hg) hgz]
    have h1 := toFun_eq_one_of_isUnitIn huz hU
    have hf0 : f ≠ 0 := by rintro rfl; exact hU.2.1 (by simp)
    have e1 : T ^ M * g = (T ^ M * g / f) * f := by field_simp
    have := u.mul _ (huz.1 hU.1) _ (huz.1 hfz)
    rw [← e1, h1, one_mul, u.mul _ (u.R.pow_mem (huz.1 hTz) M) _ (huz.1 hgz), toFun_pow u (huz.1 hTz)] at this
    exact this
  · have hJ := isStable_principalIdeal_pow Fm C hcube M
    have hJr := isStable_roundIdeal Fm C hcube hs ha hb hc M
    exact (idealNorm_eq_toFun_of_pullback_eq_spanIn L B.F.var hJr.1.1 hJ.1.1 hz.1 huz (by
      rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (isDeterminedNear_principalIdeal _ _ _)]; rfl) (Subalgebra.pow_mem _ hTz M)).trans
      (toFun_pow u (huz.1 hTz) M)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
