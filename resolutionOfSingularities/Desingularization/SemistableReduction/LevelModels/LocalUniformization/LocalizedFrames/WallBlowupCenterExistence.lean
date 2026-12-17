import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.NormalizedBlowupExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem degree_equivMapDomain {σ τ : Type*} (e : σ ≃ τ) (d : σ →₀ ℕ) :
    Finsupp.degree (Finsupp.equivMapDomain e d) = Finsupp.degree d := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

theorem hasCenter_of_dominates {u : SeminormPoint vk K} {z R : Subalgebra vk.integer K} (hu : u.HasCenter z) (hd : Dominates z R) : u.HasCenter R := by
  refine ⟨hd.1.trans hu.1, fun f hf => ⟨(hu.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hu.2 f (hd.1 hf)).2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h hU
    exact (hd.2 ⟨hf, h⟩).2 hU

theorem hasCenter_of_isRestriction {i : K →ₐ[k] K'} {u : SeminormPoint vk K'} {w : SeminormPoint vk K} (hr : IsRestriction i u w) {z : Subalgebra vk.integer K'}
    {y : Subalgebra vk.integer K} (hu : u.HasCenter z) (hyz : Dominates z (y.map (i.restrictScalars vk.integer))) : w.HasCenter y := by
  refine ⟨?_, fun f hf => ?_⟩
  · intro x hx
    rw [hr.1, Subalgebra.mem_comap]
    exact hu.1 (hyz.1 ((mem_map_iff (i := i)).2 hx))
  · have hfz : i f ∈ z := hyz.1 ((mem_map_iff (i := i)).2 hf)
    rw [hr.2]
    refine ⟨(hu.2 _ hfz).1, ?_⟩
    rw [(hu.2 _ hfz).2]
    constructor
    · intro h hU
      apply h
      have := (isUnitIn_map_iff (i := i) (R := y)).2 hU
      exact ⟨hyz.1 this.1, this.2.1, hyz.1 this.2.2⟩
    · intro h hU
      have : i f ∈ nonunitsIn (y.map (i.restrictScalars vk.integer)) :=
        ⟨(mem_map_iff (i := i)).2 hf, by rw [isUnitIn_map_iff]; exact h⟩
      exact (hyz.2 this).2 hU

theorem toFun_pow (u : SeminormPoint vk K) {x : K} (hx : x ∈ u.R) (n : ℕ) : u.v (x ^ n) = u.v x ^ n := by
  induction n with
  | zero => simp [u.one]
  | succ n ih => rw [pow_succ, u.mul _ (u.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem idealNorm_eq_toFun_of_pullback_eq_span (L : AlgebraicLemmas vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {J X : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf W J) (hX : IsCoherentIdealSheaf W X)
    {z : Subalgebra vk.integer K} (hz : z ∈ normalizedBlowup W J) {u : SeminormPoint vk K} (hu : u.HasCenter z) {g : K}
    (hpull : pullback W X z = span z {g}) (hg : g ∈ z) : idealNorm W X u = u.v g := by
  have hvar := (L.normalizedBlowup_properties.var hW hJ).1
  have hover : CommutativeAlgebra.IsOver (normalizedBlowup W J) W := by
    intro R' hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'
    exact ⟨R, hR, hd⟩
  rw [← L.valuation_point.norm_pull hW hvar hover hX ⟨z, hz, hu⟩]
  obtain ⟨⟨g', hg', h⟩, -⟩ := L.valuation_point.norm hvar hz hu (Set.finite_singleton g) (Set.singleton_nonempty g)
    (Set.singleton_subset_iff.2 hg) hpull
  rw [h, Set.mem_singleton_iff.1 hg']

theorem span_subset_subalgebra_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [smul_eq_mul]; exact R.mul_mem r.2 hx

theorem toFun_eq_one_of_isUnitIn {u : SeminormPoint vk K} {z : Subalgebra vk.integer K} (hu : u.HasCenter z) {x : K} (hx : IsUnitIn z x) : u.v x = 1 := by
  have h := hu.2 x hx.1
  exact le_antisymm h.1 (not_lt.1 (fun hl => h.2.1 hl hx))
end

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem pullbackIdeal_subset_of_dominates (L : AlgebraicLemmas vk) (hcube : IsCubeInOneVariable A B i T N) {g : IdealSheaf vk A.K} (hg : IsCoherentIdealSheaf A.variety g)
    {z : Subalgebra vk.integer B.K} (hzl : CommutativeAlgebra.IsLocalSubalgebra z) {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ B.variety) (hd : Dominates z R') :
    pullbackIdeal i A.variety g z ⊆ z := by
  obtain ⟨R₀, hR₀, h₀⟩ := exists_dominates_map_of_isCubeInOneVariable hcube R' hR'
  rw [pullbackIdeal_eq_span_image L.var A.F.var hR₀ hzl (dominates_trans hd h₀)]
  apply span_subset_subalgebra_of_subset
  rintro _ ⟨x, hx, rfl⟩
  exact (dominates_trans hd h₀).1 ((mem_map_iff (i := i)).2 (subset_of_isCoherentIdealSheaf L A.F.var hg hR₀ hx))

theorem exists_of_mem_tube_of_mem_wallBlowup (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hcube : IsCubeInOneVariable A B i T N) {s H a b c : IdealSheaf vk A.K}
    {V : ModelSpace vk A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) {z : Subalgebra vk.integer B.K}
    (hz : z ∈ wallBlowup A B i T s V a b c M) {u : SeminormPoint vk B.K} (hu : u ∈ B.F.tube {z}) :
    ∃ R' ∈ B.variety, Dominates z R' ∧ u ∈ B.F.tube B.variety ∧ u.HasCenter z ∧ T ∈ z ∧ ∃ w ∈ A.F.tube A.variety, IsRestriction i u w ∧
      (∀ J, IsCoherentIdealSheaf A.variety J → B.idealNorm (pullbackIdeal i A.variety J) u = A.idealNorm J w) ∧ u.v T ^ M * A.idealNorm b w = A.idealNorm a w ∧
      B.idealNorm (principalIdeal (T ^ M)) u = u.v T ^ M := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  have hz1 := hz.1
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz1
  have hzl : CommutativeAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz.1
  obtain ⟨huX, hπ, _, hzz, huz⟩ := hu
  rw [Set.mem_singleton_iff] at hzz
  subst hzz
  have huB : u ∈ B.F.tube B.variety := ⟨huX, hπ, R', hR', hasCenter_of_dominates huz hd⟩
  have hTz : T ∈ _ := hd.1 (mem_monomials_of_isCubeInOneVariable Fm hcube R' hR').1
  obtain ⟨w, hw, hr, -, hnm, -⟩ := (Fm.cube_properties _ _ _ _ _ _ hcube).2.2.2.2.2.2.1 u huB
  refine ⟨R', hR', hd, huB, huz, hTz, w, hw, hr, hnm, ?_, ?_⟩
  · obtain ⟨f, g, hf, hg, hU⟩ := hz.2.2
    have hJ := isStableIdeal_wallBlowupIdeal Fm C hcube hs ha hb hc M
    have hE := isDeterminedByDominated_pullbackIdeal_of_cube L hcube hzl
    have hfz : f ∈ _ := pullbackIdeal_subset_of_dominates L hcube ha.1.1 hzl hR' hd (by rw [hf]; exact mem_span_of_mem rfl)
    have hgz : g ∈ _ := pullbackIdeal_subset_of_dominates L hcube hb.1.1 hzl hR' hd (by rw [hg]; exact mem_span_of_mem rfl)
    rw [← hnm a ha.1.1, ← hnm b hb.1.1]
    unfold LocalizedFrame.idealNorm
    rw [idealNorm_eq_toFun_of_pullback_eq_span L B.F.var hJ.1.1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube ha).1.1 hz.1 huz
        (by rw [pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (hE a)]; exact hf) hfz,
      idealNorm_eq_toFun_of_pullback_eq_span L B.F.var hJ.1.1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hb).1.1 hz.1 huz
        (by rw [pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (hE b)]; exact hg) hgz]
    have h1 := toFun_eq_one_of_isUnitIn huz hU
    have hf0 : f ≠ 0 := by rintro rfl; exact hU.2.1 (by simp)
    have e1 : T ^ M * g = (T ^ M * g / f) * f := by field_simp
    have := u.mul _ (huz.1 hU.1) _ (huz.1 hfz)
    rw [← e1, h1, one_mul, u.mul _ (u.R.pow_mem (huz.1 hTz) M) _ (huz.1 hgz), toFun_pow u (huz.1 hTz)] at this
    exact this
  · have hJ := isStableIdeal_principalIdeal_pow Fm C hcube M
    have hJr := isStableIdeal_wallBlowupIdeal Fm C hcube hs ha hb hc M
    exact (idealNorm_eq_toFun_of_pullback_eq_span L B.F.var hJr.1.1 hJ.1.1 hz.1 huz (by
      rw [pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (isDeterminedByDominated_principalIdeal _ _ _)]; rfl) (Subalgebra.pow_mem _ hTz M)).trans
      (toFun_pow u (huz.1 hTz) M)

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
