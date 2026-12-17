import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.DominatedDetermination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_dominates_map_of_isCubeInOneVariable (hcube : IsCubeInOneVariable A B i T N) : ∀ R' ∈ B.variety, ∃ R₀ ∈ A.variety, Dominates R' (R₀.map (i.restrictScalars vk.integer)) := by
  intro R' hR'
  have h := hcube.X_eq
  change R' ∈ B.F.X at hR'
  rw [h] at hR'
  obtain ⟨R, hR, hd, -⟩ := hR'
  exact ⟨R, hR, hd⟩

theorem isDeterminedByDominated_pullbackIdeal_of_cube (L : AlgebraicLemmas vk) (hcube : IsCubeInOneVariable A B i T N) {z : Subalgebra vk.integer B.K} (hz : CommutativeAlgebra.IsLocalSubalgebra z)
    (g : IdealSheaf vk A.K) : IsDeterminedByDominated B.variety (pullbackIdeal i A.variety g) z :=
  isDeterminedByDominated_pullbackIdeal L.var A.F.var (exists_dominates_map_of_isCubeInOneVariable hcube) (fun _ hR' => isLocalSubalgebra_of_isSeparatedVariety L.base L.var B.F.var hR') hz g

theorem mem_monomials_of_isCubeInOneVariable (Fm : CubeFamilyProperties vk) (hcube : IsCubeInOneVariable A B i T N) : ∀ R' ∈ B.variety, T ∈ monomials B.F.π R' :=
  ((Fm.cube_properties _ _ _ _ _ _ hcube).2.2.2.2.2.1 ()).2

theorem isStableIdeal_principalIdeal_of_isCubeInOneVariable (Fm : CubeFamilyProperties vk) (hcube : IsCubeInOneVariable A B i T N) : B.IsStableIdeal (principalIdeal T) :=
  ((Fm.cube_properties _ _ _ _ _ _ hcube).2.2.2.2.2.1 ()).1

theorem isStableIdeal_pullbackIdeal_of_isCubeInOneVariable (Fm : CubeFamilyProperties vk) (hcube : IsCubeInOneVariable A B i T N) {g : IdealSheaf vk A.K} (hg : A.IsStableIdeal g) :
    B.IsStableIdeal (pullbackIdeal i A.variety g) :=
  (Fm.cube_properties _ _ _ _ _ _ hcube).2.2.2.1 g hg

theorem isStableIdeal_principalIdeal_pow (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hcube : IsCubeInOneVariable A B i T N) (M : ℕ) : B.IsStableIdeal (principalIdeal (T ^ M)) := by
  rw [principalIdeal_pow]; exact ((C.see.st B).2.2 _ _ (isStableIdeal_principalIdeal_of_isCubeInOneVariable Fm hcube) (isStableIdeal_principalIdeal_of_isCubeInOneVariable Fm hcube)).2.2 M

theorem isStableIdeal_levelIdeal (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hcube : IsCubeInOneVariable A B i T N) {a b : IdealSheaf vk A.K} (ha : A.IsStableIdeal a)
    (hb : A.IsStableIdeal b) (M : ℕ) : B.IsStableIdeal (levelIdeal i A.variety T M a b) := by
  have hops := (C.see.st B).2.2
  exact (hops _ _ (hops _ _ (isStableIdeal_principalIdeal_pow Fm C hcube M) (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hb)).1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube ha)).2.1

theorem isStableIdeal_wallBlowupIdeal (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hcube : IsCubeInOneVariable A B i T N) {s a b c : IdealSheaf vk A.K} (hs : A.IsStableIdeal s)
    (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hc : A.IsStableIdeal c) (M : ℕ) : B.IsStableIdeal (wallBlowupIdeal A B i T s a b c M) := by
  have hops := (C.see.st B).2.2
  have hA := (C.see.st A).2.2
  exact (hops _ _ (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hs) (hops _ _ (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube (hA _ _ ha (hA _ _ hb hc).1).1)
    (isStableIdeal_levelIdeal Fm C hcube ha hb M)).1).1

theorem isPrincipalAt_of_mem_normalizedBlowup (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hcube : IsCubeInOneVariable A B i T N) {s a b c : IdealSheaf vk A.K}
    (hs : A.IsStableIdeal s) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hc : A.IsStableIdeal c) (M : ℕ) {z : Subalgebra vk.integer B.K}
    (hz : z ∈ normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M)) :
    IsPrincipalAt (pullbackIdeal i A.variety s) z ∧ IsPrincipalAt (pullbackIdeal i A.variety a) z ∧ IsPrincipalAt (pullbackIdeal i A.variety b) z ∧
      IsPrincipalAt (pullbackIdeal i A.variety c) z ∧ IsPrincipalAt (levelIdeal i A.variety T M a b) z := by
  have hz' := hz
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
  have hzl : CommutativeAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
  have hE := isDeterminedByDominated_pullbackIdeal_of_cube L hcube hzl
  have hpull : ∀ X, IsDeterminedByDominated B.variety X z → (IsPrincipalAt (pullback B.variety X) z ↔ IsPrincipalAt X z) := by
    intro X hX; unfold IsPrincipalAt; rw [pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd hX]
  obtain ⟨R₀, hR₀, h₀⟩ := exists_dominates_map_of_isCubeInOneVariable hcube R' hR'
  have h₀' := dominates_trans hd h₀
  have hA := (C.see.st A).2.2
  have hJ := isStableIdeal_wallBlowupIdeal Fm C hcube hs ha hb hc M
  have h1 := (L.normalizedBlowup_properties.var B.F.var hJ.1.1).2.2.1 z hz
  have hbc := (hA _ _ hb hc).1
  have habc := (hA _ _ ha hbc).1
  obtain ⟨hps, hrest⟩ := (C.cn.pr_mul hJ.1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hs).1
    ((C.see.st B).2.2 _ _ (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube habc) (isStableIdeal_levelIdeal Fm C hcube ha hb M)).1.1 hz).1 h1
  obtain ⟨hpabc, hwall⟩ := (C.cn.pr_mul hJ.1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube habc).1
    (isStableIdeal_levelIdeal Fm C hcube ha hb M).1 hz).1 hrest
  have e1 : pullback B.variety (pullbackIdeal i A.variety (idealMul a (idealMul b c))) z = pullback B.variety (idealMul (pullbackIdeal i A.variety a) (pullbackIdeal i A.variety (idealMul b c))) z := by
    rw [pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (hE _),
      pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (isDeterminedByDominated_idealMul (hE _) (hE _)), pullbackIdeal_idealMul L.var A.F.var hR₀ hzl h₀']
  have e2 : pullback B.variety (pullbackIdeal i A.variety (idealMul b c)) z = pullback B.variety (idealMul (pullbackIdeal i A.variety b) (pullbackIdeal i A.variety c)) z := by
    rw [pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (hE _),
      pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (isDeterminedByDominated_idealMul (hE _) (hE _)), pullbackIdeal_idealMul L.var A.F.var hR₀ hzl h₀']
  have hpabc' : IsPrincipalAt (pullback B.variety (idealMul (pullbackIdeal i A.variety a) (pullbackIdeal i A.variety (idealMul b c)))) z := by
    unfold IsPrincipalAt at hpabc ⊢; rwa [← e1]
  obtain ⟨hpa, hpbc⟩ := (C.cn.pr_mul hJ.1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube ha).1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hbc).1 hz).1 hpabc'
  have hpbc' : IsPrincipalAt (pullback B.variety (idealMul (pullbackIdeal i A.variety b) (pullbackIdeal i A.variety c))) z := by
    unfold IsPrincipalAt at hpbc ⊢; rwa [← e2]
  obtain ⟨hpb, hpc⟩ := (C.cn.pr_mul hJ.1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hb).1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hc).1 hz).1 hpbc'
  refine ⟨(hpull _ (hE _)).1 hps, (hpull _ (hE _)).1 hpa, (hpull _ (hE _)).1 hpb, (hpull _ (hE _)).1 hpc,
    (hpull _ (isDeterminedByDominated_idealAdd (isDeterminedByDominated_idealMul (isDeterminedByDominated_principalIdeal _ _ _) (hE _)) (hE _))).1 hwall⟩

theorem span_subset_span_of_subset_span {R : Subalgebra vk.integer B.K} {S S' : Set B.K} (h : S ⊆ span R S') : span R S ⊆ span R S' :=
  span_subset_of_subset (S := Submodule.span R S') h

theorem ne_zero_of_pullbackIdeal_eq_span_singleton (L : AlgebraicLemmas vk) (hcube : IsCubeInOneVariable A B i T N) {g : IdealSheaf vk A.K} (hg : IsCoherentIdealSheaf A.variety g)
    {z R₀} (hR₀ : R₀ ∈ A.variety) (hzl : CommutativeAlgebra.IsLocalSubalgebra z) (h₀ : Dominates z (R₀.map (i.restrictScalars vk.integer))) {f : B.K}
    (hf : pullbackIdeal i A.variety g z = span z {f}) : f ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_of_isCoherentIdealSheaf L.var L.idls A.F.var hg hR₀
  have h : i x ∈ pullbackIdeal i A.variety g z := by
    rw [pullbackIdeal_eq_span_image L.var A.F.var hR₀ hzl h₀]; exact mem_span_of_mem ⟨x, hx, rfl⟩
  rw [hf] at h
  obtain ⟨r, -, h⟩ := mem_span_singleton.1 h
  rintro rfl
  rw [mul_zero, map_eq_zero_iff i (RingHom.injective i.toRingHom)] at h
  exact hx0 h

theorem idealMul_principalIdeal_pow_eq_span_singleton {z : Subalgebra vk.integer B.K} {b : IdealSheaf vk A.K} {g : B.K} (M : ℕ) (hg : pullbackIdeal i A.variety b z = span z {g}) :
    idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b) z = span z {T ^ M * g} := by
  unfold idealMul principalIdeal; rw [hg, span_setOf_mul_span_eq_span_mul, Set.singleton_mul_singleton]

theorem levelIdeal_eq_span {z : Subalgebra vk.integer B.K} {a b : IdealSheaf vk A.K} {f g : B.K} (M : ℕ) (hf : pullbackIdeal i A.variety a z = span z {f})
    (hg : pullbackIdeal i A.variety b z = span z {g}) : levelIdeal i A.variety T M a b z = span z ({T ^ M * g} ∪ {f}) := by
  unfold levelIdeal idealAdd; rw [idealMul_principalIdeal_pow_eq_span_singleton M hg, hf, span_union_span]

theorem isPrincipalWithUnitRatio_iff (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hcube : IsCubeInOneVariable A B i T N) {s a b c : IdealSheaf vk A.K}
    (hs : A.IsStableIdeal s) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hc : A.IsStableIdeal c) (M : ℕ) {z : Subalgebra vk.integer B.K}
    (hz : z ∈ normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M)) :
    IsPrincipalWithUnitRatio i A.variety T M a b z ↔ (pullback B.variety (levelIdeal i A.variety T M a b) z ⊆ pullback B.variety (pullbackIdeal i A.variety a) z ∧
      pullback B.variety (levelIdeal i A.variety T M a b) z ⊆ pullback B.variety (idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b)) z) := by
  have hz' := hz
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
  have hzl : CommutativeAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
  have hE := isDeterminedByDominated_pullbackIdeal_of_cube L hcube hzl
  obtain ⟨R₀, hR₀, h₀⟩ := exists_dominates_map_of_isCubeInOneVariable hcube R' hR'
  have h₀' := dominates_trans hd h₀
  rw [pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (hE _),
    pullback_eq_of_isDeterminedByDominated L.idls B.F.var hR' hzl hd (isDeterminedByDominated_idealMul (isDeterminedByDominated_principalIdeal _ _ _) (hE _)),
    pullback_eq_of_isDeterminedByDominated (X := levelIdeal i A.variety T M a b) L.idls B.F.var hR' hzl hd
      (isDeterminedByDominated_idealAdd (isDeterminedByDominated_idealMul (isDeterminedByDominated_principalIdeal _ _ _) (hE _)) (hE _))]
  obtain ⟨-, ⟨f, hf⟩, ⟨g, hg⟩, -, -⟩ := isPrincipalAt_of_mem_normalizedBlowup L Fm C hcube hs ha hb hc M hz
  have hf0 := ne_zero_of_pullbackIdeal_eq_span_singleton L hcube ha.1.1 hR₀ hzl h₀' hf
  have hg0 := ne_zero_of_pullbackIdeal_eq_span_singleton L hcube hb.1.1 hR₀ hzl h₀' hg
  have hT0 : T ≠ 0 := (mem_monomials_of_isCubeInOneVariable Fm hcube R' hR').2.1
  constructor
  · rintro ⟨f', g', hf', hg', hu⟩
    have hsp := span_singleton_eq_of_isUnitIn_div hu
    rw [levelIdeal_eq_span M hf' hg', hf', idealMul_principalIdeal_pow_eq_span_singleton M hg', hsp]
    exact ⟨span_subset_span_of_subset_span (Set.union_subset (fun x hx => mem_span_of_mem hx)
        (by rw [← hsp]; exact fun x hx => mem_span_of_mem hx)),
      span_subset_span_of_subset_span (Set.union_subset (fun x hx => mem_span_of_mem hx)
        (by rw [← hsp]; exact fun x hx => mem_span_of_mem hx))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨f, g, hf, hg, ?_⟩
    rw [levelIdeal_eq_span M hf hg, hf] at h1
    rw [levelIdeal_eq_span M hf hg, idealMul_principalIdeal_pow_eq_span_singleton M hg] at h2
    have e : span z {f} = span z {T ^ M * g} :=
      subset_antisymm ((span_mono Set.subset_union_right).trans h2)
        ((span_mono Set.subset_union_left).trans h1)
    exact isUnitIn_div_of_span_eq hf0 (mul_ne_zero (pow_ne_zero _ hT0) hg0) e

theorem dominates_top_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : K →ₐ[k] K') :
    Dominates (⊤ : Subalgebra vk.integer K') ((⊤ : Subalgebra vk.integer K).map j) := by
  refine ⟨le_top, fun x hx => ⟨trivial, ?_⟩⟩
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx1
  rintro ⟨-, h0, -⟩
  apply hx2
  rw [show (j.restrictScalars vk.integer) y = j y from rfl, isUnitIn_map_iff]
  refine ⟨trivial, ?_, trivial⟩
  rintro rfl; simp at h0

theorem wallBlowup_isOpenSubspace_and_top_mem (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hcube : IsCubeInOneVariable A B i T N) {s H a b c : IdealSheaf vk A.K}
    {V : ModelSpace vk A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) :
    IsOpenSubspace (wallBlowup A B i T s V a b c M) (normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M)) ∧
      B.F.G.IsCoveredByHomogeneousCharts (wallBlowup A B i T s V a b c M) ∧ ⊤ ∈ wallBlowup A B i T s V a b c M := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  have hJ := isStableIdeal_wallBlowupIdeal Fm C hcube hs ha hb hc M
  have hops := (C.see.st B).2.2
  have hA := (C.see.st A).2.2
  have habc := (hA _ _ ha (hA _ _ hb hc).1).1
  have h9 := (Fm.cube_properties _ _ _ _ _ _ hcube).2.2.2.2.2.2.2.2 s V hs.1 hrad.op hrad.inv
    (idealMul (pullbackIdeal i A.variety (idealMul a (idealMul b c))) (levelIdeal i A.variety T M a b))
    (hops _ _ (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube habc) (isStableIdeal_levelIdeal Fm C hcube ha hb M)).1.1
  dsimp only at h9
  have h2 := C.cn.opens (F := B.F) hJ.1 (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube ha).1 (isStableIdeal_levelIdeal Fm C hcube ha hb M).1
    {R ∈ normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M) | pullback B.variety (levelIdeal i A.variety T M a b) R ⊆ pullback B.variety (pullbackIdeal i A.variety a) R}
    (by simp)
  have h3 := C.cn.opens (F := B.F) hJ.1 (hops _ _ (isStableIdeal_principalIdeal_pow Fm C hcube M) (isStableIdeal_pullbackIdeal_of_isCubeInOneVariable Fm hcube hb)).1.1
    (isStableIdeal_levelIdeal Fm C hcube ha hb M).1
    {R ∈ normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M) | pullback B.variety (levelIdeal i A.variety T M a b) R ⊆
      pullback B.variety (idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b)) R} (by simp)
  have heq : wallBlowup A B i T s V a b c M =
      {z ∈ normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M) | ∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer))} ∩
      ({R ∈ normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M) | pullback B.variety (levelIdeal i A.variety T M a b) R ⊆ pullback B.variety (pullbackIdeal i A.variety a) R} ∩
       {R ∈ normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M) | pullback B.variety (levelIdeal i A.variety T M a b) R ⊆
         pullback B.variety (idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b)) R}) := by
    ext z
    constructor
    · rintro ⟨hz, hy, hw⟩
      have := (isPrincipalWithUnitRatio_iff L Fm C hcube hs ha hb hc M hz).1 hw
      exact ⟨⟨hz, hy⟩, ⟨hz, this.1⟩, ⟨hz, this.2⟩⟩
    · rintro ⟨⟨hz, hy⟩, ⟨-, h1⟩, ⟨-, h2⟩⟩
      exact ⟨hz, hy, (isPrincipalWithUnitRatio_iff L Fm C hcube hs ha hb hc M hz).2 ⟨h1, h2⟩⟩
  have hi1 := (C.cn.inter hJ.1 h2.1 h2.2.1 h3.1 h3.2.1).1
  have hi2 := (C.cn.inter hJ.1 h9.1 h9.2 hi1.1 hi1.2).1
  have htop2 := h2.2.2
  have htop3 := h3.2.2
  refine ⟨by rw [heq]; exact hi2.1, by rw [heq]; exact hi2.2, ?_⟩
  exact ⟨htop2.1, ⟨⊤, hrad.top, dominates_top_map i⟩,
    (isPrincipalWithUnitRatio_iff L Fm C hcube hs ha hb hc M htop2.1).2 ⟨htop2.2, htop3.2⟩⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
