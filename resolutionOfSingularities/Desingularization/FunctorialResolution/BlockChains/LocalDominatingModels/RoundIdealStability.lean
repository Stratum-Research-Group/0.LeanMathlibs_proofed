import Desingularization.SemistableReduction.LocalDominatingModels.RoundIdealStability
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FamilyResults
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_dominates_map_of_isOneVariableCube (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) : ∀ R' ∈ B.space, ∃ R₀ ∈ A.space, Desingularization.LogRegularModels.Dominates R' (R₀.map i) := by
  intro R' hR'
  have h := hcube.X_eq
  change R' ∈ B.F.X at hR'
  rw [h] at hR'
  obtain ⟨R, hR, hd, -⟩ := hR'
  exact ⟨R, hR, hd⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isDeterminedBelow_pullAlong_of_isOneVariableCube (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {z : Subalgebra k B.K} (hz : BirationalAlgebra.IsLocalSubalgebra z)
    (g : Desingularization.LogRegularModels.IdealSheaf k A.K) : IsDeterminedBelow B.space (pullAlong i A.space g) z :=
  isDeterminedBelow_pullAlong L.var A.F.var (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_dominates_map_of_isOneVariableCube hcube) (fun _ hR' => isLocalSubalgebra_of_mem_of_isNormalVariety L.base L.var B.F.var hR') hz g

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mem_monomials_boundaryIdeal_of_isOneVariableCube (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) : ∀ R' ∈ B.space, T ∈ Desingularization.LogRegularModels.monomials B.F.π R' :=
  ((Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.1 ()).2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_of_isOneVariableCube (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) : B.IsStable (principalIdeal T) :=
  ((Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.1 ()).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {g : Desingularization.LogRegularModels.IdealSheaf k A.K} (hg : A.IsStable g) :
    B.IsStable (pullAlong i A.space g) :=
  (Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.1 g hg

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_pow (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (M : ℕ) : B.IsStable (principalIdeal (T ^ M)) := by
  rw [principalIdeal_pow]; exact ((C.see.st B).2.2 _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_of_isOneVariableCube Fm hcube) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_of_isOneVariableCube Fm hcube)).2.2 M

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_wallIdeal (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a)
    (hb : A.IsStable b) (M : ℕ) : B.IsStable (wallIdeal i A.space T M a b) := by
  have hops := (C.see.st B).2.2
  exact (hops _ _ (hops _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_pow Fm C hcube M) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hb)).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube ha)).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_roundIdeal (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {s a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s)
    (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) (M : ℕ) : B.IsStable (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) := by
  have hops := (C.see.st B).2.2
  have hA := (C.see.st A).2.2
  exact (hops _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hs) (hops _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube (hA _ _ ha (hA _ _ hb hc).1).1)
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_wallIdeal Fm C hcube ha hb M)).1).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isPrincipalAt_of_mem_normalizedBlowup_roundIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {s a b c : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hs : A.IsStable s) (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) (M : ℕ) {z : Subalgebra k B.K}
    (hz : z ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M)) :
    IsPrincipalAt (pullAlong i A.space s) z ∧ IsPrincipalAt (pullAlong i A.space a) z ∧ IsPrincipalAt (pullAlong i A.space b) z ∧
      IsPrincipalAt (pullAlong i A.space c) z ∧ IsPrincipalAt (wallIdeal i A.space T M a b) z := by
  have hz' := hz
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
  have hzl : BirationalAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
  have hE := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isDeterminedBelow_pullAlong_of_isOneVariableCube L hcube hzl
  have hpull : ∀ X, IsDeterminedBelow B.space X z → (IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space X) z ↔ IsPrincipalAt X z) := by
    intro X hX; unfold IsPrincipalAt; rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd hX]
  obtain ⟨R₀, hR₀, h₀⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_dominates_map_of_isOneVariableCube hcube R' hR'
  have h₀' := dominates_trans hd h₀
  have hA := (C.see.st A).2.2
  have hJ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_roundIdeal Fm C hcube hs ha hb hc M
  have h1 := (L.normalizedBlowupChartDescription.var B.F.var hJ.1.1).2.2.1 z hz
  have hbc := (hA _ _ hb hc).1
  have habc := (hA _ _ ha hbc).1
  obtain ⟨hps, hrest⟩ := (C.cn.pr_mul hJ.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hs).1
    ((C.see.st B).2.2 _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube habc) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_wallIdeal Fm C hcube ha hb M)).1.1 hz).1 h1
  obtain ⟨hpabc, hwall⟩ := (C.cn.pr_mul hJ.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube habc).1
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_wallIdeal Fm C hcube ha hb M).1 hz).1 hrest
  have e1 : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space (mulIdeal a (mulIdeal b c))) z = Desingularization.LogRegularModels.pullback B.space (mulIdeal (pullAlong i A.space a) (pullAlong i A.space (mulIdeal b c))) z := by
    rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (hE _),
      pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (isDeterminedBelow_mulIdeal (hE _) (hE _)), pullAlong_mulIdeal L.var A.F.var hR₀ hzl h₀']
  have e2 : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space (mulIdeal b c)) z = Desingularization.LogRegularModels.pullback B.space (mulIdeal (pullAlong i A.space b) (pullAlong i A.space c)) z := by
    rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (hE _),
      pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (isDeterminedBelow_mulIdeal (hE _) (hE _)), pullAlong_mulIdeal L.var A.F.var hR₀ hzl h₀']
  have hpabc' : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (mulIdeal (pullAlong i A.space a) (pullAlong i A.space (mulIdeal b c)))) z := by
    unfold IsPrincipalAt at hpabc ⊢; rwa [← e1]
  obtain ⟨hpa, hpbc⟩ := (C.cn.pr_mul hJ.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube ha).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hbc).1 hz).1 hpabc'
  have hpbc' : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (mulIdeal (pullAlong i A.space b) (pullAlong i A.space c))) z := by
    unfold IsPrincipalAt at hpbc ⊢; rwa [← e2]
  obtain ⟨hpb, hpc⟩ := (C.cn.pr_mul hJ.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hb).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hc).1 hz).1 hpbc'
  refine ⟨(hpull _ (hE _)).1 hps, (hpull _ (hE _)).1 hpa, (hpull _ (hE _)).1 hpb, (hpull _ (hE _)).1 hpc,
    (hpull _ (isDeterminedBelow_addIdeal (isDeterminedBelow_mulIdeal (isDeterminedBelow_principalIdeal _ _ _) (hE _)) (hE _))).1 hwall⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.spanIn_subset_spanIn_of_subset {R : Subalgebra k B.K} {S S' : Set B.K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R S') : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R S' :=
  spanIn_subset (S := Submodule.span R S') h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.ne_zero_of_pullAlong_eq_spanIn_singleton (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {g : Desingularization.LogRegularModels.IdealSheaf k A.K} (hg : Desingularization.LogRegularModels.IsCoherentIdeal A.space g)
    {z R₀} (hR₀ : R₀ ∈ A.space) (hzl : BirationalAlgebra.IsLocalSubalgebra z) (h₀ : Desingularization.LogRegularModels.Dominates z (R₀.map i)) {f : B.K}
    (hf : pullAlong i A.space g z = Desingularization.LogRegularModels.spanIn z {f}) : f ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_of_isCoherentIdeal L.var L.idls A.F.var hg hR₀
  have h : i x ∈ pullAlong i A.space g z := by
    rw [pullAlong_apply_eq_spanIn_image L.var A.F.var hR₀ hzl h₀]; exact mem_spanIn_of_mem ⟨x, hx, rfl⟩
  rw [hf] at h
  obtain ⟨r, -, h⟩ := mem_spanIn_singleton_iff.1 h
  rintro rfl
  rw [mul_zero, map_eq_zero_iff i (RingHom.injective i.toRingHom)] at h
  exact hx0 h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mulIdeal_principalIdeal_pow_pullAlong_eq {z : Subalgebra k B.K} {b : Desingularization.LogRegularModels.IdealSheaf k A.K} {g : B.K} (M : ℕ) (hg : pullAlong i A.space b z = Desingularization.LogRegularModels.spanIn z {g}) :
    mulIdeal (principalIdeal (T ^ M)) (pullAlong i A.space b) z = Desingularization.LogRegularModels.spanIn z {T ^ M * g} := by
  unfold mulIdeal principalIdeal; rw [hg, spanIn_mul_spanIn, Set.singleton_mul_singleton]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.wallIdeal_apply_eq_spanIn {z : Subalgebra k B.K} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {f g : B.K} (M : ℕ) (hf : pullAlong i A.space a z = Desingularization.LogRegularModels.spanIn z {f})
    (hg : pullAlong i A.space b z = Desingularization.LogRegularModels.spanIn z {g}) : wallIdeal i A.space T M a b z = Desingularization.LogRegularModels.spanIn z ({T ^ M * g} ∪ {f}) := by
  unfold wallIdeal addIdeal; rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mulIdeal_principalIdeal_pow_pullAlong_eq M hg, hf, spanIn_union_spanIn]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isOnWall_iff (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {s a b c : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hs : A.IsStable s) (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) (M : ℕ) {z : Subalgebra k B.K}
    (hz : z ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M)) :
    IsOnWall i A.space T M a b z ↔ (Desingularization.LogRegularModels.pullback B.space (wallIdeal i A.space T M a b) z ⊆ Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a) z ∧
      Desingularization.LogRegularModels.pullback B.space (wallIdeal i A.space T M a b) z ⊆ Desingularization.LogRegularModels.pullback B.space (mulIdeal (principalIdeal (T ^ M)) (pullAlong i A.space b)) z) := by
  have hz' := hz
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
  have hzl : BirationalAlgebra.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
  have hE := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isDeterminedBelow_pullAlong_of_isOneVariableCube L hcube hzl
  obtain ⟨R₀, hR₀, h₀⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.exists_dominates_map_of_isOneVariableCube hcube R' hR'
  have h₀' := dominates_trans hd h₀
  rw [pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (hE _),
    pullback_apply_eq_of_isDeterminedBelow L.idls B.F.var hR' hzl hd (isDeterminedBelow_mulIdeal (isDeterminedBelow_principalIdeal _ _ _) (hE _)),
    pullback_apply_eq_of_isDeterminedBelow (X := wallIdeal i A.space T M a b) L.idls B.F.var hR' hzl hd
      (isDeterminedBelow_addIdeal (isDeterminedBelow_mulIdeal (isDeterminedBelow_principalIdeal _ _ _) (hE _)) (hE _))]
  obtain ⟨-, ⟨f, hf⟩, ⟨g, hg⟩, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isPrincipalAt_of_mem_normalizedBlowup_roundIdeal L Fm C hcube hs ha hb hc M hz
  have hf0 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.ne_zero_of_pullAlong_eq_spanIn_singleton L hcube ha.1.1 hR₀ hzl h₀' hf
  have hg0 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.ne_zero_of_pullAlong_eq_spanIn_singleton L hcube hb.1.1 hR₀ hzl h₀' hg
  have hT0 : T ≠ 0 := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mem_monomials_boundaryIdeal_of_isOneVariableCube Fm hcube R' hR').2.1
  constructor
  · rintro ⟨f', g', hf', hg', hu⟩
    have hsp := spanIn_singleton_eq_of_isUnitIn_div hu
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.wallIdeal_apply_eq_spanIn M hf' hg', hf', _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mulIdeal_principalIdeal_pow_pullAlong_eq M hg', hsp]
    exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.spanIn_subset_spanIn_of_subset (Set.union_subset (fun x hx => mem_spanIn_of_mem hx)
        (by rw [← hsp]; exact fun x hx => mem_spanIn_of_mem hx)),
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.spanIn_subset_spanIn_of_subset (Set.union_subset (fun x hx => mem_spanIn_of_mem hx)
        (by rw [← hsp]; exact fun x hx => mem_spanIn_of_mem hx))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨f, g, hf, hg, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.wallIdeal_apply_eq_spanIn M hf hg, hf] at h1
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.wallIdeal_apply_eq_spanIn M hf hg, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.mulIdeal_principalIdeal_pow_pullAlong_eq M hg] at h2
    have e : Desingularization.LogRegularModels.spanIn z {f} = Desingularization.LogRegularModels.spanIn z {T ^ M * g} :=
      subset_antisymm ((spanIn_mono Set.subset_union_right).trans h2)
        ((spanIn_mono Set.subset_union_left).trans h1)
    exact isUnitIn_div_of_spanIn_singleton_eq hf0 (mul_ne_zero (pow_ne_zero _ hT0) hg0) e

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isOpenSubspace_roundSpace (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {s H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {V : Desingularization.LogRegularModels.Model k A.K} {M e : ℕ} (hrad : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s V H a b c M e) :
    Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M) (Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M)) ∧
      B.F.G.IsCoveredByInvariantCharts (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M) ∧ ⊤ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  have hJ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_roundIdeal Fm C hcube hs ha hb hc M
  have hops := (C.see.st B).2.2
  have hA := (C.see.st A).2.2
  have habc := (hA _ _ ha (hA _ _ hb hc).1).1
  have h9 := (Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.2.2.2 s V hs.1 hrad.op hrad.inv
    (mulIdeal (pullAlong i A.space (mulIdeal a (mulIdeal b c))) (wallIdeal i A.space T M a b))
    (hops _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube habc) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_wallIdeal Fm C hcube ha hb M)).1.1
  dsimp only at h9
  have h2 := C.cn.opens (F := B.F) hJ.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube ha).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_wallIdeal Fm C hcube ha hb M).1
    {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) | pullback B.space (wallIdeal i A.space T M a b) R ⊆ Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a) R}
    (by simp)
  have h3 := C.cn.opens (F := B.F) hJ.1 (hops _ _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_principalIdeal_pow Fm C hcube M) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_pullAlong_of_isOneVariableCube Fm hcube hb)).1.1
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_wallIdeal Fm C hcube ha hb M).1
    {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) | pullback B.space (wallIdeal i A.space T M a b) R ⊆
      Desingularization.LogRegularModels.pullback B.space (mulIdeal (principalIdeal (T ^ M)) (pullAlong i A.space b)) R} (by simp)
  have heq : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M =
      {z ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i)} ∩
      ({R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) | pullback B.space (wallIdeal i A.space T M a b) R ⊆ Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a) R} ∩
       {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) | pullback B.space (wallIdeal i A.space T M a b) R ⊆
         Desingularization.LogRegularModels.pullback B.space (mulIdeal (principalIdeal (T ^ M)) (pullAlong i A.space b)) R}) := by
    ext z
    constructor
    · rintro ⟨hz, hy, hw⟩
      have := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isOnWall_iff L Fm C hcube hs ha hb hc M hz).1 hw
      exact ⟨⟨hz, hy⟩, ⟨hz, this.1⟩, ⟨hz, this.2⟩⟩
    · rintro ⟨⟨hz, hy⟩, ⟨-, h1⟩, ⟨-, h2⟩⟩
      exact ⟨hz, hy, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isOnWall_iff L Fm C hcube hs ha hb hc M hz).2 ⟨h1, h2⟩⟩
  have hi1 := (C.cn.inter hJ.1 h2.1 h2.2.1 h3.1 h3.2.1).1
  have hi2 := (C.cn.inter hJ.1 h9.1 h9.2 hi1.1 hi1.2).1
  have htop2 := h2.2.2
  have htop3 := h3.2.2
  refine ⟨by rw [heq]; exact hi2.1, by rw [heq]; exact hi2.2, ?_⟩
  exact ⟨htop2.1, ⟨⊤, hrad.top, dominates_top_map_top i⟩,
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isOnWall_iff L Fm C hcube hs ha hb hc M htop2.1).2 ⟨htop2.2, htop3.2⟩⟩

end
end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
