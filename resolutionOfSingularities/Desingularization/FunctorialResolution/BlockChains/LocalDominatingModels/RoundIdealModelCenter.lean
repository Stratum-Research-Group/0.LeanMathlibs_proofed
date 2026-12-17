import Desingularization.SemistableReduction.LocalDominatingModels.RoundIdealModelCenter
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PullAlongOneVariableCube
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} {M e : ℕ} {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c₀ c₁ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (h : A.IsStable J) : B.IsStable (pullAlong i A.space J) :=
  (Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.1 J h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_principalIdeal (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) : B.IsStable (principalIdeal T) :=
  ((Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hc).2.2.2.2.2.1 ()).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_wallIdeal (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (ha : A.IsStable a) (hb : A.IsStable b) :
    B.IsStable (wallIdeal i A.space T M a b) := by
  unfold wallIdeal; rw [principalIdeal_pow]
  have hT := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_principalIdeal Fm hc
  have st := (Cc.see.st B).2.2
  exact (st _ _ (st _ _ ((st _ _ hT hT).2.2 M) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hc hb)).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hc ha)).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_mulIdeal_mulIdeal (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) : A.IsStable (mulIdeal a (mulIdeal b c)) :=
  ((Cc.see.st A).2.2 _ _ ha ((Cc.see.st A).2.2 _ _ hb hc).1).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.hasCenter_iff_isModelCenter_roundIdeal (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {u : B.Point}
    (hu : u ∈ C.tube C.X) (z : Subalgebra k B.K) :
    (z ∈ C.X ∧ u.HasCenter z ↔ IsCenterOnNormalizedBlowup B.F (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) u z) ∧
    (z ∈ C.X ∧ u.HasCenter z ↔ IsCenterOnNormalizedBlowup C (fun R => (R : Set B.K)) u z) :=
  (h4 A B i T N s V H a b c M e C c₀ c₁ hR).2.2.2.2.2.2 u hu z

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_hasCenter_isPrincipalAt_pullback (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k)
    (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {u : B.Point} (hu : u ∈ C.tube C.X) :
    ∃ z, z ∈ C.X ∧ u.HasCenter z ∧ IsCenterOnNormalizedBlowup B.F (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) u z ∧
      IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space s)) z ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) z ∧
      IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) z ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space (mulIdeal a (mulIdeal b c)))) z := by
  obtain ⟨z, hz, hcz⟩ := hu.2.2
  have hcn := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.hasCenter_iff_isModelCenter_roundIdeal h4 hR hu z).1.1 ⟨hz, hcz⟩
  have hq : B.F.IsAdmissibleIdeal B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) := hR.set.loc.st.1
  have hpr : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M)) z :=
    (Cc.cn.dom hq hq (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.tube_subset_frame_tube_space Fm hR hu) hcn hcn).1 ⟨le_rfl, subset_rfl⟩
  have hs := hR.rad.st
  have hst := (Cc.see.st B).2.2
  have qs := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hR.set.cube hs.1
  have qabc := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hR.set.cube (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_mulIdeal_mulIdeal Cc hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2)
  have qw := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_wallIdeal (M := M) Fm Cc hR.set.cube hs.2.2.1 hs.2.2.2.1
  have qY := (hst _ _ qabc qw).1
  obtain ⟨ps, pY⟩ := (Cc.cn.pr_mul hq qs.1 qY.1 hcn.1).1 hpr
  obtain ⟨pabc, -⟩ := (Cc.cn.pr_mul hq qabc.1 qw.1 hcn.1).1 pY
  have hzX := hz
  rw [hR.X_eq] at hzX
  obtain ⟨f, g, hf, hg, -⟩ := hzX.2.2
  have hl := isLocalSubalgebra_of_mem_isNormalVariety L.base L.var C.var hz
  have hd := exists_dominates_of_mem_normalizedBlowup hcn.1
  refine ⟨z, hz, hcz, hcn, ps, ?_, ?_, pabc⟩
  · unfold IsPrincipalAt; rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_pullAlong_eq_of_isOneVariableCube L hR.set.cube hl hd]; exact ⟨f, hf⟩
  · unfold IsPrincipalAt; rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_pullAlong_eq_of_isOneVariableCube L hR.set.cube hl hd]; exact ⟨g, hg⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.dominates_of_isModelCenter_of_hasCenter (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {σ : Desingularization.LogRegularModels.IdealSheaf k B.K} {u : B.Point} {S z : Subalgebra k B.K} (h : IsCenterOnNormalizedBlowup C σ u S) (hz : z ∈ C.X)
    (hcz : u.HasCenter z) : Desingularization.LogRegularModels.Dominates S z := by
  obtain ⟨z', hz', d⟩ := exists_dominates_of_mem_normalizedBlowup h.1
  have := L.valuation_point.cen_uniq C.var hz' hz (hasCenter_of_dominates h.2 d) hcz
  subst this; exact d

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.modelBoundsTaylorNorm_of_isPrincipalAt (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k)
    (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {σ σ' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hσ' : B.IsStable σ') {u : B.Point}
    (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnNormalizedBlowup C σ u R ↔ IsCenterOnNormalizedBlowup B.F σ' u R) (hg : IsLogRegularAtCenterOnBlowup B.F σ' u) {z : Subalgebra k B.K}
    (hz : z ∈ C.X) (hcz : u.HasCenter z) {J : Desingularization.LogRegularModels.IdealSheaf k B.K} (hJ : B.IsStable J) (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space J) z) :
    B.ModelBoundsTaylorNorm σ' J u := by
  obtain ⟨S, hS, hgood⟩ := hg
  have hcn := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.hasCenter_iff_isModelCenter_roundIdeal h4 hR hu z).1.1 ⟨hz, hcz⟩
  have hq : B.F.IsAdmissibleIdeal B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) := hR.set.loc.st.1
  have d := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.dominates_of_isModelCenter_of_hasCenter L ((hc S).2 hS) hz hcz
  have pS := Cc.cn.pr_up hq hσ'.1 hcn.1 hS.1 d hp
  exact Cc.cn.pr_see B.pp hσ'.1 hJ.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.tube_subset_frame_tube_space Fm hR hu) ⟨S, hS, hgood⟩ ⟨S, hS, pS⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.boundsMutually_of_boundsMutually (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁)
    {σ σ' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hσ : c₀.IsStable C.X σ) (hσ' : B.IsStable σ') {u : B.Point} (hu : u ∈ C.tube C.X)
    (hc : ∀ R, IsCenterOnNormalizedBlowup C σ u R ↔ IsCenterOnNormalizedBlowup B.F σ' u R) {σ₂ : Desingularization.LogRegularModels.IdealSheaf k B.K} (h₂ : c₀.IsStable C.X σ₂) (hpe : BoundsMutually C σ σ₂ u)
    {σ₂' : Desingularization.LogRegularModels.IdealSheaf k B.K} (h₂' : B.IsStable σ₂') (hc₂ : ∀ R, IsCenterOnNormalizedBlowup C σ₂ u R ↔ IsCenterOnNormalizedBlowup B.F σ₂' u R) : B.BoundsMutually σ' σ₂' u := by
  let A' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.frameWithChain C c₀ hR.pp
  obtain ⟨s₀', s', hs₀', hL₀, hl⟩ := Cc.see.characterDegree A' 1 σ ![σ₂] hσ (fun l => by fin_cases l; exact h₂)
  obtain ⟨-, hL1, hcomm⟩ := hl 0
  obtain ⟨R, hR1, hR0⟩ := hcomm u hu ⟨hpe.2, hpe.1⟩
  obtain ⟨ρ', hρ', hcρ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_isStable_isModelCenter_iff_of_isStable Fm hR hs₀'
  obtain ⟨S, hSn, hSc, cS, -⟩ := hpe.1
  obtain ⟨S₂, hS₂n, hS₂c, cS₂, -⟩ := hpe.2
  have tB := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.tube_subset_frame_tube_space Fm hR hu
  have cnS : IsCenterOnNormalizedBlowup C σ u S := ⟨hSn, hSc⟩
  have cnS₂ : IsCenterOnNormalizedBlowup C σ₂ u S₂ := ⟨hS₂n, hS₂c⟩
  have pe := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_boundaryIdeal_eq_of_isModelCenter L Fm hR cnS
  have pe₂ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_boundaryIdeal_eq_of_isModelCenter L Fm hR cnS₂
  have lb1 := (isLogBlowupPoint_congr pe).1 ((hL₀ u hu S R cnS hR0).2 ⟨cS⟩)
  have lb2 := (isLogBlowupPoint_congr pe₂).1 ((hL1 u hu S₂ R cnS₂ hR1).2 ⟨cS₂⟩)
  have P1 := (Cc.lb.good B.pp hσ'.1 hρ'.1 tB ((hc S).1 cnS) ((hcρ u hu R).1 hR0)
    ((isLogRegular_congr pe).1 ⟨cS⟩) lb1).2.1
  have P2 := (Cc.lb.good B.pp h₂'.1 hρ'.1 tB ((hc₂ S₂).1 cnS₂) ((hcρ u hu R).1 hR0)
    ((isLogRegular_congr pe₂).1 ⟨cS₂⟩) lb2).2.1
  exact ⟨Cc.see.trans B σ' ρ' σ₂' hσ' hρ' h₂' u tB P1.1 P2.2, Cc.see.trans B σ₂' ρ' σ' h₂' hρ' hσ' u tB P2.1 P1.2⟩

end Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
