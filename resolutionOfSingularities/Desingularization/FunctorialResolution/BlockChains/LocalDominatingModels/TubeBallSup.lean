import Desingularization.SemistableReduction.LocalDominatingModels.TubeBallSup
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RestrictionUniqueness
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} {M e : ℕ} {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c₀ c₁ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.mem_monomials_of_dominates (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {R'' S : Subalgebra k B.K} (h'' : R'' ∈ B.space)
    (hlS : BirationalAlgebra.IsLocalSubalgebra S) (dS : Desingularization.LogRegularModels.Dominates S R'') : T ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal S := by
  refine Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.mono_subset_of_le dS.1 ?_ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.mem_monomials_of_mem_space L Fm hc h'')
  show Desingularization.LogRegularModels.pullback B.F.X B.F.π S = Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback B.F.X B.F.π R'')
  rw [L.idls.pull_at B.F.var h'' hlS dS, L.idls.pull_self B.F.var B.F.idl h'']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isGoodAtCenter_of_mem_tube (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {x : A.Point} (hx : x ∈ A.F.tube V) : IsLogRegularAtCenterOnBlowup A.F s x := by
  obtain ⟨y, hyV, hcy⟩ := hx.2.2
  exact ⟨y, ⟨hR.rad.op.1 hyV, hcy⟩, hR.rad.good y hyV⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.ballSup_pullAlong_le (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k)
    (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {σ σ' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hσ' : B.IsStable σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnNormalizedBlowup C σ u R ↔ IsCenterOnNormalizedBlowup B.F σ' u R) (hg : IsLogRegularAtCenterOnBlowup C σ u)
    {w : A.Point} (hw : IsRestriction i u w) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ballSup B.F σ' (pullAlong i A.space H) r u ≤ A.idealNorm c w * u.v T ^ e := by
  have tB := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.tube_subset_frame_tube_space Fm hR hu
  have rt := h4 A B i T N s V H a b c M e C c₀ c₁ hR
  have st := hR.rad.st
  have hJ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hR.set.cube st.2.1
  obtain ⟨z, hz, hcz, hcn, -, pa, pb, pabc⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_hasCenter_isPrincipalAt_pullback L Fm Cc h4 hR hu
  obtain ⟨S, hS, gS⟩ := (isGoodAtCenter_congr hc (fun R h => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_boundaryIdeal_eq_of_isModelCenter L Fm hR h)).1 hg
  have dSz := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.dominates_of_isModelCenter_of_hasCenter L ((hc S).2 hS) hz hcz
  obtain ⟨R'', h'', dz⟩ := exists_dominates_of_mem_normalizedBlowup hcn.1
  have hlz := isLocalSubalgebra_of_mem_isNormalVariety L.base L.var C.var hz
  have hlS := L.valuation_point.cen_loc hS.2
  have hZS := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.monomials_subset_of_dominates L h'' hlz hlS dz dSz
  obtain ⟨η, hηt, R', hcR', -, -, hR'eq, hm, hnorm⟩ :=
    Cc.ballPt B.K B.j B.F σ' B.pp hσ'.1 u tB S hS gS r hr0 hr1.le
  rw [hR'eq hr1] at hcR'
  have hηz : η.HasCenter z := hasCenter_of_dominates hcR'.2 dSz
  have hηC : η ∈ C.tube C.X := by rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.tube_eq_frame_tube Fm hR]; exact ⟨hηt.1, hηt.2.1, z, hz, hηz⟩
  obtain ⟨w', hw'V, hwall'⟩ := (rt.2.2.1 η).1 hηC
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (rt.2.2.1 u).1 hu
  obtain rfl := isRestriction_unique hwall₀.2.2.1 hw
  have hnumA := hR.rad.num w' hw'V (η.v T) (η.nonneg T) hwall'.2.2.2
  obtain ⟨-, -, -, -, -, hbs0, -, hmonoA, -, -⟩ :=
    (Cc.num A.K A.j A.F s H st.1.1 st.2.1.1 w' hwall'.2.1).2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isGoodAtCenter_of_mem_tube hR hw'V)
  have hT : η.v T = u.v T := hm T (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.mem_monomials_of_dominates L Fm hR.set.cube h'' hlS (dominates_trans dSz dz))
  have e_a := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.idealNorm_eq_of_hasCenter_eq Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1 st.2.2.1 pa
  have e_b := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.idealNorm_eq_of_hasCenter_eq Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1 st.2.2.2.1 pb
  have e_abc := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.idealNorm_eq_of_hasCenter_eq Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_mulIdeal_mulIdeal Cc st.2.2.1 st.2.2.2.1 st.2.2.2.2) pabc
  have stbc := ((Cc.see.st A).2.2 _ _ st.2.2.2.1 st.2.2.2.2).1
  have mul_w : ∀ x : A.Point, (∃ R ∈ A.space, x.HasCenter R) →
      A.idealNorm (mulIdeal a (mulIdeal b c)) x = A.idealNorm a x * (A.idealNorm b x * A.idealNorm c x) := fun x hx => by
    show Desingularization.LogRegularModels.idealNorm A.space _ x = Desingularization.LogRegularModels.idealNorm A.space a x * (Desingularization.LogRegularModels.idealNorm A.space b x * Desingularization.LogRegularModels.idealNorm A.space c x)
    rw [(L.valuation_point.norm_ops A.F.var st.2.2.1.1.1 stbc.1.1 hx).1,
      (L.valuation_point.norm_ops A.F.var st.2.2.2.1.1.1 st.2.2.2.2.1.1 hx).1]
  have h1 := mul_w w' hwall'.2.1.2.2
  have h2 := mul_w w₀ hwall₀.2.1.2.2
  rw [e_abc, e_a, e_b] at h1
  have numw := (Cc.num A.K A.j A.F s a st.1.1 st.2.2.1.1 w₀ hwall₀.2.1).2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isGoodAtCenter_of_mem_tube hR hw₀V)
  have numb := (Cc.num A.K A.j A.F s b st.1.1 st.2.2.2.1.1 w₀ hwall₀.2.1).2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isGoodAtCenter_of_mem_tube hR hw₀V)
  have ec : A.idealNorm c w' = A.idealNorm c w₀ :=
    mul_left_cancel₀ (ne_of_gt numb.2.1) (mul_left_cancel₀ (ne_of_gt numw.2.1) (h1.symm.trans h2))
  calc ballSup B.F σ' (pullAlong i A.space H) r u = Desingularization.LogRegularModels.idealNorm B.space (pullAlong i A.space H) η := ((hnorm _ hJ.1).1).symm
    _ = A.idealNorm H w' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.idealNorm_pullAlong Fm hR.set.cube hηt hwall'.2.2.1 st.2.1.1.1
    _ ≤ ballSup A.F s H (η.v T) w' := by
      show Desingularization.LogRegularModels.idealNorm A.F.X H w' ≤ _
      rw [← hbs0]
      exact hmonoA 0 _ le_rfl (η.nonneg T) hnumA.1
    _ = A.idealNorm c w' * (η.v T) ^ e := hnumA.2.2.2.2.1
    _ = A.idealNorm c w₀ * u.v T ^ e := by rw [ec, hT]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.maxDerivNorm_eq_ballSup_of_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k)
    (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {σ σ' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hσ : c₁.IsStable C.X σ) (hσ' : B.IsStable σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnNormalizedBlowup C σ u R ↔ IsCenterOnNormalizedBlowup B.F σ' u R) (hg : IsLogRegularAtCenterOnBlowup C σ u) :
    ∀ w, IsRestriction i u w → ∀ n < e, maxDerivNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
      maxDerivNorm B.F σ' (pullAlong i A.space H) (e - 1) u = ballSup B.F σ' (pullAlong i A.space H) 1 u := by
  intro w hw n hn hEq
  have tB := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.tube_subset_frame_tube_space Fm hR hu
  have st := hR.rad.st
  have hJ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hR.set.cube st.2.1
  have hlow := Fm.ballDn A B i T N s V C c₀ _ c₁ hR.set hR.app σ hσ u hu hg w hw H st.2.1.1 n
  rw [maxDerivNorm_congr n hc (fun R h => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_boundaryIdeal_eq_of_isModelCenter L Fm hR h) (fun R h => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_pullback_eq_of_isModelCenter L Fm hR h _)] at hlow
  have hg' := (isGoodAtCenter_congr hc (fun R h => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_boundaryIdeal_eq_of_isModelCenter L Fm hR h)).1 hg
  obtain ⟨-, -, hmon, hle, -, -, -, -, hsup, -⟩ :=
    (Cc.num B.K B.j B.F σ' (pullAlong i A.space H) hσ'.1 hJ.1 u tB).2 hg'
  have hup : ballSup B.F σ' (pullAlong i A.space H) 1 u ≤ A.idealNorm c w * u.v T ^ e :=
    hsup _ (fun r hr0 hr1 => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.ballSup_pullAlong_le L Fm Cc h4 hR hσ' hu hc hg hw hr0 hr1)
  have hm : maxDerivNorm B.F σ' (pullAlong i A.space H) n u ≤ maxDerivNorm B.F σ' (pullAlong i A.space H) (e - 1) u := hmon (by omega)
  apply le_antisymm (hle _)
  calc ballSup B.F σ' (pullAlong i A.space H) 1 u ≤ A.idealNorm c w * u.v T ^ e := hup
    _ = maxDerivNorm A.F s H n w * u.v T ^ n := hEq.symm
    _ ≤ maxDerivNorm B.F σ' (pullAlong i A.space H) n u := hlow
    _ ≤ _ := hm

end Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
