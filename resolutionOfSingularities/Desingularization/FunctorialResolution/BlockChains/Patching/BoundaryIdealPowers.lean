import Desingularization.SemistableReduction.Patching.BoundaryIdealPowers
import Desingularization.FunctorialResolution.BlockChains.Patching.GlueIdealsAcrossOverlap
import Desingularization.FunctorialResolution.BlockChains.Patching.LogRefinement
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace IdealNormAtCenter
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.isAdmissibleIdeal_mul_add_pow (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {I J : Desingularization.LogRegularModels.IdealSheaf k K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal F.X (mulIdeal I J) ∧ F.IsAdmissibleIdeal F.X (addIdeal I J) ∧ ∀ n, F.IsAdmissibleIdeal F.X (powIdeal I n) := by
  obtain ⟨a, b, c, -, -⟩ := L.model.qops (L.model.self F).1 (isOpenSubspace_of_subset F.inv subset_rfl) hI hJ
  exact ⟨a, b, c⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.idealNorm_mul_add_pow (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {I J : Desingularization.LogRegularModels.IdealSheaf k K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) {w} (hw : w ∈ F.tube F.X) :
    Desingularization.LogRegularModels.idealNorm F.X (mulIdeal I J) w = Desingularization.LogRegularModels.idealNorm F.X I w * Desingularization.LogRegularModels.idealNorm F.X J w ∧
    Desingularization.LogRegularModels.idealNorm F.X (addIdeal I J) w = max (Desingularization.LogRegularModels.idealNorm F.X I w) (Desingularization.LogRegularModels.idealNorm F.X J w) ∧
    (∀ n, Desingularization.LogRegularModels.idealNorm F.X (powIdeal I n) w = Desingularization.LogRegularModels.idealNorm F.X I w ^ n) ∧ 0 ≤ Desingularization.LogRegularModels.idealNorm F.X I w := by
  obtain ⟨a, b, c, -, d, -⟩ := L.valuation_point.norm_ops F.var hI.1 hJ.1 hw.2.2
  exact ⟨a, b, c, d⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.idealNorm_one (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {w} (hw : w ∈ F.tube F.X) : Desingularization.LogRegularModels.idealNorm F.X (fun R => (R : Set K)) w = 1 := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  have hq : F.IsAdmissibleIdeal F.X (fun R => (R : Set K)) := isAdmissibleIdeal_top
  exact ((L.valuation_point.norm_ops F.var hq.1 hq.1 hw.2.2).2.2.2.2.2.2 R hR c).2 (show (1 : K) ∈ (R : Set K) from R.one_mem)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.isPrincipalAtCenter_self (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w} (hg : IsLogRegularAtCenterOnBlowup F s w) : IsPrincipalAtCenterOnBlowup F s s w :=
  let ⟨R, hc, _⟩ := hg; ⟨R, hc, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.MonomialPrincipalization.isPrincipalAt_of_mem_normalizedBlowup L.resolutionHypotheses_of_logRegularChartProperties hs hc.1⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.isPrincipalAtCenter_boundaryIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hπ : IsPrincipalUniformizer F) {s : Desingularization.LogRegularModels.IdealSheaf k K} {w} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenterOnBlowup F s w) :
    IsPrincipalAtCenterOnBlowup F s F.π w := by
  obtain ⟨R, hc, _⟩ := hg
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties hw
  exact ⟨R, hc, MonomialPrincipalization.isPrincipalAt_of_isPrincipalSubmodule C hc.2 (C.le_of_isCenterInBlowup (I := s) hc) (C.isPrincipalSubmodule_span_boundaryIdeal hπ (C.le_of_isCenterInBlowup (I := s) hc))⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.one_eq_powIdeal_zero (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : A.unitIdeal = powIdeal A.F.π 0 := by
  funext R; ext x
  show x ∈ (R : Set A.K) ↔ x ∈ ((Submodule.span R (A.F.π R) ^ 0 : Submodule R A.K) : Set A.K)
  rw [pow_zero]
  show x ∈ R ↔ x ∈ (1 : Submodule R A.K)
  rw [Submodule.mem_one]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, e⟩ => by rw [← e]; exact y.2⟩

end IdealNormAtCenter

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.modelBoundsTaylorNorm_mul_add_pow (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (D : TaylorNormNumericalProperties k) (Cn : CenterPrincipalityOpennessProperties k) (Bp : GaussPointOfBallExists k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood k) :
    ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) s a b, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space a → A.F.IsAdmissibleIdeal A.space b → ∀ w ∈ A.F.tube A.space,
    (A.ModelBoundsTaylorNorm s (mulIdeal a b) w ↔ A.ModelBoundsTaylorNorm s a w ∧ A.ModelBoundsTaylorNorm s b w) ∧ (A.ModelBoundsTaylorNorm s a w → A.ModelBoundsTaylorNorm s b w → A.ModelBoundsTaylorNorm s (addIdeal a b) w) ∧
    (∀ n, 0 < n → (A.ModelBoundsTaylorNorm s (powIdeal a n) w ↔ A.ModelBoundsTaylorNorm s a w)) ∧ (A.ModelBoundsTaylorNorm s A.unitIdeal w ↔ IsLogRegularAtCenterOnBlowup A.F s w) ∧ (A.ModelBoundsTaylorNorm s a w → IsLogRegularAtCenterOnBlowup A.F s w) ∧
    (IsLogRegularAtCenterOnBlowup A.F s w → A.ModelBoundsTaylorNorm s s w ∧ A.ModelBoundsTaylorNorm s A.F.π w) := by
  intro A s a b hs ha hb w hw
  have sg : ∀ J, A.F.IsAdmissibleIdeal A.space J → A.ModelBoundsTaylorNorm s J w → IsLogRegularAtCenterOnBlowup A.F s w := fun J hJ h => ((D _ _ _ s J hs hJ w hw).1.1 h).1
  have q := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.isAdmissibleIdeal_mul_add_pow L ha hb
  have q1 : A.F.IsAdmissibleIdeal A.space A.unitIdeal := isAdmissibleIdeal_top
  have last : IsLogRegularAtCenterOnBlowup A.F s w → A.ModelBoundsTaylorNorm s s w ∧ A.ModelBoundsTaylorNorm s A.F.π w := fun hg =>
    ⟨Cn.pr_see A.pp hs hs hw hg (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.isPrincipalAtCenter_self L hs hg),
     Cn.pr_see A.pp hs (L.model.self A.F).2 hw hg (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.isPrincipalAtCenter_boundaryIdeal L A.pp hw hg)⟩
  by_cases hg : IsLogRegularAtCenterOnBlowup A.F s w
  · obtain ⟨η, hη, hk⟩ := IdealNormAtCenter.exists_tube_modelBoundsTaylorNorm_iff_idealNorm_eq D Bp A.pp hs hw hg
    have na := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.idealNorm_mul_add_pow L ha hb hη
    have na' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.idealNorm_mul_add_pow L ha hb hw
    refine ⟨?_, ?_, ?_, ⟨fun _ => hg, fun _ => ?_⟩, sg a ha, last⟩
    · refine (hk _ q.1).1.trans ?_
      rw [na.1, na'.1]
      exact (IdealNormAtCenter.mul_eq_mul_iff_of_le (hk a ha).2.2 (hk b hb).2.2 (hk a ha).2.1 (hk b hb).2.1).trans
        (and_congr (hk a ha).1.symm (hk b hb).1.symm)
    · intro h h'
      refine (hk _ q.2.1).1.2 ?_
      rw [na.2.1, na'.2.1, (hk a ha).1.1 h, (hk b hb).1.1 h']
    · intro n hn
      refine (hk _ (q.2.2 n)).1.trans ?_
      rw [na.2.2.1, na'.2.2.1]
      exact (pow_left_inj₀ na.2.2.2 na'.2.2.2 hn.ne').trans (hk a ha).1.symm
    · exact (hk _ q1).1.2 (by rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.idealNorm_one L hη, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.idealNorm_one L hw])
  · exact ⟨⟨fun h => absurd (sg _ q.1 h) hg, fun h => absurd (sg _ ha h.1) hg⟩,
      fun h => absurd (sg _ ha h) hg, fun n _ => ⟨fun h => absurd (sg _ (q.2.2 n) h) hg, fun h => absurd (sg _ ha h) hg⟩,
      ⟨fun h => absurd (sg _ q1 h) hg, fun h => absurd h hg⟩, sg a ha, last⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.exists_modelBoundsTaylorNorm_iff_idealNorm_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (D : TaylorNormNumericalProperties k) (Cn : CenterPrincipalityOpennessProperties k) (Bp : GaussPointOfBallExists k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood k) :
    ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) s, A.F.IsAdmissibleIdeal A.space s → ∀ w ∈ A.F.link, IsLogRegularAtCenterOnBlowup A.F s w → ∃ η ∈ A.F.link, ∀ J, A.F.IsAdmissibleIdeal A.space J →
    (A.ModelBoundsTaylorNorm s J w ↔ A.idealNorm J η = A.idealNorm J w) := by
  intro A s hs w hw hg
  obtain ⟨η, hη, hk⟩ := IdealNormAtCenter.exists_tube_modelBoundsTaylorNorm_iff_idealNorm_eq D Bp A.pp hs hw.1 hg
  have hπq := (L.model.self A.F).2
  have hsee := Cn.pr_see A.pp hs hπq hw.1 hg (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.isPrincipalAtCenter_boundaryIdeal L A.pp hw.1 hg)
  refine ⟨η, ⟨hη, ?_⟩, fun J hJ => (hk J hJ).1⟩
  rw [(hk _ hπq).1.1 hsee]; exact hw.2

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isStable_one_boundaryIdeal_mul_add_pow (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (D : TaylorNormNumericalProperties k) (Cn : CenterPrincipalityOpennessProperties k) (Bp : GaussPointOfBallExists k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood k) :
    ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k), A.IsStable A.unitIdeal ∧ A.IsStable A.F.π ∧ ∀ a b, A.IsStable a → A.IsStable b → A.IsStable (mulIdeal a b) ∧ A.IsStable (addIdeal a b) ∧
    ∀ n, A.IsStable (powIdeal a n) := by
  intro A
  have so := L.resolutionHypotheses_of_logRegularChartProperties.so A.K A.j A.F A.c
  refine ⟨?_, so.1, fun a b ha hb => ⟨(so.2 a b ha hb).2.1, (so.2 a b ha hb).1, (so.2 a b ha hb).2.2⟩⟩
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IdealNormAtCenter.one_eq_powIdeal_zero]; exact (so.2 _ _ so.1 so.1).2.2 0

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.modelBoundsTaylorNorm_pullback_iff_of_restriction (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (D : TaylorNormNumericalProperties k) (Cn : CenterPrincipalityOpennessProperties k) (Bp : GaussPointOfBallExists k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood k)
    (hq : ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N →
      ∀ J, A.F.IsAdmissibleIdeal A.space J → B.F.IsAdmissibleIdeal B.space (pullAlong i A.space J)) :
    ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N →
    ∀ s J, A.F.IsAdmissibleIdeal A.space s → A.F.IsAdmissibleIdeal A.space J → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenterOnBlowup A.F s w →
    (B.ModelBoundsTaylorNorm (pullAlong i A.space s) (pullAlong i A.space J) u ↔ A.ModelBoundsTaylorNorm s J w) := by
  intro A B i ι _ v N hc s J hs hJ u hu w hr hg
  obtain ⟨-, -, -, -, -, -, hfac, -, -⟩ := h1 A B i ι v N hc
  obtain ⟨w', hw', hr', -, hnm, -⟩ := hfac u hu
  obtain rfl : w' = w := IdealNormAtCenter.restriction_unique hr' hr
  obtain ⟨hgB, hDB⟩ := h2 A B i ι v N hc s hs u hu w' hr hg
  have hBs : ballSup B.F (pullAlong i A.space s) (pullAlong i A.space J) 1 u = ballSup A.F s J 1 w' := (hDB J hJ).2 1 zero_le_one le_rfl
  have hn : Desingularization.LogRegularModels.idealNorm B.F.X (pullAlong i A.space J) u = Desingularization.LogRegularModels.idealNorm A.F.X J w' := hnm J hJ.1
  refine (D _ _ _ _ _ (hq A B i ι v N hc s hs) (hq A B i ι v N hc J hJ) u hu).1.trans
    (Iff.trans ?_ (D _ _ _ _ _ hs hJ w' hw').1.symm)
  rw [hBs, hn]
  exact ⟨fun h => ⟨hg, h.2⟩, fun h => ⟨hgB, h.2⟩⟩
end Desingularization.SemistableReduction.Cubes
