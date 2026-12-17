import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CommonCenterRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.UniformizerPowerIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace IdealNorm
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem isAdmissibleIdeal_idealMul_idealAdd_idealPow (L : AlgebraicLemmas vk) {I J : IdealSheaf vk K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal F.X (idealMul I J) ∧ F.IsAdmissibleIdeal F.X (idealAdd I J) ∧ ∀ n, F.IsAdmissibleIdeal F.X (idealPow I n) := by
  obtain ⟨a, b, c, -, -⟩ := L.model.qops (L.model.self F).1 (isOpenSubspace_of_subset F.inv subset_rfl) hI hJ
  exact ⟨a, b, c⟩

theorem idealNorm_idealMul_idealAdd_idealPow (L : AlgebraicLemmas vk) {I J : IdealSheaf vk K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) {w} (hw : w ∈ F.tube F.X) :
    idealNorm F.X (idealMul I J) w = idealNorm F.X I w * idealNorm F.X J w ∧
    idealNorm F.X (idealAdd I J) w = max (idealNorm F.X I w) (idealNorm F.X J w) ∧
    (∀ n, idealNorm F.X (idealPow I n) w = idealNorm F.X I w ^ n) ∧ 0 ≤ idealNorm F.X I w := by
  obtain ⟨a, b, c, -, d, -⟩ := L.valuation_point.norm_ops F.var hI.1 hJ.1 hw.2.2
  exact ⟨a, b, c, d⟩

theorem idealNorm_unitIdeal_eq_one (L : AlgebraicLemmas vk) {w} (hw : w ∈ F.tube F.X) : idealNorm F.X (fun R => (R : Set K)) w = 1 := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  have hq : F.IsAdmissibleIdeal F.X (fun R => (R : Set K)) := isAdmissibleIdeal_top
  exact ((L.valuation_point.norm_ops F.var hq.1 hq.1 hw.2.2).2.2.2.2.2.2 R hR c).2 (show (1 : K) ∈ (R : Set K) from R.one_mem)

theorem mul_eq_mul_iff_eq_and_eq_of_le {x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : x ≤ x') (h2 : y ≤ y') :
    x' * y' = x * y ↔ x' = x ∧ y' = y := by
  constructor
  · intro h
    by_contra hne
    have : x * y < x' * y' := by
      rcases not_and_or.1 hne with h' | h'
      · exact mul_lt_mul (lt_of_le_of_ne h1 (Ne.symm h')) h2 hy (hx.le.trans h1)
      · exact mul_lt_mul' h1 (lt_of_le_of_ne h2 (Ne.symm h')) hy.le (hx.trans_le h1)
    linarith
  · rintro ⟨rfl, rfl⟩; rfl

theorem exists_gaussPoint_modelBoundsIdealAt_iff_idealNorm_eq (D : LogOrderNumericalProperties vk) (Bp : ExistsGaussPointOfBall vk) (hπ : BoundaryIdealIsPrincipal F) {s : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s)
    {w} (hw : w ∈ F.tube F.X) (hg : HasLogCoordinatesAtCenter F s w) : ∃ η ∈ F.tube F.X, ∀ J, F.IsAdmissibleIdeal F.X J →
    (ModelBoundsIdealAt F s J w ↔ idealNorm F.X J η = idealNorm F.X J w) ∧ idealNorm F.X J w ≤ idealNorm F.X J η ∧ 0 < idealNorm F.X J w := by
  obtain ⟨R, hc, hgood⟩ := hg
  obtain ⟨η, hη, -, -, -, -, -, -, hb⟩ := Bp K j F s hπ hs w hw R hc hgood 1 zero_le_one le_rfl
  refine ⟨η, hη, fun J hJ => ?_⟩
  obtain ⟨hiff, hgd⟩ := D K j F s J hs hJ w hw
  obtain ⟨h0, hpos, -, hle, -⟩ := hgd ⟨R, hc, hgood⟩
  have e := (hb J hJ).1
  have h1 : idealNorm F.X J w ≤ idealNorm F.X J η := by rw [e, ← h0]; exact hle 0
  refine ⟨⟨fun h => le_antisymm ?_ h1, fun h => hiff.2 ⟨⟨R, hc, hgood⟩, ?_⟩⟩, h1, hpos⟩
  · rw [e]; exact (hiff.1 h).2
  · rw [← e, h]

theorem isPrincipalAtCenter_self (L : AlgebraicLemmas vk) {s : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) {w} (hg : HasLogCoordinatesAtCenter F s w) : IsPrincipalAtCenter F s s w :=
  let ⟨R, hc, _⟩ := hg; ⟨R, hc, MonomialSubmodule.isPrincipalAt_of_mem_normalizedBlowup L.standing_hypotheses hs hc.1⟩

theorem isPrincipalAtCenter_boundaryIdeal (L : AlgebraicLemmas vk) (hπ : BoundaryIdealIsPrincipal F) {s : IdealSheaf vk K} {w} (hw : w ∈ F.tube F.X) (hg : HasLogCoordinatesAtCenter F s w) :
    IsPrincipalAtCenter F s F.π w := by
  obtain ⟨R, hc, _⟩ := hg
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn L.standing_hypotheses hw
  exact ⟨R, hc, MonomialSubmodule.isPrincipalAt_of_isPrincipalSubmodule C hc.2 (C.le_of_center (I := s) hc) (C.isPrincipalSubmodule_boundaryIdeal hπ (C.le_of_center (I := s) hc))⟩

theorem unitIdeal_eq_idealPow_boundaryIdeal_zero (A : LocalizedFrame vk) : A.unitIdeal = idealPow A.F.π 0 := by
  funext R; ext x
  show x ∈ (R : Set A.K) ↔ x ∈ ((Submodule.span R (A.F.π R) ^ 0 : Submodule R A.K) : Set A.K)
  rw [pow_zero]
  show x ∈ R ↔ x ∈ (1 : Submodule R A.K)
  rw [Submodule.mem_one]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, e⟩ => by rw [← e]; exact y.2⟩

theorem isRestriction_unique {K' : Type u} [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {u : SeminormPoint vk K'} {w w' : SeminormPoint vk K}
    (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  rcases w with ⟨R, v, _, _, _, _, _, _, _⟩
  rcases w' with ⟨R', v', _, _, _, _, _, _, _⟩
  obtain ⟨e1, e2⟩ := h
  obtain ⟨e1', e2'⟩ := h'
  have ev : v = v' := funext fun f => (e2 f).trans (e2' f).symm
  have eR : R = R' := e1.trans e1'.symm
  subst ev eR; rfl
end IdealNorm

theorem boundsIdealAt_idealMul_idealAdd_idealPow (L : AlgebraicLemmas vk) (D : LogOrderNumericalProperties vk) (Cn : CenterProperties vk) (Bp : ExistsGaussPointOfBall vk) (h1 : CubeProperties vk) (h2 : CubeHasLogCoordinates vk) :
    ∀ (A : LocalizedFrame vk) s a b, A.F.IsAdmissibleIdeal A.variety s → A.F.IsAdmissibleIdeal A.variety a → A.F.IsAdmissibleIdeal A.variety b → ∀ w ∈ A.F.tube A.variety,
    (A.BoundsIdealAt s (idealMul a b) w ↔ A.BoundsIdealAt s a w ∧ A.BoundsIdealAt s b w) ∧ (A.BoundsIdealAt s a w → A.BoundsIdealAt s b w → A.BoundsIdealAt s (idealAdd a b) w) ∧
    (∀ n, 0 < n → (A.BoundsIdealAt s (idealPow a n) w ↔ A.BoundsIdealAt s a w)) ∧ (A.BoundsIdealAt s A.unitIdeal w ↔ HasLogCoordinatesAtCenter A.F s w) ∧ (A.BoundsIdealAt s a w → HasLogCoordinatesAtCenter A.F s w) ∧
    (HasLogCoordinatesAtCenter A.F s w → A.BoundsIdealAt s s w ∧ A.BoundsIdealAt s A.F.π w) := by
  intro A s a b hs ha hb w hw
  have sg : ∀ J, A.F.IsAdmissibleIdeal A.variety J → A.BoundsIdealAt s J w → HasLogCoordinatesAtCenter A.F s w := fun J hJ h => ((D _ _ _ s J hs hJ w hw).1.1 h).1
  have q := IdealNorm.isAdmissibleIdeal_idealMul_idealAdd_idealPow L ha hb
  have q1 : A.F.IsAdmissibleIdeal A.variety A.unitIdeal := isAdmissibleIdeal_top
  have last : HasLogCoordinatesAtCenter A.F s w → A.BoundsIdealAt s s w ∧ A.BoundsIdealAt s A.F.π w := fun hg =>
    ⟨Cn.pr_see A.pp hs hs hw hg (IdealNorm.isPrincipalAtCenter_self L hs hg),
     Cn.pr_see A.pp hs (L.model.self A.F).2 hw hg (IdealNorm.isPrincipalAtCenter_boundaryIdeal L A.pp hw hg)⟩
  by_cases hg : HasLogCoordinatesAtCenter A.F s w
  · obtain ⟨η, hη, hk⟩ := IdealNorm.exists_gaussPoint_modelBoundsIdealAt_iff_idealNorm_eq D Bp A.pp hs hw hg
    have na := IdealNorm.idealNorm_idealMul_idealAdd_idealPow L ha hb hη
    have na' := IdealNorm.idealNorm_idealMul_idealAdd_idealPow L ha hb hw
    refine ⟨?_, ?_, ?_, ⟨fun _ => hg, fun _ => ?_⟩, sg a ha, last⟩
    · refine (hk _ q.1).1.trans ?_
      rw [na.1, na'.1]
      exact (IdealNorm.mul_eq_mul_iff_eq_and_eq_of_le (hk a ha).2.2 (hk b hb).2.2 (hk a ha).2.1 (hk b hb).2.1).trans
        (and_congr (hk a ha).1.symm (hk b hb).1.symm)
    · intro h h'
      refine (hk _ q.2.1).1.2 ?_
      rw [na.2.1, na'.2.1, (hk a ha).1.1 h, (hk b hb).1.1 h']
    · intro n hn
      refine (hk _ (q.2.2 n)).1.trans ?_
      rw [na.2.2.1, na'.2.2.1]
      exact (pow_left_inj₀ na.2.2.2 na'.2.2.2 hn.ne').trans (hk a ha).1.symm
    · exact (hk _ q1).1.2 (by rw [IdealNorm.idealNorm_unitIdeal_eq_one L hη, IdealNorm.idealNorm_unitIdeal_eq_one L hw])
  · exact ⟨⟨fun h => absurd (sg _ q.1 h) hg, fun h => absurd (sg _ ha h.1) hg⟩,
      fun h => absurd (sg _ ha h) hg, fun n _ => ⟨fun h => absurd (sg _ (q.2.2 n) h) hg, fun h => absurd (sg _ ha h) hg⟩,
      ⟨fun h => absurd (sg _ q1 h) hg, fun h => absurd h hg⟩, sg a ha, last⟩

theorem exists_normalizedTube_boundsIdealAt_iff_idealNorm_eq (L : AlgebraicLemmas vk) (D : LogOrderNumericalProperties vk) (Cn : CenterProperties vk) (Bp : ExistsGaussPointOfBall vk) (h1 : CubeProperties vk) (h2 : CubeHasLogCoordinates vk) :
    ∀ (A : LocalizedFrame vk) s, A.F.IsAdmissibleIdeal A.variety s → ∀ w ∈ A.F.normalizedTube, HasLogCoordinatesAtCenter A.F s w → ∃ η ∈ A.F.normalizedTube, ∀ J, A.F.IsAdmissibleIdeal A.variety J →
    (A.BoundsIdealAt s J w ↔ A.idealNorm J η = A.idealNorm J w) := by
  intro A s hs w hw hg
  obtain ⟨η, hη, hk⟩ := IdealNorm.exists_gaussPoint_modelBoundsIdealAt_iff_idealNorm_eq D Bp A.pp hs hw.1 hg
  have hπq := (L.model.self A.F).2
  have hsee := Cn.pr_see A.pp hs hπq hw.1 hg (IdealNorm.isPrincipalAtCenter_boundaryIdeal L A.pp hw.1 hg)
  refine ⟨η, ⟨hη, ?_⟩, fun J hJ => (hk J hJ).1⟩
  rw [(hk _ hπq).1.1 hsee]; exact hw.2

theorem isStableIdeal_unitIdeal_boundaryIdeal_mul_add_pow (L : AlgebraicLemmas vk) (D : LogOrderNumericalProperties vk) (Cn : CenterProperties vk) (Bp : ExistsGaussPointOfBall vk) (h1 : CubeProperties vk) (h2 : CubeHasLogCoordinates vk) :
    ∀ (A : LocalizedFrame vk), A.IsStableIdeal A.unitIdeal ∧ A.IsStableIdeal A.F.π ∧ ∀ a b, A.IsStableIdeal a → A.IsStableIdeal b → A.IsStableIdeal (idealMul a b) ∧ A.IsStableIdeal (idealAdd a b) ∧
    ∀ n, A.IsStableIdeal (idealPow a n) := by
  intro A
  have so := L.standing_hypotheses.so A.K A.j A.F A.c
  refine ⟨?_, so.1, fun a b ha hb => ⟨(so.2 a b ha hb).2.1, (so.2 a b ha hb).1, (so.2 a b ha hb).2.2⟩⟩
  rw [IdealNorm.unitIdeal_eq_idealPow_boundaryIdeal_zero]; exact (so.2 _ _ so.1 so.1).2.2 0

theorem boundsIdealAt_pullbackIdeal_iff_of_isCube (L : AlgebraicLemmas vk) (D : LogOrderNumericalProperties vk) (Cn : CenterProperties vk) (Bp : ExistsGaussPointOfBall vk) (h1 : CubeProperties vk) (h2 : CubeHasLogCoordinates vk)
    (hq : ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
      ∀ J, A.F.IsAdmissibleIdeal A.variety J → B.F.IsAdmissibleIdeal B.variety (pullbackIdeal i A.variety J)) :
    ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ), IsCube A B i v N →
    ∀ s J, A.F.IsAdmissibleIdeal A.variety s → A.F.IsAdmissibleIdeal A.variety J → ∀ u ∈ B.F.tube B.variety, ∀ w, IsRestriction i u w → HasLogCoordinatesAtCenter A.F s w →
    (B.BoundsIdealAt (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) u ↔ A.BoundsIdealAt s J w) := by
  intro A B i ι _ v N hc s J hs hJ u hu w hr hg
  obtain ⟨-, -, -, -, -, -, hfac, -, -⟩ := h1 A B i ι v N hc
  obtain ⟨w', hw', hr', -, hnm, -⟩ := hfac u hu
  obtain rfl : w' = w := IdealNorm.isRestriction_unique hr' hr
  obtain ⟨hgB, hDB⟩ := h2 A B i ι v N hc s hs u hu w' hr hg
  have hBs : supNormOnBall B.F (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) 1 u = supNormOnBall A.F s J 1 w' := (hDB J hJ).2 1 zero_le_one le_rfl
  have hn : idealNorm B.F.X (pullbackIdeal i A.variety J) u = idealNorm A.F.X J w' := hnm J hJ.1
  refine (D _ _ _ _ _ (hq A B i ι v N hc s hs) (hq A B i ι v N hc J hJ) u hu).1.trans
    (Iff.trans ?_ (D _ _ _ _ _ hs hJ w' hw').1.symm)
  rw [hBs, hn]
  exact ⟨fun h => ⟨hg, h.2⟩, fun h => ⟨hgB, h.2⟩⟩
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
