import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.IdealNorm
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_oneIdeal (H : LocalResolutionHypotheses k) (A : LocalizedFrame k) : A.IsStable A.oneIdeal := by
  have so := H.so A.K A.j A.F A.c
  have := (so.2 _ _ so.1 so.1).2.2 0
  rwa [powIdeal_zero] at this

theorem pullback_self (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) {R} (hR : R ∈ A.space) :
    pullback A.space J R = J R := hI.pull_self A.F.var hJ hR

theorem isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal (hI : IdealSheafProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) : IsCosupportedIn A.space J A.F.π := by
  intro R hR
  rw [← pullback_self hI A A.F.idl hR]
  exact hJ.2.2 R hR

theorem isCoherentIdeal_oneIdeal (A : LocalizedFrame k) : IsCoherentIdeal A.space A.oneIdeal := isAdmissibleIdeal_top.1

theorem exp_neg_one_pos_and_lt_half : 0 < Real.exp (-1) ∧ Real.exp (-1) < 1 / 2 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) (by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))])

theorem idealNorm_oneIdeal_le_one (hPt : ValuativePointProperties k) (A : LocalizedFrame k) {w : A.Point} (hw : ∃ R ∈ A.space, w.HasCenterOn R) : idealNorm A.space A.oneIdeal w ≤ 1 :=
  (hPt.norm_ops A.F.var (isCoherentIdeal_oneIdeal A) (isCoherentIdeal_oneIdeal A) hw).2.2.2.2.2.1

theorem one_not_mem_of_idealNorm_lt_one (hPt : ValuativePointProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J) {w : A.Point} {R} (hR : R ∈ A.space)
    (c : w.HasCenterOn R) (h : idealNorm A.space J w < 1) : (1 : A.K) ∉ J R := fun h1 =>
  (ne_of_lt h) ((hPt.norm_ops A.F.var hJ hJ ⟨R, hR, c⟩).2.2.2.2.2.2 R hR c |>.2 h1)

theorem exists_isStable_isDominatedAt_of_isStablePrincipal (H : LocalResolutionHypotheses k) (hS : MonomializationCalculus k) (hPt : ValuativePointProperties k) (hI : IdealSheafProperties k) (A : LocalizedFrame k) (J σ : IdealSheaf k A.K) (hE : A.HasRelativeResolution)
    (hJ : A.IsStable J) (hσ : IsStablePrincipal A σ) (hg : ∀ R ∈ A.space, (1 : A.K) ∉ σ R → IsLogRegular A.F.π R ∧ IsPrincipalAt J R) :
    ∃ I, A.IsStable I ∧ (∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I J w) ∧
      ∀ w ∈ A.F.normalizedTube, idealNorm A.space σ w ≤ Real.exp (-1) * idealNorm A.space A.oneIdeal w → IsEventuallyOnNormalizedTube A.F (A.IsEquivalentAt I A.oneIdeal) w := by
  have h1 := isStable_oneIdeal H A
  obtain ⟨I, hIst, hsee, heq⟩ := hE J σ A.oneIdeal A.oneIdeal (Real.exp (-1)) (1 / 2) hJ hσ.1 h1 h1 exp_neg_one_pos_and_lt_half.1
    exp_neg_one_pos_and_lt_half.2 (by
      intro w hw hle
      refine ⟨{w' | idealNorm A.space σ w' < 1},
        @Continuous.isOpen_preimage _ _ A.F.normTopology _ _ (continuous_idealNorm_of_isCosupportedIn A.F hσ.1.1.1 (isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hI A hσ.1.1)) _ isOpen_Iio, ?_, ?_⟩
      · show idealNorm A.space σ w < 1
        have := idealNorm_oneIdeal_le_one hPt A hw.1.2.2
        linarith
      · rintro w' ⟨hlt, hw'⟩
        obtain ⟨R, hR, c⟩ := hw'.1.2.2
        obtain ⟨gR, pJ⟩ := hg R hR (one_not_mem_of_idealNorm_lt_one hPt A hσ.1.1.1 hR c hlt)
        have S := fun I' J' (a : A.IsStable I') (b : A.IsStable J') => hS A w' hw' A.oneIdeal I' J' h1 a b
        have hn : normalizedBlowup A.space A.oneIdeal = A.space := (S A.oneIdeal A.oneIdeal h1 h1).2.2.2.2.2.2.2
        have cn : IsCenterOnBlowup A.F A.oneIdeal w' R := ⟨hn ▸ hR, c⟩
        have gd : IsLogRegular A.boundaryIdeal R := (isLogRegular_congr (pullback_self hI A A.F.idl hR)).2 gR
        have see : ∀ J', A.IsStable J' → IsPrincipalAt J' R → A.IsDominatedAt A.oneIdeal J' w' := fun J' hJ' p =>
          (S A.oneIdeal J' h1 hJ').2.2.2.1 R cn gd (by rw [IsPrincipalAt, pullback_self hI A hJ'.1.1 hR]; exact p)
        refine ⟨see J hJ pJ, see σ hσ.1 (hσ.2 R hR), see A.oneIdeal h1 ⟨1, (spanIn_one R).symm⟩⟩)
  exact ⟨I, hIst, hsee, fun w hw h => heq w hw h⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
