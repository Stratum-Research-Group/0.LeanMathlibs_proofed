import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullFrameHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PointwiseRelativeSeeing
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.GluedFrameLogBounds
universe u
namespace Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing

theorem stableIdealExtendsToCube (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) :
    Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.StableIdealExtendsToCube k := by
  intro e s δ D A M M₀ N₁ C i lam sl F' c' c'' hpp ⟨hne, hsl, hl, _, hlref⟩ I' hI'
  obtain ⟨sl₁, c₁, Nf, hsl₁, hl₁, -, -, -, hM, -⟩ := hne.loc
  have hI₁ : c₁.IsStableIdeal F'.X I' :=
    ⟨hI'.1, fun m hm => hI'.2 m (by rw [hM]; exact List.mem_append_left _ hm)⟩
  obtain ⟨-, lf2, lf3, lf4, -, lf6, lf7⟩ := Fm.localizationProperties C sl₁ F' c₁ hl₁
  obtain ⟨Ξ, d, hΞ, hext⟩ := lf7 I' hI₁
  let B : LocalizedFrame k := ⟨C.K, C.j, F', c₁, hpp⟩
  have cf := Fm.cubeProperties A C i Unit (fun _ => lam) (fun _ => N₁) hne.cube
  have sA := Cc.see.st A
  have sC := Cc.see.st C
  have stπ : ∀ q, A.IsStable (powIdeal A.F.π q) := fun q => (sA.2.2 _ _ sA.2.1 sA.2.1).2.2 q
  refine ⟨Ξ, hΞ, fun u hu w hw => ?_⟩
  have huT : u ∈ F'.tube F'.X := (lf3 ▸ hu).2
  have huL : u ∈ C.F.normalizedTube := (lf3 ▸ hu).1
  have huC : u ∈ C.F.tube C.space := huL.1
  have seeOne : ∀ t, C.IsStable t → IsLogRegularAtCenter C.F t u → C.IsDominatedAt t (pullbackIdeal i A.space A.oneIdeal) u := fun t ht gd => by
    refine isDominatedAt_of_idealNorm_eq L Cc (⟨t, ht⟩ : StableIdeal C) sC.1.1 (cf.2.2.2.1 _ sA.1).1 (fun z => ?_) (NormalizedTube.mk u huL)
      ((Cc.see.ops C t t t ht.1 ht.1 ht.1 u huC).2.2.2.1.2 gd)
    obtain ⟨w', hw', -, -, hn, -⟩ := cf.2.2.2.2.2.2.1 z.1 z.2.1
    rw [hn _ sA.1.1.1, idealNorm_oneIdeal L z.2.1 sC.1.1.1, idealNorm_oneIdeal L hw' sA.1.1.1]
  have seeπ : ∀ q, IsLogRegularAtCenter C.F Ξ u → C.IsDominatedAt Ξ (pullbackIdeal i A.space (powIdeal A.F.π q)) u := fun q gd => by
    have h1 : C.IsDominatedAt Ξ (powIdeal C.F.π (q + 1)) u :=
      ((Cc.see.ops C Ξ _ _ hΞ.1 sC.2.1.1 sC.2.1.1 u huC).2.2.1 _ q.succ_pos).2
        ((Cc.see.ops C Ξ _ _ hΞ.1 hΞ.1 hΞ.1 u huC).2.2.2.2.2 gd).2
    have stC : ∀ n, C.IsStable (powIdeal C.F.π n) := fun n => (sC.2.2 _ _ sC.2.1 sC.2.1).2.2 n
    have h2 : C.IsDominatedAt Ξ (mulIdeal (powIdeal C.F.π q) C.F.π) u := by
      refine isDominatedAt_of_idealNorm_eq L Cc (⟨Ξ, hΞ⟩ : StableIdeal C) (stC _).1 (sC.2.2 _ _ (stC q) sC.2.1).1.1
        (fun z => ?_) (NormalizedTube.mk u huL) h1
      rw [idealNorm_mulIdeal L (stC q).1.1 sC.2.1.1.1 z.2.1, idealNorm_powIdeal L sC.2.1.1.1 z.2.1,
        idealNorm_powIdeal L sC.2.1.1.1 z.2.1, pow_succ]
    refine isDominatedAt_of_idealNorm_eq L Cc (⟨Ξ, hΞ⟩ : StableIdeal C) (stC q).1 (cf.2.2.2.1 _ (stπ q)).1 (fun z => ?_)
      (NormalizedTube.mk u huL) ((Cc.see.ops C Ξ _ _ hΞ.1 (stC q).1 sC.2.1.1 u huC).1.1 h2).1
    obtain ⟨w', hw', -, hπ, hn, -⟩ := cf.2.2.2.2.2.2.1 z.1 z.2.1
    rw [hn _ (stπ q).1.1, idealNorm_powIdeal L sC.2.1.1.1 z.2.1, idealNorm_powIdeal L sA.2.1.1.1 hw', hπ]
  refine ⟨fun X hX hs => ?_, fun gdA peq => ?_⟩
  · have qX := (cf.2.2.2.1 X hX).1
    have h1 : C.IsDominatedAt Ξ (pullbackIdeal i A.space X) u := (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L Fm.localizationProperties hl₁ huT (hext u huT).2 qX).1 hs
    have gd := (Cc.see.ops C Ξ _ _ hΞ.1 qX qX u huC).2.2.2.2.1 h1
    exact ⟨h1, seeOne Ξ hΞ gd, fun q => seeπ q gd⟩
  · have gdI : IsLogRegularAtCenter F' I' u :=
      (Cc.see.ops B I' B.oneIdeal B.oneIdeal hI'.1 (isAdmissibleIdeal_top (F := F')) (isAdmissibleIdeal_top (F := F')) u huT).2.2.2.2.1 peq.1
    have gdΞ : IsLogRegularAtCenter C.F Ξ u := by
      obtain ⟨R, cR, gR⟩ := gdI
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id cR.1
      obtain ⟨e1, -⟩ := lf4 R (L.valuation_point.cen_loc cR.2) ⟨R₀, hR₀, hd⟩
      exact ⟨R, ((hext u huT).2 R).1 cR, by unfold IsLogRegular at gR ⊢; rw [e1] at gR; exact gR⟩
    refine ⟨seeOne Ξ hΞ gdΞ, ?_⟩
    have gdB : IsLogRegularAtCenter F' (fun R => (R : Set C.K)) u :=
      (Cc.see.ops B B.oneIdeal I' I' (isAdmissibleIdeal_top (F := F')) hI'.1 hI'.1 u huT).2.2.2.2.1 peq.2
    obtain ⟨z, hz, cz⟩ := huT.2.2
    have huT : u ∈ F'.tube F'.X := (lf3 ▸ hu).2
    have c1 := isCenterOnModel_one_of_hasCenter L (F := F') hz cz
    obtain ⟨z', cz', gz⟩ := gdB
    obtain rfl : z' = z := (Cc.cn.ex (isAdmissibleIdeal_top (F := F')) huT).unique cz' c1
    obtain ⟨e1, -⟩ := lf4 z' (L.valuation_point.cen_loc cz) ⟨z', hz, le_rfl, subset_rfl⟩
    have g : IsLogRegular C.boundaryIdeal z' := by unfold IsLogRegular at gz ⊢; rw [← e1]; exact gz
    have q1 := lf6 sl₁ hsl₁.1
    have qΞ := lf6 Ξ hΞ.1
    have t1 : ModelControlsIdealAt F' (fun R => (R : Set C.K)) (pullback C.space sl₁) u :=
      modelControlsIdealAt_one_of_isPrincipalAt L Cc Fm.localizationProperties hl₁ hpp huT hz cz g hsl₁.1 (isPrincipalAt_pullback_of_mem_normalizedBlowup L hsl₁.1 (hl₁.op.1 hz))
    obtain ⟨η, hη, hg⟩ := Cc.see.gauss B B.oneIdeal (isAdmissibleIdeal_top (F := F')) u hu ⟨z', c1, gz⟩
    have ηT : η ∈ F'.tube F'.X := (lf3 ▸ hη).2
    have n1 : idealNorm F'.X (pullback C.space sl₁) η = idealNorm F'.X (pullback C.space sl₁) u := (hg _ q1.1).1 t1
    have n2 : idealNorm F'.X I' η = idealNorm F'.X I' u := (hg I' hI'.1).1 peq.2
    have t4 : ModelControlsIdealAt F' (fun R => (R : Set C.K)) (pullback C.space Ξ) u := by
      refine (hg _ qΞ.1).2 ?_
      show idealNorm F'.X (pullback C.space Ξ) η = idealNorm F'.X (pullback C.space Ξ) u
      rw [(qΞ.2.2 η ηT).1, (qΞ.2.2 u huT).1, (hext η ηT).1, (hext u huT).1, n2, ← (q1.2.2 η ηT).1,
        ← (q1.2.2 u huT).1, n1]
    have csl : IsCenterOnBlowup C.F sl u z' := ⟨hl.op.1 hz, cz⟩
    have t5 : C.IsDominatedAt sl Ξ u := (modelControlsIdealAt_iff_isDominatedAt_of_isLocalization L Fm.localizationProperties hl huT
      (isCenterOnModel_congr_of_isCenterOnModel Cc (isAdmissibleIdeal_top (F := F')) huT hsl.1 huC c1 csl) hΞ.1).1 t4
    have qO := cf.2.2.2.1 _ sA.1
    have gdO : IsLogRegularAtCenter C.F (pullbackIdeal i A.space A.oneIdeal) u :=
      (Fm.cubeGood A C i Unit (fun _ => lam) (fun _ => N₁) hne.cube A.oneIdeal sA.1.1 u huC w hw gdA).1
    obtain ⟨y, hy, cy⟩ := huC.2.2
    have huC : u ∈ C.F.tube C.space := huL.1
    have cy1 : IsCenterOnBlowup C.F C.oneIdeal u y := isCenterOnModel_one_of_hasCenter L (F := C.F) hy cy
    obtain ⟨y', cy', gy'⟩ := id gdO
    have pO : IsPrincipalAt (pullback C.space (pullbackIdeal i A.space A.oneIdeal)) y := by
      have := Cc.cn.pr_of_le (F := C.F) (s := C.oneIdeal) (a := pullbackIdeal i A.space A.oneIdeal) (b := C.oneIdeal) (w := u)
        sC.1.1 qO.1 sC.1.1 cy1.1 (isPrincipalAt_pullback_of_mem_normalizedBlowup L sC.1.1 cy1.1) (fun w' hw' => ?_)
        ⟨huC.1, huC.2.1, y, rfl, cy⟩ ?_
      · have h := isPrincipalAt_pullback_of_mem_normalizedBlowup L sC.1.1 cy1.1
        unfold IsPrincipalAt at h ⊢
        rw [this]; exact h
      · have hw'' : w' ∈ C.F.tube C.space := by
          obtain ⟨a, b, R, rfl, c⟩ := hw'
          exact ⟨a, b, _, hy, c⟩
        obtain ⟨w₁, hw₁, -, -, hn, -⟩ := cf.2.2.2.2.2.2.1 w' hw''
        exact ((hn _ sA.1.1.1).trans
          ((idealNorm_oneIdeal L hw₁ sA.1.1.1).trans (idealNorm_oneIdeal L hw'' sC.1.1.1).symm)).le
      · obtain ⟨w₁, hw₁, -, -, hn, -⟩ := cf.2.2.2.2.2.2.1 u huC
        exact (hn _ sA.1.1.1).trans ((idealNorm_oneIdeal L hw₁ sA.1.1.1).trans (idealNorm_oneIdeal L huC sC.1.1.1).symm)
    have cyO : IsCenterOnBlowup C.F (pullbackIdeal i A.space A.oneIdeal) u y := ⟨(L.normalizedBlowup.of_princ C.F.var qO.1.1 hy).2 (by
      unfold IsPrincipalAt at pO ⊢
      rwa [L.idls.pull_self C.F.var qO.1.1 hy] at pO), cy⟩
    obtain rfl : y' = y := (Cc.cn.ex qO.1 huC).unique cy' cyO
    have lb := (hlref u huC y' z' cy1 csl).2 gy'
    have t6 : C.IsDominatedAt C.oneIdeal sl u := (Cc.lb.good C.pp sC.1.1 hsl.1 huC cy1 csl gy' lb).2.1.1
    have t7 : C.IsDominatedAt (pullbackIdeal i A.space A.oneIdeal) C.oneIdeal u :=
      (Cc.see.ops C _ _ _ qO.1 qO.1 qO.1 u huC).2.2.2.1.2 gdO
    exact Cc.see.trans C _ _ _ qO sC.1 hΞ u huC t7 (Cc.see.trans C _ _ _ sC.1 hsl hΞ u huC t6 t5)
end Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
