import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundStablePullback
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.PointwiseLogOrderReductionSucc
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem pointwiseLogOrderReductionSucc_of_rounds_and_slices (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h1 : PointwiseRelativeSeeingOfUniform k) (h2 : ExistsSimultaneousSlices k) (h3 : ExistsRoundCodimDrop k)
    (h4 : RoundTubeProperties k) (h5 : RoundOnCube k) (h6 : RoundCentersAgreeOnOverlap k) (h7 : RoundSameCenterOfSameRadius k) (h8 : ExistsGammaRadius k)
    (h9 : ExistsCubeOneVariable k) : PointwiseLogOrderReductionSucc k := by
  intro A m ν hcod hlow IH n a b I s₀ s x' x ha hb hI hs₀ hs hx
  dsimp only
  have stA := C.see.st A
  have hp : A.IsStable (mulIdeal a b) := (stA.2.2 a b ha hb).1
  obtain ⟨aG₀, bG₀, cG₀, E₀, d₀, hE₀, hG₀⟩ := h8 A s₀ I (mulIdeal a b) (ν + 1) hs₀ hI hp (by omega)
  choose aG bG cG E d hE hG using fun l => h8 A (s l) I (mulIdeal a b) (ν + 1) (hs l) hI hp (by omega)
  obtain ⟨s1₀, hs1₀, hl1₀, hpr1₀⟩ := C.see.step A s₀ E₀ hs₀ hE₀
  choose s1 hs1 hl1 hpr1 using fun l => C.see.step A (s l) (E l) (hs l) (hE l)
  obtain ⟨s2₀, s2, hs2₀, hl2₀, hst⟩ := C.see.characterDegree A n s1₀ s1 hs1₀ hs1
  choose hs2 hl2 hstar using hst
  have lr₀ := isLogRefinement_trans C A hs₀ hs1₀ hs2₀ hl1₀ hl2₀
  have lrl := fun l => isLogRefinement_trans C A (hs l) (hs1 l) (hs2 l) (hl1 l) (hl2 l)
  obtain ⟨V₀, rad₀, prV₀, tubeV₀, gam₀⟩ :=
    hG₀ s2₀ hs2₀ lr₀ (fun w hw h => isPrincipalAtCenter_of_isLogRefinement C A hs1₀ hs2₀ hl2₀ hw (hpr1₀ w hw h))
  choose V radl prVl tubeVl gaml using fun l =>
    hG l (s2 l) (hs2 l) (lrl l) (fun w hw h => isPrincipalAtCenter_of_isLogRefinement C A (hs1 l) (hs2 l) (hl2 l) hw (hpr1 l w hw h))
  obtain ⟨M0₀, hM0₀⟩ := exists_exp_neg_one_pow_le_idealNorm L C A rad₀.st.2.2.1
  choose M0 hM0 using fun l => exists_exp_neg_one_pow_le_idealNorm L C A (radl l).st.2.2.1
  set N := M0₀ + ∑ l, M0 l + 1 with hNdef
  have hN0 : M0₀ ≤ N := by omega
  have hNl : ∀ l, M0 l ≤ N := fun l => by
    have := Finset.single_le_sum (f := M0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    omega
  obtain ⟨B, i, T, hcube⟩ := h9 A N (by omega)
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨C₀, c0₀, c1₀, round₀, cod₀⟩ := h3 A B i T N s2₀ V₀ _ aG₀ bG₀ cG₀ _ _ m hcube rad₀ hcod
  choose Cl c0l c1l roundl codl using fun l =>
    h3 A B i T N (s2 l) (V l) _ (aG l) (bG l) (cG l) _ _ m hcube (radl l) hcod
  have nEq : ∀ {s' V' H' a' b' c' M' e'} (Cx : TorusVarietyWithBoundary k B.K B.j) (cx cx' : PresentationChain Cx Cx.X)
      (rd : IsBallRound A B i T N s' V' H' a' b' c' M' e' Cx cx' cx),
      ({ K := B.K, j := B.j, F := Cx, c := cx, pp := rd.pp } : LocalizedFrame k).effectiveDim = A.effectiveDim := by
    intro s' V' H' a' b' c' M' e' Cx cx cx' rd
    have RT := h4 A B i T N s' V' H' a' b' c' M' e' Cx cx' cx rd
    simp only [LocalizedFrame.effectiveDim]; rw [RT.1]; exact CF.1
  obtain ⟨σ0, hσ0, herp0⟩ := h1 { K := B.K, j := B.j, F := C₀, c := c1₀, pp := round₀.pp } m cod₀
    (fun B' hn hc => hlow B' m (hn.trans (nEq C₀ c1₀ c0₀ round₀)) rfl hc)
    (fun R => (R : Set B.K)) (fun R => (R : Set B.K)) (fun R => (R : Set B.K)) (fun R => (R : Set B.K)) (-2) (-1)
    (C.see.st _).1 (C.see.st _).1 (C.see.st _).1 (C.see.st _).1 (by norm_num)
  have erp0 : ∀ u ∈ C₀.normalizedTube, ModelControlsIdealAt C₀ σ0 (fun R => (R : Set B.K)) u := fun u hu =>
    (herp0 u hu (fun h => by rw [sub_self] at h; norm_num at h)).1
  obtain ⟨σ0', ext0⟩ := h5 A B i T N s2₀ V₀ _ aG₀ bG₀ cG₀ _ _ C₀ c0₀ c1₀ round₀ σ0 hσ0
  choose τ hτ agree using fun l => h6 A B i T N s2₀ V₀ C₀ c0₀ _ c1₀ (s2 l) (V l) (Cl l) (c0l l) _ (c1l l)
    round₀.set round₀.app (roundl l).set (roundl l).app rad₀.top (radl l).top σ0 hσ0
  set x'' := (x' + x) / 2 with hx''
  have hx1 : x' < x'' := by rw [hx'']; linarith
  have hx2 : x'' < x := by rw [hx'']; linarith
  choose σl hσl herpl using fun l => h1 { K := B.K, j := B.j, F := Cl l, c := c1l l, pp := (roundl l).pp } m (codl l)
    (fun B' hn hc => hlow B' m (hn.trans (nEq (Cl l) (c1l l) (c0l l) (roundl l))) rfl hc)
    (fun R => (R : Set B.K)) (pullback B.space (pullbackIdeal i A.space a)) (pullback B.space (pullbackIdeal i A.space b)) (τ l) x'' x
    (C.see.st _).1 (isStableIdeal_pullback_of_isRound Fm C h4 hcube (roundl l) (hs2 l) ha hb (fun y hy => (prVl l y hy).1)).1
    (isStableIdeal_pullback_of_isRound Fm C h4 hcube (roundl l) (hs2 l) ha hb (fun y hy => (prVl l y hy).1)).2 (hτ l) hx2
  choose σl' extl using fun l => h5 A B i T N (s2 l) (V l) _ (aG l) (bG l) (cG l) _ _ (Cl l) (c0l l) (c1l l)
    (roundl l) (σl l) (hσl l)
  choose τ' extτ using fun l => h5 A B i T N (s2 l) (V l) _ (aG l) (bG l) (cG l) _ _ (Cl l) (c0l l) (c1l l)
    (roundl l) (τ l) (hτ l)
  let M0 : RoundMember A B i T N ν I a b :=
    { s := s₀, s₂ := s2₀, aG := aG₀, bG := bG₀, cG := cG₀, d := d₀, V := V₀,
      C := C₀, c₀ := c0₀, c₁ := c1₀, σ := σ0, σ' := σ0', hs := hs₀, hs₂ := hs2₀, lref := lr₀, rad := rad₀,
      prV := prV₀, tubeV := tubeV₀, gam := gam₀,
      hN := exp_neg_one_pow_le_of_isRadiusFunction L A rad₀.st.2.2.2.1 rad₀ _ (fun w hw => ⟨(gam₀ w hw).1, (gam₀ w hw).2.1⟩) hM0₀ hN0,
      round := round₀, hσ := hσ0, ext := ext0 }
  let Ml : Fin n → RoundMember A B i T N ν I a b := fun l =>
    { s := s l, s₂ := s2 l, aG := aG l, bG := bG l, cG := cG l,
      d := d l, V := V l, C := Cl l, c₀ := c0l l, c₁ := c1l l, σ := σl l, σ' := σl' l, hs := hs l, hs₂ := hs2 l,
      lref := lrl l, rad := radl l, prV := prVl l, tubeV := tubeVl l, gam := gaml l,
      hN := exp_neg_one_pow_le_of_isRadiusFunction L A (radl l).st.2.2.2.1 (radl l) _ (fun w hw => ⟨(gaml l w hw).1, (gaml l w hw).2.1⟩) (hM0 l) (hNl l),
      round := roundl l, hσ := hσl l, ext := extl l }
  obtain ⟨tp₀, tp, htp₀, htp, hIH⟩ := IH B CF.1 (CF.2.2.1 _ hcod) n (pullbackIdeal i A.space a) (pullbackIdeal i A.space b) (pullbackIdeal i A.space I)
    σ0' σl' x' x'' (CF.2.2.2.1 a ha) (CF.2.2.2.1 b hb) (CF.2.2.2.1 I hI) ext0.1 (fun l => (extl l).1) hx1
  obtain ⟨r₀, r, hsl₀, hslr⟩ := h2 A B i T N ((ν + 1).factorial) n aG₀ bG₀ tp₀ aG bG tp hcube (Nat.factorial_pos _)
    rad₀.st.2.2.1 rad₀.st.2.2.2.1 htp₀ (fun l => ⟨(radl l).st.2.2.1, (radl l).st.2.2.2.1, htp l⟩)
  refine ⟨r₀, r, hsl₀.1, fun l => (hslr l).1.1, fun w hw => ⟨fun hO0 => ?_, fun l hOl hyp => ?_⟩⟩
  · obtain ⟨hV, -⟩ := roundMember_isEquivalentAt_refinedIdeal L Fm C h4 M0 hI ha hb hw hO0
    obtain ⟨u, hub, hr, hv⟩ := roundMember_exists_isRestriction L Fm C h4 M0 hcube hw hV
    obtain ⟨hBL, hCt, hCL, -, H⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm C h4 M0 hcube hI ha hb hw hO0 hub hr hv
    have hg : IsLogRegularAtCenter C₀ σ0 u := (C.see.ops M0.roundFrame σ0 M0.roundFrame.oneIdeal M0.roundFrame.oneIdeal hσ0.1 (C.see.st M0.roundFrame).1.1
      (C.see.st M0.roundFrame).1.1 u hCt).2.2.2.1.1 (erp0 u hCL)
    obtain ⟨-, hsa, hsb, hord, -⟩ := H hg
    have hOut := (hIH u hBL).1 ⟨hsa, hsb, hord⟩
    exact (roundMember_isWallSeen_of_isSlice L Fm C h4 M0 hcube hI ha hb hw hO0 hub hr hv hg htp₀ hOut hsl₀).2
  · obtain ⟨hV, -⟩ := roundMember_isEquivalentAt_refinedIdeal L Fm C h4 (Ml l) hI ha hb hw hOl
    obtain ⟨u, hub, hr, hv⟩ := roundMember_exists_isRestriction L Fm C h4 (Ml l) hcube hw hV
    obtain ⟨hgl, heqv⟩ := roundMember_isEquivalentAt_extendedIdeal_of_le L Fm C h4 h7 M0 (Ml l) hcube hI ha hb hs1₀ (hs1 l) hl1₀ (hl1 l) (hstar l) erp0
      (hτ l) (extτ l) (agree l) hx2.le (herpl l) hw hOl hyp hub hr hv
    obtain ⟨hBL, -, -, -, H⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm C h4 (Ml l) hcube hI ha hb hw hOl hub hr hv
    obtain ⟨-, hsa, hsb, hord, -⟩ := H hgl
    have lgeq : B.logIdealNorm (pullbackIdeal i A.space a) u - B.logIdealNorm (pullbackIdeal i A.space b) u = A.logIdealNorm a w - A.logIdealNorm b w := by
      obtain ⟨w', -, hr', -, hJ, -⟩ := CF.2.2.2.2.2.2.1 u hub
      obtain rfl := isRestriction_unique hr' hr
      show Real.log (B.idealNorm _ u) - Real.log (B.idealNorm _ u) = _
      rw [hJ a ha.1.1, hJ b hb.1.1]
    have hIHl := (hIH u hBL).2 l ⟨hsa, hsb, hord⟩ (fun h => (heqv (by rw [← lgeq]; exact h)).2.2.2)
    obtain ⟨WSl, outl⟩ := roundMember_isWallSeen_of_isSlice L Fm C h4 (Ml l) hcube hI ha hb hw hOl hub hr hv hgl (htp l) hIHl.1 (hslr l).1
    refine ⟨outl, fun hle => ?_⟩
    obtain ⟨hO0, hv0, hg0, -⟩ := heqv (hle.trans hx1.le)
    obtain ⟨-, -, -, -, H0⟩ := roundMember_mem_normalizedTube_of_isRestriction L Fm C h4 M0 hcube hI ha hb hw hO0 hub hr hv0
    obtain ⟨-, hsa0, hsb0, hord0, -⟩ := H0 hg0
    have hOut0 := (hIH u hBL).1 ⟨hsa0, hsb0, hord0⟩
    obtain ⟨WS0, -⟩ := roundMember_isWallSeen_of_isSlice L Fm C h4 M0 hcube hI ha hb hw hO0 hub hr hv0 hg0 htp₀ hOut0 hsl₀
    exact (hslr l).2 u w WS0 WSl (hIHl.2 (by rw [lgeq]; exact hle))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
