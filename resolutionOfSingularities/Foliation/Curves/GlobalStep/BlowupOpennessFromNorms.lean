import Foliation.Curves.GlobalStep.IntegralClosureFromNorms

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Submodule GlobalStep
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : GradedVarietyWithBoundary k K j}

theorem mem_normalizedBlowup_of_idealNorm_eq_mul (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) (hPt : SeminormPointProperties k) (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k)
    {W A : Model k K} {J₁ J₂ c : IdealSheaf k K} (hW : F.IsModel W) (hJ1 : F.IsAdmissibleIdeal W J₁) (hJ2 : F.IsAdmissibleIdeal W J₂)
    (hc : F.IsAdmissibleIdeal W c) (hsub : ∀ R ∈ W, mulIdeal J₂ c R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (J₁ R)) (hA : IsOpenSubspace A (normalizedBlowup W J₂))
    (hpc : ∀ R ∈ A, IsPrincipalAt (pullback W c) R) (hn : ∀ w ∈ F.tube A, idealNorm W J₁ w = idealNorm W (mulIdeal J₂ c) w)
    {y : Subalgebra k K} (hy : y ∈ A) : y ∈ normalizedBlowup W J₁ := by
  have Wv : IsNormalVariety W := by obtain ⟨J0, hJ0, rfl⟩ := hW; exact (nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ0).1
  have hY := isModel_nbl_of_isAdmissibleIdeal (blowupOfBlowupIsBlowup_of_blowCore hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ2
  obtain ⟨Yv, Ymd, Ypr, -⟩ := hN.var Wv hJ2.1
  have hyY := hA.1 hy
  have Av : IsNormalVariety A := hV.openVar K A _ Yv hA ⟨y, hy⟩
  have overA : LiesOver A W := fun R hR => Ymd.1 R (hA.1 hR)
  have hm := (hI.ops hJ2.1 hc.1).1
  have i1 := (hI.pull_idl Wv (isOpenIn_self_of_isVariety' Av) overA hJ1.1).1
  have i2 := (hI.pull_idl Wv (isOpenIn_self_of_isVariety' Av) overA hm).1
  have L := (integralClosure_eq_and_normalizedBlowup_eq_of_idealNorm_eq hB hV hI hIc hVT hN hN2 hPt hY hA i1 i2 (fun w hw => by
      have cA := hw.2.2
      rw [hPt.norm_pull Wv Av overA hJ1.1 cA, hPt.norm_pull Wv Av overA hm cA]
      exact hn w hw)).1 y hy
  obtain ⟨R, hR, dyR⟩ := Ymd.1 y hyY
  have yl := isLocalSubalgebra_of_mem_isVariety hB Yv hyY
  have yn := (hB.pt (isPoint_of_mem_isVariety Yv hyY)).2.1
  have pa : ∀ J : IdealSheaf k K, pullback W J y = spanIn y (J R) := fun J => hI.pull_at (J := J) Wv hR yl dyR
  obtain ⟨g2, e2⟩ := Ypr y hyY
  obtain ⟨g3, e3⟩ := hpc y hy
  rw [pa] at e2 e3
  have s2 : span y (J₂ R) = span y {g2} := SetLike.coe_injective e2
  have s3 : span y (c R) = span y {g3} := SetLike.coe_injective e3
  set P : Set K := {f | ∃ a ∈ J₂ R, ∃ b ∈ c R, f = a * b} with hP
  have sP : span y P = span y {g2 * g3} := span_mul_eq_span_singleton_mul s2 s3
  obtain ⟨Ta, -, -, ⟨a, ha, a0⟩, ea⟩ := isCoherentIdeal_finite_spanIn_of_isOpenIn (isOpenIn_self_of_isVariety' Wv) hJ2.1 hR
  obtain ⟨Tb, -, -, ⟨b, hb, b0⟩, eb⟩ := isCoherentIdeal_finite_spanIn_of_isOpenIn (isOpenIn_self_of_isVariety' Wv) hc.1 hR
  have ha' : a ∈ J₂ R := by rw [ea]; exact subset_span ha
  have hb' : b ∈ c R := by rw [eb]; exact subset_span hb
  have g0 : g2 * g3 ≠ 0 := by
    intro h
    have : a * b ∈ span y {g2 * g3} := sP ▸ subset_span ⟨a, ha', b, hb', rfl⟩
    rw [h, span_singleton_eq_bot.2 rfl, mem_bot] at this
    exact mul_ne_zero a0 b0 this
  obtain ⟨t, ⟨j2, hj2, c0, hc0, rfl⟩, t0, et⟩ :=
    hB.gen_of_princ yl g0 (congrArg (fun N : Submodule y K => (N : Set K)) sP)
  have sP' : span y P = span y {j2 * c0} := SetLike.coe_injective et
  have pm : pullback W (mulIdeal J₂ c) y = spanIn y {j2 * c0} := by
    rw [pa]
    show ((span y ((span R P : Submodule R K) : Set K) : Submodule y K) : Set K) = _
    rw [span_coe_span_of_le dyR.1, sP']; rfl
  have mc : j2 * c0 ∈ mulIdeal J₂ c R := subset_span ⟨j2, hj2, c0, hc0, rfl⟩
  have L' : Desingularization.LogRegularModels.integralClosureIdeal y (spanIn y (J₁ R)) = spanIn y {j2 * c0} := by
    rw [← pa, L, pm, (hIc.span (R := y) (I := {j2 * c0})).2.1, hIc.princ yn]
  have hJ1y : span y (J₁ R) = span y {j2 * c0} := by
    apply le_antisymm
    · intro x hx
      have : x ∈ Desingularization.LogRegularModels.integralClosureIdeal y (spanIn y (J₁ R)) := subset_integralClosureIdeal _ _ hx
      rw [L'] at this; exact this
    · rw [span_singleton_le_iff_mem]
      refine mem_span_of_subset_span_singleton_of_mem_icl hIc yn t0 (fun x hx => ?_) (hIc.mono dyR.1 (subset_integralClosureIdeal y (J₁ R)) (hsub R hR mc))
      have : x ∈ Desingularization.LogRegularModels.integralClosureIdeal y (spanIn y (J₁ R)) := subset_integralClosureIdeal _ _ (subset_span hx)
      rw [L'] at this; exact this
  obtain ⟨y1, hy1, d1⟩ := hN.up Wv hJ1.1 hR yl yn dyR
    ⟨j2 * c0, congrArg (fun N : Submodule y K => (N : Set K)) hJ1y⟩
  obtain ⟨Y1v, Y1md, Y1pr, -⟩ := hN.var Wv hJ1.1
  obtain ⟨R1, hR1, d1R1⟩ := Y1md.1 y1 hy1
  have eR : R1 = R := hV.dom_eq Wv hR1 hR yl (dominates_trans d1 d1R1) dyR
  rw [eR] at d1R1
  have y1l := isLocalSubalgebra_of_mem_isVariety hB Y1v hy1
  have y1n := (hB.pt (isPoint_of_mem_isVariety Y1v hy1)).2.1
  obtain ⟨g1, eg1⟩ := Y1pr y1 hy1
  rw [hI.pull_at Wv hR y1l d1R1] at eg1
  have s2' := span_eq_span_singleton_of_dominates hIc d1R1.1 d1 y1n hj2 hc0 t0
    (fun a ha b hb => hsub R hR (subset_span ⟨a, ha, b, hb, rfl⟩)) hJ1y (SetLike.coe_injective eg1)
  obtain ⟨y2, hy2, d2⟩ := hN.up Wv hJ2.1 hR y1l y1n d1R1
    ⟨j2, congrArg (fun N : Submodule y1 K => (N : Set K)) s2'⟩
  have e : y = y2 := hV.dom_eq Yv hyY hy2 yl (dominates_refl y) (dominates_trans d1 d2)
  have : y1 = y := le_antisymm d1.1 (by rw [e]; exact d2.1)
  rw [← this]; exact hy1

end Foliation.Curves.GlobalStep
