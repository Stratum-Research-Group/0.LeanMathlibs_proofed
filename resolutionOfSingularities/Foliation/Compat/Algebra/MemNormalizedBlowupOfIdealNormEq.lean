import Foliation.Compat.Algebra.IntegralClosureOfIdealNormEq
namespace Foliation.Compat.Algebra.HasNormalizedBlowupModelProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification Patching Desingularization.SemistableReduction.BirationalAlgebra Algebra Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusInvariantPair k K j}
private theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) :
    spanIn R T ⊆ spanIn S T := by
  intro x hx
  let P : Submodule R K :=
    { carrier := (Submodule.span S T : Set K)
      add_mem' := fun ha hb => (Submodule.span S T).add_mem ha hb
      zero_mem' := (Submodule.span S T).zero_mem
      smul_mem' := fun r x hx => by
        have hs := (Submodule.span S T).smul_mem (⟨(r : K), h r.2⟩ : S) hx
        rw [Subalgebra.smul_def] at hs ⊢
        exact hs }
  have hle : Submodule.span R T ≤ P := Submodule.span_le.mpr (fun z hz => Submodule.subset_span hz)
  exact hle hx

private theorem spanIn_subset_of_le_of_spanIn_eq {R S : Subalgebra k K} (h : R ≤ S) {T U : Set K}
    (e : spanIn R T = spanIn R U) : spanIn S T ⊆ spanIn S U := by
  show ((Submodule.span S T : Submodule S K) : Set K) ⊆ (Submodule.span S U : Set K)
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  intro x hx
  have hx' : x ∈ spanIn R T := Submodule.subset_span hx
  rw [e] at hx'
  exact spanIn_subset_spanIn_of_le h U hx'

private theorem mulIdeal_eq_spanIn_singleton_mul {R : Subalgebra k K} {P Q : IdealSheaf k K} {g h : K}
    (hP : P R = spanIn R {g}) (hQ : Q R = spanIn R {h}) : mulIdeal P Q R = spanIn R {g * h} := by
  show spanIn R {f | ∃ a ∈ P R, ∃ b ∈ Q R, f = a * b} = _
  rw [hP, hQ]
  apply Set.Subset.antisymm
  · show ((Submodule.span R _ : Submodule R K) : Set K) ⊆ (Submodule.span R {g * h} : Set K)
    apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_le.mpr
    rintro f ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hb
    refine Submodule.mem_span_singleton.mpr ⟨r * s, ?_⟩
    simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
    ring
  · show ((Submodule.span R {g * h} : Submodule R K) : Set K) ⊆ ((Submodule.span R _ : Submodule R K) : Set K)
    apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_mono
    rintro f rfl
    exact ⟨g, Submodule.subset_span rfl, h, Submodule.subset_span rfl, rfl⟩

theorem mem_normalizedBlowup_of_idealNorm_eq_mul (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hPt : SeminormPointProperties k) (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k)
    {W A : Model k K} {J₁ J₂ c : IdealSheaf k K} (hW : F.IsNormalizedBlowupModel W) (hJ1 : F.IsAdmissibleIdeal W J₁) (hJ2 : F.IsAdmissibleIdeal W J₂)
    (hc : F.IsAdmissibleIdeal W c) (hsub : ∀ R ∈ W, mulIdeal J₂ c R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (J₁ R)) (hA : IsOpenSubspace A (normalizedBlowup W J₂))
    (hpc : ∀ R ∈ A, IsPrincipalAt (pullback W c) R) (hn : ∀ w ∈ F.tube A, idealNorm W J₁ w = idealNorm W (mulIdeal J₂ c) w)
    {y : Subalgebra k K} (hy : y ∈ A) : y ∈ normalizedBlowup W J₁ := by
  have hWv : IsNormalVariety W := by
    obtain ⟨J0, hJ0, hWe⟩ := hW
    rw [hWe]
    exact (hN.var F.var hJ0.1).1
  have c1 := hJ1.1
  have c2 := hJ2.1
  have cc := hc.1
  have cm : IsCoherentIdeal W (mulIdeal J₂ c) := (hI.ops c2 cc).1
  obtain ⟨hNv, hNpb, hNpr, -⟩ := hN.var hWv c2
  have hNm : F.IsNormalizedBlowupModel (normalizedBlowup W J₂) :=
    NormalizedBlowupModelProperties.isModel_normalizedBlowup (NormalizedBlowupModelProperties.blowupComposition_of_normalizedBlowupComp hB hV hI hIc hII hN hN2 hPt hCG hBC) hW hJ2
  have hyN : y ∈ normalizedBlowup W J₂ := hA.1 hy
  have hAA : IsOpenSubspace A A := ⟨subset_rfl, hA.2⟩
  have hAv : IsNormalVariety A := hV.openVar K A _ hNv hA ⟨y, hy⟩
  have hAW : LiesOver A W := fun R hR => hNpb.1 R (hA.1 hR)
  have pc1 := (hI.pull_idl hWv hAA hAW c1).1
  have pcm := (hI.pull_idl hWv hAA hAW cm).1
  have hnA : ∀ w ∈ F.tube A, idealNorm A (pullback W J₁) w = idealNorm A (pullback W (mulIdeal J₂ c)) w := by
    intro w hw
    rw [hPt.norm_pull hWv hAv hAW c1 hw.2.2, hPt.norm_pull hWv hAv hAW cm hw.2.2]
    exact hn w hw
  obtain ⟨hicl, heq⟩ := NormalizedBlowupModelProperties.integralClosure_eq_of_idealNorm_eq hB hV hI hIc hVT hN hN2 hPt hNm hA pc1 pcm hnA
  have yPt : IsPoint y := by
    obtain ⟨B, hB1, hB2, -⟩ := hV.pt hNv hyN
    exact ⟨B, hB1, hB2⟩
  obtain ⟨yloc, ynorm, -⟩ := hB.pt yPt
  obtain ⟨R0, hR0, hyR0⟩ := hNpb.1 y hyN
  have ppm : IsPrincipalAt (pullback W (mulIdeal J₂ c)) y := by
    obtain ⟨g₂, hg₂⟩ := hNpr y hyN
    obtain ⟨h, hh⟩ := hpc y hy
    refine ⟨g₂ * h, ?_⟩
    rw [(hI.pull_ops hWv yloc ⟨R0, hR0, hyR0⟩).1]
    exact mulIdeal_eq_spanIn_singleton_mul hg₂ hh
  have pp1 : IsPrincipalAt (pullback W J₁) y := by
    have h1 : y ∈ normalizedBlowup A (pullback W (mulIdeal J₂ c)) := (hN.of_princ hAv pcm hy).2 ppm
    rw [← heq] at h1
    exact (hN.of_princ hAv pc1 hy).1 h1
  obtain ⟨g1, hg1⟩ := pp1
  obtain ⟨t2, ht2⟩ := ppm
  have hyspan1 : spanIn y (J₁ R0) = spanIn y {g1} := by
    rw [← hI.pull_at (J := J₁) hWv hR0 yloc hyR0]
    exact hg1
  obtain ⟨R, hRB, hyR⟩ := hN.up hWv c1 hR0 yloc ynorm hyR0 ⟨g1, hyspan1⟩
  obtain ⟨hBv, hBpb, hBpr, -⟩ := hN.var hWv c1
  obtain ⟨R0', hR0', hRR0'⟩ := hBpb.1 R hRB
  have hyR0' : Dominates y R0' := ⟨hRR0'.1.trans hyR.1, hRR0'.2.trans hyR.2⟩
  obtain rfl : R0 = R0' := hV.dom_eq hWv hR0 hR0' yloc hyR0 hyR0'
  have RPt : IsPoint R := by
    obtain ⟨B, hB1, hB2, -⟩ := hV.pt hBv hRB
    exact ⟨B, hB1, hB2⟩
  obtain ⟨Rloc, Rnorm, -⟩ := hB.pt RPt
  obtain ⟨g, hg⟩ := hBpr R hRB
  have hRspan1 : spanIn R (J₁ R0) = spanIn R {g} := by
    rw [← hI.pull_at (J := J₁) hWv hR0 Rloc hRR0']
    exact hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hJT⟩ :=
      hI.at_pt (⟨subset_rfl, fun _ hR => hV.pt hWv hR⟩ : IsOpenSubspace W W) c1 hR0
    have hf : f ∈ J₁ R0 := by
      rw [hJT]
      exact Submodule.subset_span hfT
    have hf' : f ∈ spanIn R {0} := by
      rw [← hRspan1]
      exact Submodule.subset_span hf
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hf'
    exact hf0 (by rw [← hr, smul_zero])
  have hiclR : Desingularization.LogRegularModels.integralClosureIdeal R (J₁ R0) = spanIn R {g} := by
    rw [← (hIc.span (R := R) (I := J₁ R0)).2.1, hRspan1, (hIc.span (R := R) (I := {g})).2.1,
      hIc.princ Rnorm]
  have hmulR : mulIdeal J₂ c R0 ⊆ spanIn R {g} := by
    intro x hx
    have h1 := hsub R0 hR0 hx
    have h2 : Desingularization.LogRegularModels.integralClosureIdeal R0 (J₁ R0) ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (J₁ R0) :=
      hIc.mono hRR0'.1 (fun z hz => (hIc.span (R := R) (I := J₁ R0)).2.2.1 (Submodule.subset_span hz))
    rw [← hiclR]
    exact h2 h1
  have hyEq : spanIn y (J₁ R0) = spanIn y (mulIdeal J₂ c R0) := by
    rw [← hI.pull_at (J := J₁) hWv hR0 yloc hyR0,
      ← hI.pull_at (J := mulIdeal J₂ c) hWv hR0 yloc hyR0, hg1, ht2]
    have e := hicl y hy
    rw [hg1, ht2, (hIc.span (R := y) (I := {g1})).2.1, (hIc.span (R := y) (I := {t2})).2.1,
      hIc.princ ynorm, hIc.princ ynorm] at e
    exact e
  have hyg : spanIn y (mulIdeal J₂ c R0) = spanIn y {g} := by
    rw [← hyEq]
    exact Set.Subset.antisymm (spanIn_subset_of_le_of_spanIn_eq hyR.1 hRspan1)
      (spanIn_subset_of_le_of_spanIn_eq hyR.1 hRspan1.symm)
  obtain ⟨t, htT, ht0, hyt⟩ := hB.gen_of_princ yloc hg0 hyg
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hmulR htT)
  have hgy : g ∈ spanIn y {t} := by
    rw [← hyt, hyg]
    exact Submodule.subset_span rfl
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hgy
  have ha' : (a : K) * g = t := by simpa only [Subalgebra.smul_def, smul_eq_mul] using ha
  have hb' : (b : K) * t = g := by simpa only [Subalgebra.smul_def, smul_eq_mul] using hb
  have hab : (b : K) * (a : K) = 1 := by
    have h0 : ((b : K) * (a : K) - 1) * g = 0 := by
      rw [sub_mul, mul_assoc, ha', hb', _root_.one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hg0)
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hab
    exact zero_ne_one hab
  have hay : IsUnitIn y (a : K) := by
    refine ⟨hyR.1 a.2, ha0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left hab]
    exact b.2
  have haR : IsUnitIn R (a : K) := by
    by_contra hnu
    have hnu' : (a : K) ∈ nonUnits R := ⟨a.2, hnu⟩
    exact (hyR.2 hnu').2 hay
  have hgt : g ∈ Submodule.span R {t} := by
    refine Submodule.mem_span_singleton.mpr ⟨⟨(a : K)⁻¹, haR.2.2⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, ← ha']
    exact inv_mul_cancel_left₀ ha0 g
  have hRt : spanIn R (mulIdeal J₂ c R0) = spanIn R {t} := by
    apply Set.Subset.antisymm
    · show ((Submodule.span R _ : Submodule R K) : Set K) ⊆ (Submodule.span R {t} : Set K)
      apply SetLike.coe_subset_coe.mpr
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hmulR hx)
      rw [← hr]
      exact (Submodule.span R {t}).smul_mem r hgt
    · show ((Submodule.span R {t} : Submodule R K) : Set K) ⊆ ((Submodule.span R _ : Submodule R K) : Set K)
      apply SetLike.coe_subset_coe.mpr
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr htT)
  obtain ⟨R', hR'N', hRR'⟩ := hN.up hWv cm hR0 Rloc Rnorm hRR0' ⟨t, hRt⟩
  obtain ⟨hN'v, -, -, -⟩ := hN.var hWv cm
  have hNN : IsOpenSubspace (normalizedBlowup W J₂) (normalizedBlowup W J₂) := ⟨subset_rfl, fun _ hR => hV.pt hNv hR⟩
  have pcN := (hI.pull_idl hWv hNN hNpb.1 cc).1
  have hyN' : y ∈ normalizedBlowup W (mulIdeal J₂ c) := by
    rw [(hN2.mul hWv c2 cc).1]
    exact (hN.of_princ hNv pcN hyN).2 (hpc y hy)
  have hyR' : Dominates y R' := ⟨hRR'.1.trans hyR.1, hRR'.2.trans hyR.2⟩
  have e : y = R' := hV.dom_eq hN'v hyN' hR'N' yloc ⟨le_rfl, subset_rfl⟩ hyR'
  have hRy : R = y := by
    apply le_antisymm hyR.1
    rw [e]
    exact hRR'.1
  rw [← hRy]
  exact hRB

end Foliation.Compat.Algebra.HasNormalizedBlowupModelProperties
