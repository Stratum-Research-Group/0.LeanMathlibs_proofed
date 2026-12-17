import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MonomialIdealSum
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem idealNorm_eq_of_integralClosure_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {I J : IdealSheaf k K} (hI : IsCoherentIdeal W I) (hJ : IsCoherentIdeal W J) (h : ∀ R ∈ W, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) (w : SeminormPoint k K)
    (hw : ∃ R ∈ W, w.HasCenterOn R) : idealNorm W I w = idealNorm W J w := by
  rw [← (hL.valuation_point.norm_ops (I := I) (J := I) hW hI hI hw).2.2.2.1,
    ← (hL.valuation_point.norm_ops (I := J) (J := J) hW hJ hJ hw).2.2.2.1]
  exact idealNorm_congr (fun R hR => h R hR) w

theorem controlsIdeal_iff_of_integralClosure_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {s I J : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s)
    (hI : A.F.IsAdmissibleIdeal A.space I) (hJ : A.F.IsAdmissibleIdeal A.space J) (h : ∀ R ∈ A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hGd : IsLogRegularAtCenter A.F s w) : A.IsDominatedAt s I w ↔ A.IsDominatedAt s J w := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨R, hCn, hgood⟩ := hGd
  obtain ⟨η₁, hη₁, -, -, -, -, -, -, hB⟩ :=
    hC.ballPt A.K A.j A.F s A.pp hs w hw R hCn hgood 1 zero_le_one le_rfl
  have e1 : idealNorm A.F.X I w = idealNorm A.F.X J w := idealNorm_eq_of_integralClosure_eq hL hX hI.1 hJ.1 h w hw.2.2
  have e2 : ballSup A.F s I 1 w = ballSup A.F s J 1 w := by
    rw [← (hB I hI).1, ← (hB J hJ).1]
    exact idealNorm_eq_of_integralClosure_eq hL hX hI.1 hJ.1 h η₁ hη₁.2.2
  show ModelControlsIdealAt A.F s I w ↔ ModelControlsIdealAt A.F s J w
  rw [(hC.num A.K A.j A.F s I hs hI w hw).1, (hC.num A.K A.j A.F s J hs hJ w hw).1, e2]
  rw [e1]

theorem isAdmissibleIdeal_principalIdeal_monomial (hF : BallAppending.FamilyProperties k) (hC : BallAppending.OrderCalculus k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) (d : ι → ℕ) : B.F.IsAdmissibleIdeal B.space (principalIdeal (monomial v d)) := by
  have hc0 := isCube_withEmptyChain hc
  have hst := hC.see.st (withEmptyChain B)
  have hva : ∀ a, (withEmptyChain B).IsStable (principalIdeal (v a)) := fun a =>
    ((hF.cubeProperties (withEmptyChain A) (withEmptyChain B) i ι v N hc0).2.2.2.2.2.1 a).1
  have hone : B.F.IsAdmissibleIdeal B.space (principalIdeal (1 : B.K)) :=
    isAdmissibleIdeal_congr ((withEmptyChain_isStable_iff B _).1 hst.1) fun R _ => (principalIdeal_one R).symm
  have hpow : ∀ a (n : ℕ), B.F.IsAdmissibleIdeal B.space (principalIdeal (v a ^ n)) := by
    intro a n
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih =>
      exact isAdmissibleIdeal_congr ((withEmptyChain_isStable_iff B _).1 ((hst.2.2 _ _ ((withEmptyChain_isStable_iff B _).2 ih) (hva a)).1))
        fun R _ => by rw [pow_succ]; exact mulIdeal_principalIdeal R _ _
  have hprod : ∀ s : Finset ι, B.F.IsAdmissibleIdeal B.space (principalIdeal (∏ b ∈ s, v b ^ d b)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact hone
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isAdmissibleIdeal_congr ((withEmptyChain_isStable_iff B _).1 ((hst.2.2 _ _ ((withEmptyChain_isStable_iff B _).2 (hpow a (d a))) ((withEmptyChain_isStable_iff B _).2 ih)).1))
        fun R _ => mulIdeal_principalIdeal R _ _
  exact hprod Finset.univ

theorem isInvariantUnderUnitBall_pullbackIdeal_of_isCube (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyProperties k) (hC : BallAppending.OrderCalculus k) (hH : HomogeneousComponentsOfStableIdeal k)
    (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N)
    (s : IdealSheaf k A.K) (hs : A.F.IsAdmissibleIdeal A.space s) (η : A.Point) (ζ : B.Point) (hζt : ζ ∈ B.F.tube B.space)
    (hres : IsRestriction i ζ η) (hSA : IsInvariantUnderUnitBall A s η) : IsInvariantUnderUnitBall B (pullbackIdeal i A.space s) ζ := by
  have hc0 := isCube_withEmptyChain hc
  have hcf0 := hF.cubeProperties (withEmptyChain A) (withEmptyChain B) i ι v N hc0
  have hpullq : ∀ I : IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space I → B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space I) := fun I hI =>
    (withEmptyChain_isStable_iff B _).1 (hcf0.2.2.2.1 I ((withEmptyChain_isStable_iff A I).2 hI))
  have hs' : B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space s) := hpullq s hs
  have hGd : IsLogRegularAtCenter B.F (pullbackIdeal i A.space s) ζ := (hF.cubeGood A B i ι v N hc s hs ζ hζt η hres hSA.1).1
  refine ⟨hGd, fun J hJ => ?_⟩
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  have hXBo := isOpenIn_self hL.var hXB
  have hMB : B.F.IsNormalizedBlowup B.space := (hL.model.self B.F).1
  have hsee_pull : ∀ I : IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space I → B.IsDominatedAt (pullbackIdeal i A.space s) (pullbackIdeal i A.space I) ζ := fun I hI =>
    (hC.see.up (withEmptyChain A) (withEmptyChain B) i ι v N hc0 s I hs hI ζ hζt η hres hSA.1).2 (hSA.2 I hI)
  have hsee_mon : ∀ d : ι → ℕ, B.IsDominatedAt (pullbackIdeal i A.space s) (principalIdeal (monomial v d)) ζ := by
    intro d
    obtain ⟨R, hCn, -⟩ := id hGd
    refine hC.cn.pr_see B.pp hs' (isAdmissibleIdeal_principalIdeal_monomial hF hC hc d) hζt hGd ⟨R, hCn, monomial v d, ?_⟩
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom0⟩ := hCn.1
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset_spanIn
      rintro x ⟨R1, -, hd1, hx⟩
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
      exact mem_spanIn_singleton_iff.2 ⟨r, hd1.1 hr, rfl⟩
    · apply spanIn_subset_of_subset_spanIn
      rintro x rfl
      exact subset_spanIn R _ ⟨R0, hR0, hdom0, subset_spanIn R0 _ rfl⟩
  obtain ⟨D, Jd, n, hDne, hJd, hicl⟩ := hH (withEmptyChain A) (withEmptyChain B) i ι v N hc0 J ((withEmptyChain_isStable_iff B J).2 hJ)
  have hJdq : ∀ d, A.F.IsAdmissibleIdeal A.space (Jd d) := fun d => (withEmptyChain_isStable_iff A _).1 (hJd d)
  have hpiece : ∀ d, B.F.IsAdmissibleIdeal B.space (mulIdeal (pullbackIdeal i A.space (Jd d)) (principalIdeal (monomial v d))) ∧
      B.IsDominatedAt (pullbackIdeal i A.space s) (mulIdeal (pullbackIdeal i A.space (Jd d)) (principalIdeal (monomial v d))) ζ := fun d =>
    ⟨(hL.model.qops hMB hXBo (hpullq _ (hJdq d)) (isAdmissibleIdeal_principalIdeal_monomial hF hC hc d)).1,
     ((hC.see.ops B _ _ _ hs' (hpullq _ (hJdq d)) (isAdmissibleIdeal_principalIdeal_monomial hF hC hc d) ζ hζt).1).2
      ⟨hsee_pull _ (hJdq d), hsee_mon d⟩⟩
  have hind : ∀ D' : Finset (ι → ℕ), D'.Nonempty → B.F.IsAdmissibleIdeal B.space (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) ∧
      B.IsDominatedAt (pullbackIdeal i A.space s) (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) ζ := by
    intro D' hD'
    induction hD' using Finset.Nonempty.cons_induction with
    | singleton a =>
      have e : ∀ R ∈ B.F.X, mulIdeal (pullbackIdeal i A.space (Jd a)) (principalIdeal (monomial v a)) R = monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v {a} Jd R :=
        fun R _ => (monomialIdealSum_singleton (A := withEmptyChain A) (B := withEmptyChain B) i v Jd R a).symm
      exact ⟨isAdmissibleIdeal_congr (hpiece a).1 e, (modelControlsIdealAt_congr e ζ).1 (hpiece a).2⟩
    | cons a D' h hne ih =>
      have e : ∀ R ∈ B.F.X, addIdeal (mulIdeal (pullbackIdeal i A.space (Jd a)) (principalIdeal (monomial v a))) (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) R =
          monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v (Finset.cons a D' h) Jd R :=
        fun R _ => (monomialIdealSum_cons (A := withEmptyChain A) (B := withEmptyChain B) i v Jd R a D' h).symm
      have hq := (hL.model.qops hMB hXBo (hpiece a).1 ih.1).2.1
      have hse := ((hC.see.ops B _ _ _ hs' (hpiece a).1 ih.1 ζ hζt).2.1) (hpiece a).2 ih.2
      exact ⟨isAdmissibleIdeal_congr hq e, (modelControlsIdealAt_congr e ζ).1 hse⟩
  obtain ⟨hHq, hHs⟩ := hind D hDne
  have hmq : B.F.IsAdmissibleIdeal B.space (principalIdeal ((∏ b, v b) ^ n)) := by
    have := isAdmissibleIdeal_principalIdeal_monomial hF hC hc (fun _ => n)
    unfold monomial at this
    rwa [Finset.prod_pow] at this
  have hJm := (hL.model.qops hMB hXBo hJ hmq).1
  have hse2 : B.IsDominatedAt (pullbackIdeal i A.space s) (mulIdeal J (principalIdeal ((∏ b, v b) ^ n))) ζ :=
    (controlsIdeal_iff_of_integralClosure_eq hL hC B hs' hHq hJm hicl hζt hGd).1 hHs
  exact (((hC.see.ops B _ _ _ hs' hJ hmq ζ hζt).1).1 hse2).1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
