import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialIdealSum
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem idealNorm_eq_of_integralClosure_eq (hL : CubeTowers.AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W)
    {I J : IdealSheaf vk K} (hI : IsCoherentIdealSheaf W I) (hJ : IsCoherentIdealSheaf W J) (h : ∀ R ∈ W, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R)) (w : SeminormPoint vk K)
    (hw : ∃ R ∈ W, w.HasCenter R) : idealNorm W I w = idealNorm W J w := by
  rw [← (hL.valuation_point.norm_ops (I := I) (J := I) hW hI hI hw).2.2.2.1,
    ← (hL.valuation_point.norm_ops (I := J) (J := J) hW hJ hJ hw).2.2.2.1]
  exact idealNorm_congr (fun R hR => h R hR) w

theorem sees_iff_of_integralClosure_eq (hL : CubeTowers.AlgebraicLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (A : LocalizedFrame vk) {s I J : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s)
    (hI : A.F.IsAdmissibleIdeal A.variety I) (hJ : A.F.IsAdmissibleIdeal A.variety J) (h : ∀ R ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (I R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (J R)) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (hGd : HasLogCoordinatesAtCenter A.F s w) : A.BoundsIdealAt s I w ↔ A.BoundsIdealAt s J w := by
  have hX : IsSeparatedVariety A.variety := A.F.var
  obtain ⟨R, hCn, hgood⟩ := hGd
  obtain ⟨η₁, hη₁, -, -, -, -, -, -, hB⟩ :=
    hC.ballPt A.K A.j A.F s A.pp hs w hw R hCn hgood 1 zero_le_one le_rfl
  have e1 : idealNorm A.F.X I w = idealNorm A.F.X J w := idealNorm_eq_of_integralClosure_eq hL hX hI.1 hJ.1 h w hw.2.2
  have e2 : supNormOnBall A.F s I 1 w = supNormOnBall A.F s J 1 w := by
    rw [← (hB I hI).1, ← (hB J hJ).1]; exact idealNorm_eq_of_integralClosure_eq hL hX hI.1 hJ.1 h η₁ hη₁.2.2
  show ModelBoundsIdealAt A.F s I w ↔ ModelBoundsIdealAt A.F s J w
  rw [(hC.num A.K A.j A.F s I hs hI w hw).1, (hC.num A.K A.j A.F s J hs hJ w hw).1, e2]
  rw [e1]

theorem isAdmissibleIdeal_principalIdeal_monomialValue (hF : CubeTowers.CubeFamilyProperties vk) (hC : CubeTowers.LogTaylorCalculus vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) (d : ι → ℕ) : B.F.IsAdmissibleIdeal B.variety (principalIdeal (monomialValue v d)) := by
  have hc0 := isCube_withEmptyChain hc
  have hst := hC.see.st (withEmptyChain B)
  have hva : ∀ a, (withEmptyChain B).IsStableIdeal (principalIdeal (v a)) := fun a => ((hF.cube_properties (withEmptyChain A) (withEmptyChain B) i ι v N hc0).2.2.2.2.2.1 a).1
  have hone : B.F.IsAdmissibleIdeal B.variety (principalIdeal (1 : B.K)) :=
    isAdmissibleIdeal_congr ((withEmptyChain_isStableIdeal_iff B _).1 hst.1) fun R _ => (principalIdeal_one R).symm
  have hpow : ∀ a (n : ℕ), B.F.IsAdmissibleIdeal B.variety (principalIdeal (v a ^ n)) := by
    intro a n
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih =>
      exact isAdmissibleIdeal_congr ((withEmptyChain_isStableIdeal_iff B _).1 ((hst.2.2 _ _ ((withEmptyChain_isStableIdeal_iff B _).2 ih) (hva a)).1))
        fun R _ => by rw [pow_succ]; exact idealMul_principalIdeal R _ _
  have hprod : ∀ s : Finset ι, B.F.IsAdmissibleIdeal B.variety (principalIdeal (∏ b ∈ s, v b ^ d b)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact hone
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isAdmissibleIdeal_congr ((withEmptyChain_isStableIdeal_iff B _).1 ((hst.2.2 _ _ ((withEmptyChain_isStableIdeal_iff B _).2 (hpow a (d a))) ((withEmptyChain_isStableIdeal_iff B _).2 ih)).1))
        fun R _ => idealMul_principalIdeal R _ _
  exact hprod Finset.univ

theorem isInvariantUnderUnitBalls_pullbackIdeal (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.CubeFamilyProperties vk) (hC : CubeTowers.LogTaylorCalculus vk) (hH : StableIdealHomogeneousComponents vk)
    (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N)
    (s : IdealSheaf vk A.K) (hs : A.F.IsAdmissibleIdeal A.variety s) (η : A.Point) (ζ : B.Point) (hζt : ζ ∈ B.F.tube B.variety)
    (hres : IsRestriction i ζ η) (hSA : IsInvariantUnderUnitBalls A s η) : IsInvariantUnderUnitBalls B (pullbackIdeal i A.variety s) ζ := by
  have hc0 := isCube_withEmptyChain hc
  have hcf0 := hF.cube_properties (withEmptyChain A) (withEmptyChain B) i ι v N hc0
  have hpullq : ∀ I : IdealSheaf vk A.K, A.F.IsAdmissibleIdeal A.variety I → B.F.IsAdmissibleIdeal B.variety (pullbackIdeal i A.variety I) := fun I hI =>
    (withEmptyChain_isStableIdeal_iff B _).1 (hcf0.2.2.2.1 I ((withEmptyChain_isStableIdeal_iff A I).2 hI))
  have hs' : B.F.IsAdmissibleIdeal B.variety (pullbackIdeal i A.variety s) := hpullq s hs
  have hGd : HasLogCoordinatesAtCenter B.F (pullbackIdeal i A.variety s) ζ := (hF.cubeGood A B i ι v N hc s hs ζ hζt η hres hSA.1).1
  refine ⟨hGd, fun J hJ => ?_⟩
  have hXB : IsSeparatedVariety B.variety := B.F.var
  have hXBo := isOpenSubspace_self hL.var hXB
  have hMB : B.F.IsAdmissibleBlowup B.variety := (hL.model.self B.F).1
  have hsee_pull : ∀ I : IdealSheaf vk A.K, A.F.IsAdmissibleIdeal A.variety I → B.BoundsIdealAt (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety I) ζ := fun I hI =>
    (hC.see.up (withEmptyChain A) (withEmptyChain B) i ι v N hc0 s I hs hI ζ hζt η hres hSA.1).2 (hSA.2 I hI)
  have hsee_mon : ∀ d : ι → ℕ, B.BoundsIdealAt (pullbackIdeal i A.variety s) (principalIdeal (monomialValue v d)) ζ := by
    intro d
    obtain ⟨R, hCn, -⟩ := id hGd
    refine hC.cn.pr_see B.pp hs' (isAdmissibleIdeal_principalIdeal_monomialValue hF hC hc d) hζt hGd ⟨R, hCn, monomialValue v d, ?_⟩
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom0⟩ := hCn.1
    apply Set.Subset.antisymm
    · apply span_subset_span_of_subset_span
      rintro x ⟨R1, -, hd1, hx⟩
      obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hx
      exact mem_span_singleton_iff.2 ⟨r, hd1.1 hr, rfl⟩
    · apply span_subset_span_of_subset_span
      rintro x rfl
      exact subset_span R _ ⟨R0, hR0, hdom0, subset_span R0 _ rfl⟩
  obtain ⟨D, Jd, n, hDne, hJd, hicl⟩ := hH (withEmptyChain A) (withEmptyChain B) i ι v N hc0 J ((withEmptyChain_isStableIdeal_iff B J).2 hJ)
  have hJdq : ∀ d, A.F.IsAdmissibleIdeal A.variety (Jd d) := fun d => (withEmptyChain_isStableIdeal_iff A _).1 (hJd d)
  have hpiece : ∀ d, B.F.IsAdmissibleIdeal B.variety (idealMul (pullbackIdeal i A.variety (Jd d)) (principalIdeal (monomialValue v d))) ∧
      B.BoundsIdealAt (pullbackIdeal i A.variety s) (idealMul (pullbackIdeal i A.variety (Jd d)) (principalIdeal (monomialValue v d))) ζ := fun d =>
    ⟨(hL.model.qops hMB hXBo (hpullq _ (hJdq d)) (isAdmissibleIdeal_principalIdeal_monomialValue hF hC hc d)).1,
     ((hC.see.ops B _ _ _ hs' (hpullq _ (hJdq d)) (isAdmissibleIdeal_principalIdeal_monomialValue hF hC hc d) ζ hζt).1).2
      ⟨hsee_pull _ (hJdq d), hsee_mon d⟩⟩
  have hind : ∀ D' : Finset (ι → ℕ), D'.Nonempty → B.F.IsAdmissibleIdeal B.variety (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) ∧
      B.BoundsIdealAt (pullbackIdeal i A.variety s) (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) ζ := by
    intro D' hD'
    induction hD' using Finset.Nonempty.cons_induction with
    | singleton a =>
      have e : ∀ R ∈ B.F.X, idealMul (pullbackIdeal i A.variety (Jd a)) (principalIdeal (monomialValue v a)) R = monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v {a} Jd R :=
        fun R _ => (monomialIdealSum_singleton (A := withEmptyChain A) (B := withEmptyChain B) i v Jd R a).symm
      exact ⟨isAdmissibleIdeal_congr (hpiece a).1 e, (modelBoundsIdealAt_congr e ζ).1 (hpiece a).2⟩
    | cons a D' h hne ih =>
      have e : ∀ R ∈ B.F.X, idealAdd (idealMul (pullbackIdeal i A.variety (Jd a)) (principalIdeal (monomialValue v a))) (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) R =
          monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v (Finset.cons a D' h) Jd R :=
        fun R _ => (monomialIdealSum_cons (A := withEmptyChain A) (B := withEmptyChain B) i v Jd R a D' h).symm
      have hq := (hL.model.qops hMB hXBo (hpiece a).1 ih.1).2.1
      have hse := ((hC.see.ops B _ _ _ hs' (hpiece a).1 ih.1 ζ hζt).2.1) (hpiece a).2 ih.2
      exact ⟨isAdmissibleIdeal_congr hq e, (modelBoundsIdealAt_congr e ζ).1 hse⟩
  obtain ⟨hHq, hHs⟩ := hind D hDne
  have hmq : B.F.IsAdmissibleIdeal B.variety (principalIdeal ((∏ b, v b) ^ n)) := by
    have := isAdmissibleIdeal_principalIdeal_monomialValue hF hC hc (fun _ => n)
    unfold monomialValue at this; rwa [Finset.prod_pow] at this
  have hJm := (hL.model.qops hMB hXBo hJ hmq).1
  have hse2 : B.BoundsIdealAt (pullbackIdeal i A.variety s) (idealMul J (principalIdeal ((∏ b, v b) ^ n))) ζ :=
    (sees_iff_of_integralClosure_eq hL hC B hs' hHq hJm hicl hζt hGd).1 hHs
  exact (((hC.see.ops B _ _ _ hs' hJ hmq ζ hζt).1).1 hse2).1

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
