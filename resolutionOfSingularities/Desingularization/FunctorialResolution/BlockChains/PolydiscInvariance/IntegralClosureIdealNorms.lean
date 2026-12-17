import Desingularization.SemistableReduction.PolydiscInvariance.IntegralClosureIdealNorms
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.HomogeneousMonomialIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.idealNorm_eq_of_integralClosureIdeal_eq (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {I J : Desingularization.LogRegularModels.IdealSheaf k K} (hI : Desingularization.LogRegularModels.IsCoherentIdeal W I) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) (h : ∀ R ∈ W, Desingularization.LogRegularModels.integralClosureIdeal R (I R) = Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (w : Desingularization.LogRegularModels.SeminormPoint k K)
    (hw : ∃ R ∈ W, w.HasCenter R) : Desingularization.LogRegularModels.idealNorm W I w = Desingularization.LogRegularModels.idealNorm W J w := by
  rw [← (hL.valuation_point.norm_ops (I := I) (J := I) hW hI hI hw).2.2.2.1,
    ← (hL.valuation_point.norm_ops (I := J) (J := J) hW hJ hJ hw).2.2.2.1]
  exact idealNorm_congr (fun R hR => h R hR) w

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.modelBoundsTaylorNorm_iff_of_integralClosureIdeal_eq (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s I J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s)
    (hI : A.F.IsAdmissibleIdeal A.space I) (hJ : A.F.IsAdmissibleIdeal A.space J) (h : ∀ R ∈ A.space, Desingularization.LogRegularModels.integralClosureIdeal R (I R) = Desingularization.LogRegularModels.integralClosureIdeal R (J R)) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hGd : IsLogRegularAtCenterOnBlowup A.F s w) : A.ModelBoundsTaylorNorm s I w ↔ A.ModelBoundsTaylorNorm s J w := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  obtain ⟨R, hCn, hgood⟩ := hGd
  obtain ⟨η₁, hη₁, -, -, -, -, -, -, hB⟩ :=
    hC.ballPt A.K A.j A.F s A.pp hs w hw R hCn hgood 1 zero_le_one le_rfl
  have e1 : Desingularization.LogRegularModels.idealNorm A.F.X I w = Desingularization.LogRegularModels.idealNorm A.F.X J w := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.idealNorm_eq_of_integralClosureIdeal_eq hL hX hI.1 hJ.1 h w hw.2.2
  have e2 : ballSup A.F s I 1 w = ballSup A.F s J 1 w := by
    rw [← (hB I hI).1, ← (hB J hJ).1]
    exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.idealNorm_eq_of_integralClosureIdeal_eq hL hX hI.1 hJ.1 h η₁ hη₁.2.2
  show ModelBoundsTaylorNorm A.F s I w ↔ ModelBoundsTaylorNorm A.F s J w
  rw [(hC.num A.K A.j A.F s I hs hI w hw).1, (hC.num A.K A.j A.F s J hs hJ w hw).1, e2]
  rw [e1]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isAdmissibleIdeal_principalIdeal_monomial (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (d : ι → ℕ) : B.F.IsAdmissibleIdeal B.space (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v d)) := by
  have hc0 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isCube_extendedFrame hc
  have hst := hC.see.st (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B)
  have hva : ∀ a, (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B).IsStable (principalIdeal (v a)) := fun a =>
    ((hF.cubeProperties (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i ι v N hc0).2.2.2.2.2.1 a).1
  have hone : B.F.IsAdmissibleIdeal B.space (principalIdeal (1 : B.K)) :=
    isAdmissibleIdeal_congr ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff B _).1 hst.1) fun R _ => (principalIdeal_one_apply R).symm
  have hpow : ∀ a (n : ℕ), B.F.IsAdmissibleIdeal B.space (principalIdeal (v a ^ n)) := by
    intro a n
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih =>
      exact isAdmissibleIdeal_congr ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff B _).1 ((hst.2.2 _ _ ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff B _).2 ih) (hva a)).1))
        fun R _ => by rw [pow_succ]; exact mulIdeal_principalIdeal_apply R _ _
  have hprod : ∀ s : Finset ι, B.F.IsAdmissibleIdeal B.space (principalIdeal (∏ b ∈ s, v b ^ d b)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact hone
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isAdmissibleIdeal_congr
        ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff B _).1 ((hst.2.2 _ _ ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff B _).2 (hpow a (d a))) ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff B _).2 ih)).1))
        fun R _ => mulIdeal_principalIdeal_apply R _ _
  exact hprod Finset.univ

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isInvariantUnderUnitBall_pullAlong_of_isCube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hH : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents k)
    (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N)
    (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (hs : A.F.IsAdmissibleIdeal A.space s) (η : A.Point) (ζ : B.Point) (hζt : ζ ∈ B.F.tube B.space)
    (hres : IsRestriction i ζ η) (hSA : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall A s η) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall B (pullAlong i A.space s) ζ := by
  have hc0 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isCube_extendedFrame hc
  have hcf0 := hF.cubeProperties (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i ι v N hc0
  have hpullq : ∀ I : Desingularization.LogRegularModels.IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space I → B.F.IsAdmissibleIdeal B.space (pullAlong i A.space I) := fun I hI =>
    (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff B _).1 (hcf0.2.2.2.1 I ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff A I).2 hI))
  have hs' : B.F.IsAdmissibleIdeal B.space (pullAlong i A.space s) := hpullq s hs
  have hGd : IsLogRegularAtCenterOnBlowup B.F (pullAlong i A.space s) ζ := (hF.cubeGood A B i ι v N hc s hs ζ hζt η hres hSA.1).1
  refine ⟨hGd, fun J hJ => ?_⟩
  have hXB : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hXBo := isOpenSubspace_self hL.var hXB
  have hMB : B.F.IsNormalizedBlowupModel B.space := (hL.model.self B.F).1
  have hsee_pull : ∀ I : Desingularization.LogRegularModels.IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space I → B.ModelBoundsTaylorNorm (pullAlong i A.space s) (pullAlong i A.space I) ζ :=
    fun I hI => (hC.see.up (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i ι v N hc0 s I hs hI ζ hζt η hres hSA.1).2 (hSA.2 I hI)
  have hsee_mon : ∀ d : ι → ℕ, B.ModelBoundsTaylorNorm (pullAlong i A.space s) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v d)) ζ := by
    intro d
    obtain ⟨R, hCn, -⟩ := id hGd
    refine hC.cn.pr_see B.pp hs' (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isAdmissibleIdeal_principalIdeal_monomial hF hC hc d) hζt hGd ⟨R, hCn, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v d, ?_⟩
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom0⟩ := hCn.1
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset
      rintro x ⟨R1, -, hd1, hx⟩
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hx
      exact mem_spanIn_singleton.2 ⟨r, hd1.1 hr, rfl⟩
    · apply spanIn_subset_spanIn_of_subset
      rintro x rfl
      exact subset_spanIn R _ ⟨R0, hR0, hdom0, subset_spanIn R0 _ rfl⟩
  obtain ⟨D, Jd, n, hDne, hJd, hicl⟩ := hH (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i ι v N hc0 J ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff B J).2 hJ)
  have hJdq : ∀ d, A.F.IsAdmissibleIdeal A.space (Jd d) := fun d => (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff A _).1 (hJd d)
  have hpiece : ∀ d, B.F.IsAdmissibleIdeal B.space (mulIdeal (pullAlong i A.space (Jd d)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v d))) ∧
      B.ModelBoundsTaylorNorm (pullAlong i A.space s) (mulIdeal (pullAlong i A.space (Jd d)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v d))) ζ := fun d =>
    ⟨(hL.model.qops hMB hXBo (hpullq _ (hJdq d)) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isAdmissibleIdeal_principalIdeal_monomial hF hC hc d)).1,
     ((hC.see.ops B _ _ _ hs' (hpullq _ (hJdq d)) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isAdmissibleIdeal_principalIdeal_monomial hF hC hc d) ζ hζt).1).2
      ⟨hsee_pull _ (hJdq d), hsee_mon d⟩⟩
  have hind : ∀ D' : Finset (ι → ℕ), D'.Nonempty → B.F.IsAdmissibleIdeal B.space (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i v D' Jd) ∧
      B.ModelBoundsTaylorNorm (pullAlong i A.space s) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i v D' Jd) ζ := by
    intro D' hD'
    induction hD' using Finset.Nonempty.cons_induction with
    | singleton a =>
      have e : ∀ R ∈ B.F.X, mulIdeal (pullAlong i A.space (Jd a)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v a)) R =
          _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i v {a} Jd R :=
        fun R _ => (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.homogeneousIdeal_singleton_apply (A := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (B := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i v Jd R a).symm
      exact ⟨isAdmissibleIdeal_congr (hpiece a).1 e, (modelBoundsTaylorNorm_congr e ζ).1 (hpiece a).2⟩
    | cons a D' h hne ih =>
      have e : ∀ R ∈ B.F.X, addIdeal (mulIdeal (pullAlong i A.space (Jd a)) (principalIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial v a)))
          (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i v D' Jd) R =
          _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i v (Finset.cons a D' h) Jd R :=
        fun R _ => (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.homogeneousIdeal_cons_apply (A := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (B := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i v Jd R a D' h).symm
      have hq := (hL.model.qops hMB hXBo (hpiece a).1 ih.1).2.1
      have hse := ((hC.see.ops B _ _ _ hs' (hpiece a).1 ih.1 ζ hζt).2.1) (hpiece a).2 ih.2
      exact ⟨isAdmissibleIdeal_congr hq e, (modelBoundsTaylorNorm_congr e ζ).1 hse⟩
  obtain ⟨hHq, hHs⟩ := hind D hDne
  have hmq : B.F.IsAdmissibleIdeal B.space (principalIdeal ((∏ b, v b) ^ n)) := by
    have := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isAdmissibleIdeal_principalIdeal_monomial hF hC hc (fun _ => n)
    unfold _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.monomial at this
    rwa [Finset.prod_pow] at this
  have hJm := (hL.model.qops hMB hXBo hJ hmq).1
  have hse2 : B.ModelBoundsTaylorNorm (pullAlong i A.space s) (mulIdeal J (principalIdeal ((∏ b, v b) ^ n))) ζ :=
    (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.modelBoundsTaylorNorm_iff_of_integralClosureIdeal_eq hL hC B hs' hHq hJm hicl hζt hGd).1 hHs
  exact (((hC.see.ops B _ _ _ hs' hJ hmq ζ hζt).1).1 hse2).1

end Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
