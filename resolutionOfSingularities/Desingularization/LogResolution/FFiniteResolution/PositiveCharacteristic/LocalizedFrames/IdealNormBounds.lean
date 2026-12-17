import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.EquivalenceCongr
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChart
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace PointwiseLogOrderReductionSucc
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_image_span (i : K →ₐ[k] K') {R : Subalgebra k K} {R0 : Subalgebra k K'} (h : R.map i ≤ R0) (P : Set K) :
    Submodule.span R0 (i '' (Submodule.span R P : Set K)) = Submodule.span R0 (i '' P) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | smul r x _ a =>
      have hr : i r ∈ R0 := h ⟨r, r.2, rfl⟩
      have := Submodule.smul_mem (Submodule.span R0 (i '' P)) (⟨i r, hr⟩ : R0) a
      simpa [Subalgebra.smul_def, map_mul] using this
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem pullbackIdeal_mulIdeal (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R0 : Subalgebra k K'}
    (hl : BirationalSubalgebras.IsLocalSubalgebra R0) (I g : IdealSheaf k K) : pullbackIdeal i X (mulIdeal I g) R0 = mulIdeal (pullbackIdeal i X I) (pullbackIdeal i X g) R0 := by
  by_cases h : ∃ R ∈ X, Dominates R0 (R.map i)
  · obtain ⟨R, hR, hd⟩ := h
    have e1 := BallFamilies.ExistsUniqueCenterOfMemMonomialCube.pullbackIdeal_eq_spanIn_image_of_dominates L.var i hX hR hl hd (mulIdeal I g)
    have e2 := BallFamilies.ExistsUniqueCenterOfMemMonomialCube.pullbackIdeal_eq_spanIn_image_of_dominates L.var i hX hR hl hd I
    have e3 := BallFamilies.ExistsUniqueCenterOfMemMonomialCube.pullbackIdeal_eq_spanIn_image_of_dominates L.var i hX hR hl hd g
    rw [e1]
    show _ = spanIn R0 {f | ∃ a ∈ pullbackIdeal i X I R0, ∃ b ∈ pullbackIdeal i X g R0, f = a * b}
    rw [e2, e3]
    show spanIn R0 (i '' spanIn R {f | ∃ a ∈ I R, ∃ b ∈ g R, f = a * b}) = _
    unfold spanIn
    rw [span_image_span i hd.1]
    have hP : i '' {f | ∃ a ∈ I R, ∃ b ∈ g R, f = a * b} = (i '' I R) * (i '' g R) := by
      ext x; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_mul]; constructor
      · rintro ⟨f, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨i a, ⟨a, ha, rfl⟩, i b, ⟨b, hb, rfl⟩, (map_mul i a b).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul i a b⟩
    have hQ : {f | ∃ a ∈ (Submodule.span R0 (i '' I R) : Set K'), ∃ b ∈ (Submodule.span R0 (i '' g R) : Set K'),
        f = a * b} = (Submodule.span R0 (i '' I R) : Set K') * (Submodule.span R0 (i '' g R) : Set K') := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_mul]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [hP, hQ, ← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span]
  · push_neg at h
    have e : ∀ J : IdealSheaf k K, pullbackIdeal i X J R0 = spanIn R0 ∅ := fun J => by
      unfold pullbackIdeal; congr 1; ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R, hR, hd, -⟩; exact h R hR hd
    rw [e (mulIdeal I g)]
    show _ = spanIn R0 {f | ∃ a ∈ pullbackIdeal i X I R0, ∃ b ∈ pullbackIdeal i X g R0, f = a * b}
    rw [e I, e g]
    unfold spanIn
    have : {f | ∃ a ∈ (Submodule.span R0 (∅ : Set K') : Set K'), ∃ b ∈ (Submodule.span R0 (∅ : Set K') : Set K'),
        f = a * b} = {0} := by
      ext x; simp only [Submodule.span_empty, Submodule.bot_coe, Set.mem_singleton_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, rfl, b, rfl, rfl⟩; simp
      · rintro rfl; exact ⟨0, rfl, 0, rfl, by simp⟩
    rw [this]; simp
end

theorem pullback_pullbackIdeal_mulIdeal (L : CommutativeAlgebraHypotheses k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (I g : IdealSheaf k A.K) :
    pullback B.space (pullbackIdeal i A.space (mulIdeal I g)) = pullback B.space (mulIdeal (pullbackIdeal i A.space I) (pullbackIdeal i A.space g)) := by
  funext R
  unfold pullback
  have e : ∀ R0 ∈ B.space, pullbackIdeal i A.space (mulIdeal I g) R0 = mulIdeal (pullbackIdeal i A.space I) (pullbackIdeal i A.space g) R0 := fun R0 h0 => by
    obtain ⟨Ac, -, hR0, -⟩ := L.var.pt B.F.var h0
    exact pullbackIdeal_mulIdeal L i A.F.var ((L.base.spec_iff).1 hR0).1 I g
  congr 1; ext f
  constructor <;> rintro ⟨R0, h0, hd, hf⟩ <;> refine ⟨R0, h0, hd, ?_⟩
  · rwa [← e R0 h0]
  · rwa [e R0 h0]

theorem powIdeal_succ {K : Type u} [Field K] [Algebra k K] (s : IdealSheaf k K) (d : ℕ) : powIdeal s (d + 1) = mulIdeal (powIdeal s d) s := by
  funext R
  unfold powIdeal mulIdeal spanIn
  rw [pow_succ]
  conv_lhs => rw [← Submodule.span_eq ((Submodule.span R (s R)) ^ d)]
  rw [Submodule.span_mul_span]
  congr 2
  ext x; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem isPrincipalAt_pullback_powIdeal_zero {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} (s s₂ : IdealSheaf k K) {y : Subalgebra k K}
    (hy : y ∈ normalizedBlowup X s₂) : IsPrincipalAt (pullback X (powIdeal s 0)) y := by
  refine ⟨1, ?_⟩
  obtain ⟨R, hR, j, -, -, A, -, -, hd⟩ := hy
  unfold pullback spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R', -, hd', hf⟩
    have hf' : f ∈ R' := by
      simp only [powIdeal, pow_zero] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hf
      exact r.2
    exact Submodule.mem_span_singleton.2 ⟨⟨f, hd'.1 hf'⟩, by simp [Subalgebra.smul_def]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span ⟨R, hR, hd, ?_⟩
    simp only [powIdeal, pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩

theorem isPrincipalAt_pullback_powIdeal (Cc : OrderCalculus k) (A : LocalizedFrame k) {s s₂ : IdealSheaf k A.K} (hs : A.IsStable s) (hs₂ : A.IsStable s₂) {y : Subalgebra k A.K}
    (hy : y ∈ normalizedBlowup A.space s₂) (h : IsPrincipalAt (pullback A.space s) y) : ∀ d, IsPrincipalAt (pullback A.space (powIdeal s d)) y
  | 0 => isPrincipalAt_pullback_powIdeal_zero s s₂ hy
  | d + 1 => by
    rw [powIdeal_succ]
    exact (Cc.cn.pr_mul hs₂.1 (((Cc.see.st A).2.2 s s hs hs).2.2 d).1 hs.1 hy).2 ⟨isPrincipalAt_pullback_powIdeal Cc A hs hs₂ hy h d, h⟩

theorem exists_finite_span_eq (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W)
    (hJ : IsCoherentIdeal W J) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ J R = spanIn R T := by
  obtain ⟨Ac, hA, hRA, hsub⟩ := L.var.pt hW hR
  obtain ⟨S, hS, hSA, ⟨f, hf, -⟩, hJS⟩ := hJ Ac hA hsub
  have hAR : Ac ≤ R := ((L.base.spec_iff).1 hRA).2.1
  exact ⟨S, hS, ⟨f, hf⟩, fun x hx => hAR (hSA hx), hJS R hRA⟩

theorem idealNorm_mono (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J J' : IdealSheaf k K}
    (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) (hJ' : IsCoherentIdeal W J') (hsub : ∀ R ∈ W, J R ⊆ J' R) {w : GlobalPresentations.SeminormPoint k K}
    {R : Subalgebra k K} (hR : R ∈ W) (hc : w.HasCenterOn R) : idealNorm W J w ≤ idealNorm W J' w := by
  obtain ⟨T, hT, hTn, hTR, hJT⟩ := exists_finite_span_eq L hW hJ hR
  obtain ⟨T', hT', hTn', hTR', hJT'⟩ := exists_finite_span_eq L hW hJ' hR
  obtain ⟨⟨g, hg, he⟩, -⟩ := L.valuation_point.norm hW hR hc hT hTn hTR hJT
  have := (L.valuation_point.norm hW hR hc hT' hTn' hTR' hJT').2 g (hsub R hR (by rw [hJT]; exact Submodule.subset_span hg))
  rw [he]; exact this

theorem exists_exp_neg_one_pow_le_idealNorm (L : CommutativeAlgebraHypotheses k) (Cc : OrderCalculus k) (A : LocalizedFrame k) {a : IdealSheaf k A.K} (ha : A.IsStable a) :
    ∃ M₀ : ℕ, ∀ w ∈ A.F.normalizedTube, Real.exp (-1) ^ M₀ ≤ A.idealNorm a w := by
  have hπ : A.IsStable A.F.π := (Cc.see.st A).2.1
  obtain ⟨M₀, hM₀⟩ := L.model.piPow A.K A.j A.F a ha.1
  refine ⟨M₀, fun w hw => ?_⟩
  obtain ⟨R, hR, hc⟩ := hw.1.2.2
  have hpow : A.IsStable (powIdeal A.F.π M₀) := ((Cc.see.st A).2.2 _ _ hπ hπ).2.2 M₀
  have e : A.idealNorm A.F.π w = Real.exp (-1) := hw.2
  calc Real.exp (-1) ^ M₀ = A.idealNorm A.F.π w ^ M₀ := by rw [e]
    _ = A.idealNorm (powIdeal A.F.π M₀) w := ((L.valuation_point.norm_ops A.F.var hπ.1.1 hπ.1.1 ⟨R, hR, hc⟩).2.2.1 M₀).symm
    _ ≤ A.idealNorm a w := idealNorm_mono L A.F.var hpow.1.1 ha.1.1 (fun R' hR' => hM₀ M₀ le_rfl R' hR') hR hc

theorem idealNorm_le_one (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {a : IdealSheaf k A.K} (ha : A.IsStable a) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    A.idealNorm a w ≤ 1 := by
  obtain ⟨R, hR, hc⟩ := hw.2.2
  exact (L.valuation_point.norm_ops A.F.var ha.1.1 ha.1.1 ⟨R, hR, hc⟩).2.2.2.2.2.1

theorem idealNorm_nonneg (L : CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {a : IdealSheaf k A.K} (ha : A.IsStable a) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    0 ≤ A.idealNorm a w := by
  obtain ⟨R, hR, hc⟩ := hw.2.2
  exact (L.valuation_point.norm_ops A.F.var ha.1.1 ha.1.1 ⟨R, hR, hc⟩).2.2.2.2.1

theorem le_of_pow_mul_eq_of_le {g nb na e : ℝ} {M : ℕ} (hM : 0 < M) (g0 : 0 ≤ g) (g1 : g ≤ 1) (nb0 : 0 ≤ nb) (nb1 : nb ≤ 1)
    (he : g ^ M * nb = na) (hna : e ≤ na) : e ≤ g := by
  have h1 : g ^ M ≤ g := pow_le_of_le_one g0 g1 hM.ne'
  have h2 : g ^ M * nb ≤ g ^ M := mul_le_of_le_one_right (pow_nonneg g0 _) nb1
  linarith

theorem isStableIdeal_of_appendsBallFamily {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {V : BirationalSpace k A.K} {C : TorusVarietyWithBoundary k B.K B.j}
    {c c' : PresentationChain C C.X} (h : AppendsBallFamily (A := A) i T V c c') {J : IdealSheaf k B.K} (hJ : c'.IsStableIdeal C.X J) :
    c.IsStableIdeal C.X J := by
  obtain ⟨m', e, -⟩ := h
  exact ⟨hJ.1, fun m hm => hJ.2 m (by rw [e]; exact List.mem_append_left _ hm)⟩
end PointwiseLogOrderReductionSucc
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
