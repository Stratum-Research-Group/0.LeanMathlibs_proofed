import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.ScaledSubstitution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace GoodIdealOnSquareExists
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_det_jacobian_of_isTranslationBall {σ : Type} [Fintype σ] [DecidableEq σ] {q : PowerSeriesHom k K σ} {s : σ → K} {ε : σ → Bool}
    (hb : IsTranslationBall k q s ε) (R : Subalgebra k K) :
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (id l) 1)
      (if ε i then C (s i)⁻¹ * q (s i) else q (s i)))) := by
  have hm : (Matrix.of fun i l => coeff (Finsupp.single (id l) 1)
      (if ε i then C (s i)⁻¹ * q (s i) else q (s i))) = (1 : Matrix σ σ K) := by
    ext i l
    have ht := hb.2.2.2.1 i
    simp only [Matrix.of_apply, id, Matrix.one_apply]
    by_cases he : ε i = true
    · rw [if_pos he, ht, if_pos he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hb.2.2.2.2 i he), map_one, one_mul,
        one_mul, map_add, coeff_one, coeff_X]
      by_cases hil : i = l
      · subst hil; simp
      · rw [if_neg hil, if_neg (by intro h; exact (Finsupp.single_ne_zero.2 one_ne_zero) h),
          if_neg (by intro h; exact hil ((Finsupp.single_left_inj one_ne_zero).1 h).symm)]
        simp
    · rw [if_neg he, ht, if_neg he, map_one, one_mul, map_add, coeff_C, coeff_X]
      by_cases hil : i = l
      · subst hil; simp
      · rw [if_neg hil, if_neg (by intro h; exact (Finsupp.single_ne_zero.2 one_ne_zero) h),
          if_neg (by intro h; exact hil ((Finsupp.single_left_inj one_ne_zero).1 h).symm)]
        simp
  rw [hm, Matrix.det_one]
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem hasCoeffsIn_radicalIn_rescaleComp (hSA : PowerSeriesMapProperties k) {A : LocalizedFrame k} {x y : Subalgebra k A.K} {p v : A.K} {σ : Type} (τ : PowerSeriesHom k A.K σ)
    (hkx : Preserves (rescaleComp v τ) (x : Set A.K)) (hyx : y ≤ x) (hv : v ∈ x) (hpx : p ∈ x)
    (hπx : A.boundaryIdeal x = spanIn x {p}) (hτp : HasCoeffsIn (spanIn y {p}) (τ p)) :
    ∀ f ∈ A.boundaryIdeal x, HasCoeffsIn (radicalIn x (A.boundaryIdeal x)) (rescaleComp v τ f) := by
  intro f hf
  rw [hπx] at hf
  obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 hf
  have hp' : HasCoeffsIn (spanIn x {p}) (rescaleComp v τ p) := by
    intro d
    rw [rescaleComp_apply, rescaleFamily, coeff_rescale_const]
    obtain ⟨b, hb, hbd⟩ := mem_spanIn_singleton.1 (hτp d)
    rw [hbd, mem_spanIn_singleton]
    exact ⟨v ^ d.degree * b, x.mul_mem (x.pow_mem hv _) (hyx hb), by ring⟩
  intro d
  rw [map_mul]
  have h1 := hSA.coefIn_mul (R := x) (S := {p}) (hkx a ha) hp' d
  have hsub : spanIn x {p} ⊆ x := spanIn_subset (Set.singleton_subset_iff.2 hpx)
  rw [hπx]
  exact mem_radicalIn_of_mem_spanIn (by rw [spanIn_spanIn]; exact hsub) (by rw [spanIn_spanIn]; exact h1)

end GoodIdealOnSquareExists

open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists in
theorem logBallCriterion_of_rhoCriteria (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFC : BallAppending.FamilyHypotheses k)
    (hSm : BallFamilies.LogSubmersiveOfLogJacobianUnit k) (hR : RhoCriteria k) : LogBallCriterion k := by
  intro A t W z x y σ _ q s ε m₁ m₂ ht hW hz hx hy hgx hgy hxy hball hqy hs hsc hm₁ hm₂ hv hkx hvis
  classical
  obtain ⟨M, hM, hvis⟩ := hvis
  have hSA := hFC.seriesExpansion_exists
  obtain ⟨R₁, p, -, -, hR₁, hdy, hp, hpR, hpU, -⟩ := exists_blowupChart_of_isCenterOnModel hL A.pp ht hz hy hy ⟨le_rfl, subset_rfl⟩
  have hp0 : p ≠ 0 := hpU.2.1
  have hyPt : IsPoint y := isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyL : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxL : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hdx : Dominates x R₁ := dominates_trans hxy hdy
  have hπy : A.boundaryIdeal y = spanIn y {p} := pullback_eq_spanIn_singleton hL hR₁ hp hyL hdy
  have hπx : A.boundaryIdeal x = spanIn x {p} := pullback_eq_spanIn_singleton hL hR₁ hp hxL hdx
  have hpy : p ∈ y := hdy.1 hpR
  have hpx : p ∈ x := hdx.1 hpR
  have hpMy : p ∈ monomials A.boundaryIdeal y := (mem_monomials_pullback_iff hL hR₁ hp hyL hdy).2 ⟨hpy, hp0, self_mem_radicalIn hpy⟩
  have hπsub : A.boundaryIdeal y ⊆ y := by rw [hπy]; exact spanIn_subset (Set.singleton_subset_iff.2 hpy)
  have hπne : ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := ⟨p, by rw [hπy]; exact subset_spanIn _ _ rfl, hp0⟩
  have hπxsub : A.boundaryIdeal x ⊆ x := by rw [hπx]; exact spanIn_subset (Set.singleton_subset_iff.2 hpx)
  have hπxne : ∃ f ∈ A.boundaryIdeal x, f ≠ 0 := ⟨p, by rw [hπx]; exact subset_spanIn _ _ rfl, hp0⟩
  obtain ⟨c⟩ := hgy
  obtain ⟨τ₀, hτ₀m, hτ₀t, -⟩ := (hL.taylorPt A.K A.boundaryIdeal y hyPt c).1 1
  have hqrad : ∀ f ∈ A.boundaryIdeal y, HasCoeffsIn (radicalIn y (A.boundaryIdeal y)) (q f) := by
    intro f hf
    rw [hπy] at hf
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.1 hf
    obtain ⟨u, hu, -, hqp⟩ := hsc p hpMy
    have h1 : HasCoeffsIn (spanIn y {p}) (q p) := by
      intro d; rw [hqp, coeff_C_mul, mem_spanIn_singleton]; exact ⟨coeff d u, hu d, by ring⟩
    intro d
    rw [map_mul]
    have h2 := hSA.coefIn_mul (R := y) (S := {p}) (hqy a ha) h1 d
    rw [hπy]
    exact mem_radicalIn_of_mem_spanIn (by rw [spanIn_spanIn]; exact spanIn_subset (Set.singleton_subset_iff.2 hpy))
      (by rw [spanIn_spanIn]; exact h2)
  let S₀ : SeriesExpansion A.K := ⟨σ, inferInstance, fun f => q f⟩
  have hLS : IsLogSubmersive A.boundaryIdeal y S₀ :=
    hSm A.boundaryIdeal y S₀ q s ε id hyPt ⟨c⟩ hπsub hπne (fun f => rfl) hball.1 hqy hqrad hball.2.2.1 hs (isUnitIn_det_jacobian_of_isTranslationBall hball y)
  obtain ⟨⟨g, hg, hqg⟩, -, hLS'⟩ := hFC.taylorSubstitutionOfLogSubmersive A.boundaryIdeal y c τ₀ hyPt hπsub hπne hτ₀m hτ₀t S₀ q (fun f => rfl)
    hball.1 hqy hqrad
  obtain ⟨⟨g', hg', hτg'⟩, -⟩ := hLS' hLS
  haveI : Finite S₀.σ := S₀.fin
  set v := m₁ / m₂ with hvdef
  have hv0 : v ≠ 0 := div_ne_zero hm₁.2.1 hm₂.2.1
  have hyx : y ≤ x := hxy.1
  have hg'X : HasZeroConstantCoeffIn (x : Set A.K) g' := fun i => ⟨fun d => hyx ((hg' i).1 d), (hg' i).2⟩
  have hgX : HasZeroConstantCoeffIn (x : Set A.K) g := fun i => ⟨fun d => hyx ((hg i).1 d), (hg i).2⟩
  have hτ'q : ∀ f, rescaleComp v τ₀ f = subst (scaledSubst v g') (rescaleComp v q f) := by
    intro f
    rw [rescaleComp_apply, rescaleComp_apply, rescaleFamily, rescaleFamily, hτg' f, rescale_subst_eq_subst_scaledSubst hv0 g' (fun i => (hg' i).2)]
  have hqτ : ∀ f, rescaleComp v q f = subst (scaledSubst v g) (rescaleComp v τ₀ f) := by
    intro f
    rw [rescaleComp_apply, rescaleComp_apply, rescaleFamily, rescaleFamily, hqg f, rescale_subst_eq_subst_scaledSubst hv0 g (fun i => (hg i).2)]
  have hkq : Preserves (rescaleComp v q) (x : Set A.K) := fun f hf d => by rw [rescaleComp_apply]; exact hkx f hf d
  have hkτ : Preserves (rescaleComp v τ₀) (x : Set A.K) := by
    intro f hf d
    have h1 := hSA.coefIn_subst (R := x) (S := (x : Set A.K)) (hasZeroConstantCoeffIn_scaledSubst hv hv0 hg'X)
      (by rw [spanIn_self]; exact hkq f hf) d
    rw [spanIn_self] at h1
    rw [hτ'q]; exact h1
  have hτp : HasCoeffsIn (spanIn y {p}) (τ₀ p) := hasCoeffsIn_spanIn_apply_generator hL hSA hyPt hπsub c τ₀ hτ₀m hτ₀t hπy hp0
  have hradx := hasCoeffsIn_radicalIn_rescaleComp hSA τ₀ hkτ hyx hv hpx hπx hτp
  have hscx : ∀ m ∈ monomials A.boundaryIdeal x, IsUnitMultiple (x : Set A.K) (rescaleComp v τ₀) m := fun m hm =>
    hFC.keep.kmono (rescaleComp v τ₀) (isConstantCoeffSection_rescaleComp v τ₀ hτ₀m) hxPt hkτ hπxsub hπxne hradx hm.1 hm.2.1 hm.2.2
  have hnux := hL.base.nonU_add hxL
  have hhs : HasSubst (scaledSubst v g) := hasSubst_of_constantCoeff_zero (fun i => (hasZeroConstantCoeffIn_scaledSubst hv hv0 hgX i).2)
  have hvisτ : MovesVisibly x M (rescaleFamily (fun _ => v) τ₀) := by
    by_contra hn
    have hnu : ∀ e, e ≠ 0 → ∀ f ∈ x, ¬ IsUnitIn x (coeff e (rescaleComp v τ₀ f)) := fun e he f hf hu =>
      hn ⟨e, he, Or.inl ⟨f, hf, by rwa [← rescaleComp_apply]⟩⟩
    have hnm : ∀ e, e ≠ 0 → ∀ m ∈ M, ¬ IsUnitIn x (coeff e (rescaleComp v τ₀ m) / m) := fun e he m hm hu =>
      hn ⟨e, he, Or.inr ⟨m, hm, by rwa [← rescaleComp_apply]⟩⟩
    obtain ⟨d, hd, hc⟩ := hvis
    rcases hc with ⟨f, hf, hu⟩ | ⟨m, hm, hu⟩
    · rw [← rescaleComp_apply, hqτ f] at hu
      exact (coeff_subst_mem_nonunits hSA hnux (hasZeroConstantCoeffIn_scaledSubst hv hv0 hgX)
        (fun e he => ⟨hkτ f hf e, hnu e he f hf⟩) d hd).2 hu
    · obtain ⟨a, ha, b, hb, rfl⟩ := hM m hm
      have hsm : IsUnitMultiple (x : Set A.K) (rescaleComp v τ₀) (a / b) := by
        rw [div_eq_mul_inv]; exact isUnitMultiple_mul (hscx a ha) (isUnitMultiple_inv hSA hb.2.1 (hscx b hb))
      obtain ⟨u, hu', -, hτm⟩ := hsm
      have hm0 : a / b ≠ 0 := div_ne_zero ha.2.1 hb.2.1
      have hsub : subst (scaledSubst v g) (C (a / b) * u) = C (a / b) * subst (scaledSubst v g) u := by
        rw [← coe_substAlgHom hhs, map_mul, coe_substAlgHom hhs, subst_C]
      rw [← rescaleComp_apply, hqτ, hτm, hsub, coeff_C_mul, mul_div_cancel_left₀ _ hm0] at hu
      exact (coeff_subst_mem_nonunits hSA hnux (hasZeroConstantCoeffIn_scaledSubst hv hv0 hgX) (F := u)
        (fun e he => ⟨hu' e, fun hU => hnm e he (a / b) hm
          (by rw [hτm, coeff_C_mul, mul_div_cancel_left₀ _ hm0]; exact hU)⟩) d hd).2 hu
  exact hR.ring A t W z x y c τ₀ m₁ m₂ ht hW hz hx hy hgx hxy hτ₀m hτ₀t hm₁ hm₂ hv
    (fun f hf d => by rw [← rescaleComp_apply]; exact hkτ f hf d) ⟨M, hM, hvisτ⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
