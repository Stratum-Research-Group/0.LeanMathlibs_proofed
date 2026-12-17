import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.RescaledSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CellDecompositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace CubeSquareResolves
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_det_jacobian_of_isTranslationBall {σ : Type} [Fintype σ] [DecidableEq σ] {q : PowerSeriesHom vk K σ} {s : σ → K} {ε : σ → Bool}
    (hb : IsTranslationBall vk q s ε) (R : Subalgebra vk.integer K) :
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

theorem mapsFieldOfDefinitionToPowerSeries_rescaleComp {σ : Type} (τ : PowerSeriesHom vk K σ) (hτ : IsDeformationMap τ) (hl : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (v : K) : MapsFieldOfDefinitionToPowerSeries vk ⇑(rescaleComp v τ) := by
  classical
  obtain ⟨K₀, hK₀, hq⟩ := hl
  obtain ⟨C₀, hC, hmem⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem hK₀ {v}
  have hv := hmem v (Finset.mem_singleton_self v)
  refine mapsFieldOfDefinitionToPowerSeries_of_generators (rescaleComp v τ) (isDeformationMap_rescaleComp v τ hτ) hC ((K₀ : Set K) ∪ algebraMap k K '' (C₀ : Set k)) le_rfl ?_
  rintro f (hf | ⟨c, hc, rfl⟩) d
  · rw [rescaleComp_apply, rescaleBy, coeff_rescale, Finsupp.prod]
    exact mul_mem (prod_mem fun _ _ => pow_mem hv _) (Subfield.subset_closure (Or.inl (hq f hf d)))
  · rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)
    · exact zero_mem _

end CubeSquareResolves

open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves in
theorem logBallRingProperty_of_rhoCharacterization (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hL : CubeTowers.AlgebraicLemmas vk) (hFC : CubeTowers.FamilyLemmas vk)
    (hSm : BallFamilies.LogSubmersiveOfUnitLogJacobian vk) (hR : RhoCharacterization vk) : LogBallRingProperty vk := by
  intro A t W z x y σ _ q s ε m₁ m₂ ht hW hz hx hy hgx hgy hxy hball hqy hs hsc hm₁ hm₂ hv hkx hvis
  classical
  obtain ⟨M, hM, hvis⟩ := hvis
  have hSA := hFC.seriesExpansion_exists
  obtain ⟨R₁, p, -, -, hR₁, hdy, hp, hpR, hpU, -⟩ := exists_normalizedBlowupChart_of_isCenterOnModel hL A.pp ht hz hy hy ⟨le_rfl, subset_rfl⟩
  have hp0 : p ≠ 0 := hpU.2.1
  have hyPt : IsPoint y := isPoint_of_mem_normalizedBlowup hL A.F.var ht.1 hy.1
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL A.F.var hW.1 hx.1
  have hyL : IsLocalSubalgebra y := (hL.base.pt hyPt).1
  have hxL : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hdx : Dominates x R₁ := dominates_trans hxy hdy
  have hπy : A.boundaryIdeal y = span y {p} := pullback_boundaryIdeal_eq_span_singleton hL hR₁ hp hyL hdy
  have hπx : A.boundaryIdeal x = span x {p} := pullback_boundaryIdeal_eq_span_singleton hL hR₁ hp hxL hdx
  have hpy : p ∈ y := hdy.1 hpR
  have hpx : p ∈ x := hdx.1 hpR
  have hpMy : p ∈ monomials A.boundaryIdeal y := (mem_monomials_pullback_iff hL hR₁ hp hyL hdy).2 ⟨hpy, hp0, self_mem_radical hpy⟩
  have hπsub : A.boundaryIdeal y ⊆ y := by rw [hπy]; exact span_subset (Set.singleton_subset_iff.2 hpy)
  have hπne : ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := ⟨p, by rw [hπy]; exact subset_span _ _ rfl, hp0⟩
  obtain ⟨c⟩ := hgy
  obtain ⟨τ₀, hτ₀m, hτ₀t, -⟩ := (hL.taylorPt A.K A.boundaryIdeal y hyPt c).1 1
  have hqrad : ∀ f ∈ A.boundaryIdeal y, HasCoeffsIn (radical y (A.boundaryIdeal y)) (q f) := by
    intro f hf
    rw [hπy] at hf
    obtain ⟨a, ha, rfl⟩ := mem_span_singleton.1 hf
    obtain ⟨u, hu, -, hqp⟩ := hsc p hpMy
    have h1 : HasCoeffsIn (span y {p}) (q p) := by
      intro d; rw [hqp, coeff_C_mul, mem_span_singleton]; exact ⟨coeff d u, hu d, by ring⟩
    intro d
    rw [map_mul]
    have h2 := hSA.coefIn_mul (R := y) (S := {p}) (hqy a ha) h1 d
    rw [hπy]
    exact mem_radical_of_mem_span (by rw [span_span]; exact span_subset (Set.singleton_subset_iff.2 hpy))
      (by rw [span_span]; exact h2)
  have hql : MapsFieldOfDefinitionToPowerSeries vk ⇑q := hFC.transLev s ε q hball.1 hball.2.2.2.1 hball.2.1 (CubeTowers.essFiniteType_of_isPoint hyPt)
  let S₀ : PowerSeriesExpansion A.K := ⟨σ, inferInstance, fun f => q f⟩
  have hLS : LogSubmersive A.boundaryIdeal y S₀ :=
    hSm A.boundaryIdeal y S₀ q s ε id hyPt ⟨c⟩ hπsub hπne (fun f => rfl) hball.1 hql hqy hqrad hball.2.2.1 hs (isUnitIn_det_jacobian_of_isTranslationBall hball y)
  obtain ⟨⟨g, hg, hqg⟩, -, hLS'⟩ := hFC.logSubmersive_taylor_substitution A.boundaryIdeal y c τ₀ hyPt hπsub hπne hτ₀m hτ₀t S₀ q (fun f => rfl)
    hball.1 hql hqy hqrad
  obtain ⟨⟨g', hg', hτg'⟩, -⟩ := hLS' hLS
  haveI : Finite S₀.σ := S₀.fin
  set v := m₁ / m₂ with hvdef
  have hv0 : v ≠ 0 := div_ne_zero hm₁.2.1 hm₂.2.1
  have hyx : y ≤ x := hxy.1
  have hg'X : HasCoeffsInWithoutConstant (x : Set A.K) g' := fun i => ⟨fun d => hyx ((hg' i).1 d), (hg' i).2⟩
  have hgX : HasCoeffsInWithoutConstant (x : Set A.K) g := fun i => ⟨fun d => hyx ((hg i).1 d), (hg i).2⟩
  have hτ'q : ∀ f, rescaleComp (vk := vk) v τ₀ f = subst (rescaledSubst v g') (rescaleComp (vk := vk) v q f) := by
    intro f
    rw [rescaleComp_apply, rescaleComp_apply, rescaleBy, rescaleBy, hτg' f, rescale_subst hv0 g' (fun i => (hg' i).2)]
  have hqτ : ∀ f, rescaleComp (vk := vk) v q f = subst (rescaledSubst v g) (rescaleComp (vk := vk) v τ₀ f) := by
    intro f
    rw [rescaleComp_apply, rescaleComp_apply, rescaleBy, rescaleBy, hqg f, rescale_subst hv0 g (fun i => (hg i).2)]
  have hkq : MapsCoeffsInto (rescaleComp (vk := vk) v q) (x : Set A.K) := fun f hf d => by rw [rescaleComp_apply]; exact hkx f hf d
  have hkτ : MapsCoeffsInto (rescaleComp (vk := vk) v τ₀) (x : Set A.K) := by
    intro f hf d
    have h1 := hSA.coefIn_subst (R := x) (S := (x : Set A.K)) (hasCoeffsInWithoutConstant_rescaledSubst hv hv0 hg'X)
      (by rw [span_self]; exact hkq f hf) d
    rw [span_self] at h1
    rw [hτ'q]; exact h1
  obtain ⟨ϖ, hϖ0, hϖ1, hϖrad⟩ : ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧ radical x (A.boundaryIdeal x) = radical x {algebraMap k A.K ϖ} :=
    hgx.elim fun cx => cx.bdry
  have hϖπ : algebraMap k A.K ϖ ∈ radical x (A.boundaryIdeal x) := by
    rw [hϖrad]; exact self_mem_radical (x.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer))
  have hlevτ : MapsFieldOfDefinitionToPowerSeries vk ⇑(rescaleComp (vk := vk) v τ₀) := mapsFieldOfDefinitionToPowerSeries_rescaleComp τ₀ hτ₀m (CubeTowers.mapsFieldOfDefinitionToPowerSeries_of_isLogTranslation hL hFC hyPt c τ₀ hτ₀m hτ₀t) v
  have hscx : ∀ m ∈ monomials A.boundaryIdeal x, ScalesByUnit (x : Set A.K) (rescaleComp (vk := vk) v τ₀) m := fun m hm =>
    BallFamilies.ScalesByUnit.scalesByUnit_of_subset_radical hFC.keep (rescaleComp (vk := vk) v τ₀) (isDeformationMap_rescaleComp v τ₀ hτ₀m) hlevτ hxPt hkτ hm.1 hϖ0 hϖπ hm.2.2
  have hnux := hL.base.nonU_add hxL
  have hhs : HasSubst (rescaledSubst v g) := hasSubst_of_constantCoeff_zero (fun i => (hasCoeffsInWithoutConstant_rescaledSubst hv hv0 hgX i).2)
  have hvisτ : MovesVisibly x M (rescaleBy (fun _ => v) τ₀) := by
    by_contra hn
    have hnu : ∀ e, e ≠ 0 → ∀ f ∈ x, ¬ IsUnitIn x (coeff e (rescaleComp (vk := vk) v τ₀ f)) := fun e he f hf hu =>
      hn ⟨e, he, Or.inl ⟨f, hf, by rwa [← rescaleComp_apply (vk := vk)]⟩⟩
    have hnm : ∀ e, e ≠ 0 → ∀ m ∈ M, ¬ IsUnitIn x (coeff e (rescaleComp (vk := vk) v τ₀ m) / m) := fun e he m hm hu =>
      hn ⟨e, he, Or.inr ⟨m, hm, by rwa [← rescaleComp_apply (vk := vk)]⟩⟩
    obtain ⟨d, hd, hc⟩ := hvis
    rcases hc with ⟨f, hf, hu⟩ | ⟨m, hm, hu⟩
    · rw [← rescaleComp_apply (vk := vk), hqτ f] at hu
      exact (coeff_subst_mem_nonunitsIn hSA hnux (hasCoeffsInWithoutConstant_rescaledSubst hv hv0 hgX)
        (fun e he => ⟨hkτ f hf e, hnu e he f hf⟩) d hd).2 hu
    · obtain ⟨a, ha, b, hb, rfl⟩ := hM m hm
      have hsm : ScalesByUnit (x : Set A.K) (rescaleComp (vk := vk) v τ₀) (a / b) := by
        rw [div_eq_mul_inv]; exact scalesByUnit_mul (hscx a ha) (scalesByUnit_inv hSA hb.2.1 (hscx b hb))
      obtain ⟨u, hu', -, hτm⟩ := hsm
      have hm0 : a / b ≠ 0 := div_ne_zero ha.2.1 hb.2.1
      have hsub : subst (rescaledSubst v g) (C (a / b) * u) = C (a / b) * subst (rescaledSubst v g) u := by
        rw [← coe_substAlgHom hhs, map_mul, coe_substAlgHom hhs, subst_C]
      rw [← rescaleComp_apply (vk := vk), hqτ, hτm, hsub, coeff_C_mul, mul_div_cancel_left₀ _ hm0] at hu
      exact (coeff_subst_mem_nonunitsIn hSA hnux (hasCoeffsInWithoutConstant_rescaledSubst hv hv0 hgX) (F := u)
        (fun e he => ⟨hu' e, fun hU => hnm e he (a / b) hm
          (by rw [hτm, coeff_C_mul, mul_div_cancel_left₀ _ hm0]; exact hU)⟩) d hd).2 hu
  exact hR.ring A t W z x y c τ₀ m₁ m₂ ht hW hz hx hy hgx hxy hτ₀m hτ₀t hm₁ hm₂ hv
    (fun f hf d => by rw [← rescaleComp_apply (vk := vk)]; exact hkτ f hf d) ⟨M, hM, hvisτ⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
