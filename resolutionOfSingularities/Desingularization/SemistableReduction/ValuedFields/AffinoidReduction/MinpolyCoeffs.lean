import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HullHomomorphism
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.StableBasis
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.MinpolyMap
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : LiftedReductionData p η n n' j m} (hR : RestrictedSeriesData T)

lemma rationalField_le_field (w : Fin m → P) (hw : ∀ i, w i ∈ T.KK) : Rationality T.K' w ≤ T.KK :=
  sup_le T.le₂ (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hw i))

include hR

lemma homomorphism_rat (wK : Fin m → T.KK) (r : T.KK) (hr : (r : P) ∈ Rationality T.K' (fun i => (wK i : P))) :
    hullMap hR r ∈ Rationality (E := hullAlgebra m P) (hullField (m := m) T.K') (fun i => hullMap hR (wK i)) := by
  set S : Subfield T.KK := Subfield.comap (hullMap hR) (Rationality (E := hullAlgebra m P) (hullField (m := m) T.K') (fun i => hullMap hR (wK i)))
  have hle : Rationality T.K' (fun i => (wK i : P)) ≤ S.map T.KK.subtype := by
    refine sup_le (fun c hc => ?_) (Subfield.closure_le.2 ?_)
    · refine ⟨⟨c, T.le₂ hc⟩, Subfield.mem_comap.2 ?_, rfl⟩
      rw [homomorphism_mem_subfield hR (x := ⟨c, T.le₂ hc⟩) hc]
      exact (le_sup_left : hullField (m := m) T.K' ≤ Rationality (E := hullAlgebra m P) _ _) (algebraMap_mem_ker hc)
    · rintro _ ⟨i, rfl⟩
      refine ⟨wK i, Subfield.mem_comap.2 ?_, rfl⟩
      exact (le_sup_right : Subfield.closure _ ≤ Rationality (E := hullAlgebra m P) _ _) (Subfield.subset_closure ⟨i, rfl⟩)
  obtain ⟨z, hz, hzr⟩ := hle hr
  have : z = r := Subtype.ext hzr
  rw [← this]; exact hz

lemma homomorphism_mem_completion (wK : Fin m → T.KK) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (Rationality T.K' (fun i => (wK i : P)) : Set P)) (x : T.KK)
    (hx : (x : P) ∈ Kc) :
    hullMap hR x ∈ closure (Rationality (E := hullAlgebra m P) (hullField (m := m) T.K') (fun i => hullMap hR (wK i)) : Set (hullAlgebra m P)) := by
  rw [← SetLike.mem_coe, hKc] at hx
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨r, hr, hd⟩ := hx ε hε
  have hrK : r ∈ T.KK := rationalField_le_field _ (fun i => (wK i).2) hr
  refine ⟨hullMap hR ⟨r, hrK⟩, homomorphism_rat hR wK ⟨r, hrK⟩ hr, ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_homomorphism]
  rw [dist_eq_norm] at hd
  exact hd

lemma completion_le_field (wK : Fin m → T.KK) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (Rationality T.K' (fun i => (wK i : P)) : Set P)) {x : P} (hx : x ∈ Kc) :
    x ∈ T.KK := by
  rw [← SetLike.mem_coe, hKc] at hx
  exact closure_minimal (rationalField_le_field _ (fun i => (wK i).2)) T.closed hx

lemma isAlgebraic_homomorphism (wK : Fin m → T.KK) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (Rationality T.K' (fun i => (wK i : P)) : Set P)) (KcH : Subfield (hullAlgebra m P))
    (hKcH : (KcH : Set (hullAlgebra m P)) = closure (Rationality (E := hullAlgebra m P) (hullField (m := m) T.K') (fun i => hullMap hR (wK i)) : Set (hullAlgebra m P)))
    {d : ℕ} (e : Fin d → T.KK)
    (hspan : ∀ y ∈ T.toReductionSetting.ambientAlgebra, y ∈ Submodule.span Kc (Set.range fun i => (e i : P)))
    (y : T.KK) (hy : (y : P) ∈ T.toReductionSetting.ambientAlgebra) : IsAlgebraic KcH (hullMap hR y) := by
  refine isAlgebraic_of_mem_span KcH (fun i => hullMap hR (e i)) _ fun N => ?_
  have hyN : ((y ^ N : T.KK) : P) ∈ T.toReductionSetting.ambientAlgebra := by
    push_cast; exact (ambientSubalgebra T.toReductionSetting).pow_mem hy N
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan _ hyN)
  have hcK : ∀ i, ((c i : Kc) : P) ∈ T.KK := fun i => completion_le_field hR wK Kc hKc (c i).2
  have hyN' : y ^ N = ∑ i, (⟨(c i : P), hcK i⟩ : T.KK) * e i := by
    apply Subtype.ext
    rw [← hc]
    push_cast
    rfl
  rw [← map_pow, hyN', map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : hullMap hR ⟨(c i : P), hcK i⟩ ∈ KcH := by
    rw [← SetLike.mem_coe, hKcH]; exact homomorphism_mem_completion hR wK Kc hKc _ (c i).2
  rw [map_mul]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : KcH) (Submodule.subset_span ⟨i, rfl⟩)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : LiftedReductionData p η n n' j m} (hR : RestrictedSeriesData T)
include hR

set_option maxHeartbeats 800000 in
theorem minpoly_coeff_isUnit [hp : Fact p.Prime] [CharP k p] (hMT : MinimalTateGenerators.{u}) (hRootsOfUnityIntegral : RootsOfUnityIntegral.{u} p)
    (wK : Fin m → T.KK) (hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1) (hwA : ∀ i, (wK i : P) ∈ T.toReductionSetting.ambientAlgebra)
    (wb : Fin m → MvPolynomial (Fin m) (extensionField P))
    (hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (extensionField P)) = Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift.reduction (T.restriction (wK i)))
    (hind : AlgebraicIndependent (extensionField P) wb)
    (hfin : Module.Finite (Algebra.adjoin (extensionField P) (Set.range wb)) (MvPolynomial (Fin m) (extensionField P)))
    (Kc : Subfield P) (hKc : (Kc : Set P) = closure (Rationality T.K' (fun i => (wK i : P)) : Set P))
    {d : ℕ} (e : Fin d → T.KK)
    (hspan : ∀ y ∈ T.toReductionSetting.ambientAlgebra, y ∈ Submodule.span Kc (Set.range fun i => (e i : P))) :
    ∀ y ∈ T.toReductionSetting.ambientAlgebra, ‖y‖ ≤ 1 → ∀ i, MemTateAlgebra T.K' (fun i => (wK i : P)) 1 ((minpoly Kc y).coeff i : Kc) := by
  classical
  haveI : CharP P p := charP_quotient (k := k)
  haveI : IsAlgClosed P := T.big.ac
  haveI : CompleteSpace P := SeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  set f : Fin m → boundedSubring m P := fun i => restrictionBounded hR (wK i) with hfdef
  have hf : ∀ i, IntegralSubring (f i : MvPowerSeries (Fin m) P) := fun i => isPowerBounded_restrict hR (hw1 i)
  have hfr : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i : MvPowerSeries (Fin m) P) := fun i => hR.restr (wK i) (hwA i)
  set wH : Fin m → hullAlgebra m P := fun i => hullMap hR (wK i) with hwH
  have hGw : GaussLemma (hullPolynomial m P) wH := _root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull.gaussNorm_polynomial T.big.onto f hf wb hwr hind
  obtain ⟨s', bt, hbt⟩ := Module.Finite.exists_fin (R := Algebra.adjoin (extensionField P) (Set.range wb))
    (M := MvPolynomial (Fin m) (extensionField P))
  choose bt' hbt' using fun i => MvPolynomial.map_surjective _ IsLocalRing.residue_surjective (bt i)
  have hspan' : Submodule.span (Algebra.adjoin (extensionField P) (Set.range wb))
      (Set.range fun i => MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) (bt' i)) = ⊤ := by
    have : (fun i => MvPolynomial.map (IsLocalRing.residue (valuationSubring P)) (bt' i)) = bt := funext hbt'
    rw [this]; exact hbt
  set b' := hullBound bt' with hb'def
  have hb'T : ∀ i, b' i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra (hullPolynomial m P) (hullVariable m P) := by
    intro i
    rw [hb'def, hullBound, comparisonMap_coe]
    obtain ⟨A', hA'⟩ := eval₂_algebraMap_mem_subalgebra (MvPolynomial.map (valuationSubring P).subtype (bt' i)) (hullVariable m P)
    exact powerBounded_le_tateAlgebra ⟨A', by rw [MvPolynomial.coe_eval₂Hom, hA']⟩
  have hb'1 : ∀ i, ‖b' i‖ ≤ 1 := fun i => by
    rw [hb'def, hullBound, norm_comparisonMap]
    exact supNorm_le_one_of_isPowerBounded fun I => by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact norm_le_of_mem_integers _
  have hwT : ∀ i, wH i ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra (hullPolynomial m P) (hullVariable m P) := fun i => comparisonMap_mem_tateAlgebra (hfr i) (f i).2
  have hmar := exists_norm_margin f hf hfr wb hwr bt' hspan'
  have h1 : ∃ l, IsInSupport (hullPolynomial m P) wH b' l ∧ ‖1 - l‖ < 1 := by
    obtain ⟨l, hl, hlt⟩ := hmar 1
    have e1 : (⟨((MvPolynomial.map (valuationSubring P).subtype (1 : MvPolynomial (Fin m) (valuationSubring P)) :
        MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P), isBounded_coe _⟩ : boundedSubring m P) = 1 :=
      Subtype.ext (by simp)
    rw [e1, map_one] at hlt
    exact ⟨l, hl, hlt⟩
  have hX : ∀ i, ∃ l, IsInSupport (hullPolynomial m P) wH b' l ∧ ‖hullVariable m P i - l‖ < 1 := by
    intro i
    obtain ⟨l, hl, hlt⟩ := hmar (MvPolynomial.X i)
    have e1 : (⟨((MvPolynomial.map (valuationSubring P).subtype (MvPolynomial.X i : MvPolynomial (Fin m) (valuationSubring P)) :
        MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P), isBounded_coe _⟩ : boundedSubring m P) =
        ⟨X i, SeriesComposition.hasBoundedCoeffs_X i⟩ :=
      Subtype.ext (by simp)
    rw [e1] at hlt
    exact ⟨l, hl, hlt⟩
  have hbb : ∀ i i', ∃ l, IsInSupport (hullPolynomial m P) wH b' l ∧ ‖b' i * b' i' - l‖ < 1 := by
    intro i i'
    obtain ⟨l, hl, hlt⟩ := hmar (bt' i * bt' i')
    have e1 : (⟨((MvPolynomial.map (valuationSubring P).subtype (bt' i * bt' i') :
        MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P), isBounded_coe _⟩ : boundedSubring m P) =
        ⟨((MvPolynomial.map (valuationSubring P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
          isBounded_coe _⟩ * ⟨((MvPolynomial.map (valuationSubring P).subtype (bt' i') : MvPolynomial (Fin m) P) :
          MvPowerSeries (Fin m) P), isBounded_coe _⟩ :=
      Subtype.ext (by simp)
    rw [e1, map_mul] at hlt
    exact ⟨l, hl, hlt⟩
  have hdec := exists_decomposition (surjective_quotient_pointIdeal T.big.onto) gaussNorm_X hwT hb'T hb'1 h1 hX hbb
  set Pc : Subfield (hullAlgebra m P) := (Rationality (hullPolynomial m P) wH).topologicalClosure with hPcdef
  have hTT : (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra (hullPolynomial m P) wH : Set (hullAlgebra m P)) ⊆ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra (hullPolynomial m P) (hullVariable m P) :=
    closure_minimal (subalgebra_le_tateAlgebra_of_norm_le hwT) isClosed_tateAlgebra
  have hMinT := hMT (hullAlgebra m P) (hullPolynomial m P) Pc (Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra (hullPolynomial m P) (hullVariable m P)) m s' wH b' isClosed_pointIdeal
    (surjective_quotient_pointIdeal T.big.onto) hGw rfl (fun i => ⟨hb'T i, hb'1 i⟩)
    (fun y ρ hy => hTT (mem_tateAlgebra_of_inTateAlgebra hGw.1 hy))
    (fun y hy => by
      obtain ⟨c, hc, hyc⟩ := hdec y hy
      exact ⟨c, fun i => inTateAlgebra_mono (inTateAlgebra_of_mem isClosed_pointIdeal hGw (hc i).1) (hc i).2, hyc⟩)
  intro y0 hy hy1
  set y0K : T.KK := ⟨y0, hR.sub y0 hy⟩
  have hyA : hullMap hR y0K ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra (hullPolynomial m P) (hullVariable m P) := comparisonMap_mem_tateAlgebra (hR.restr y0K hy) _
  have hM := hMinT _ hyA (by rw [norm_homomorphism]; exact hy1)
  set KcH : Subfield (hullAlgebra m P) := (Rationality (E := hullAlgebra m P) (hullField (m := m) T.K') wH).topologicalClosure with hKcHdef
  have hK'H : ∀ z, z ∈ hullField (m := m) T.K' ↔ ∃ c : T.KK, (c : P) ∈ T.K' ∧ hullMap hR c = z := by
    intro z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, T.le₂ ha⟩, ha, homomorphism_mem_subfield hR (x := ⟨a, T.le₂ ha⟩) ha⟩
    · rintro ⟨c, hc, rfl⟩
      rw [homomorphism_mem_subfield hR hc]; exact algebraMap_mem_ker hc
  have hcard1 : Cardinal.mk (hullField (m := m) T.K') < Cardinal.mk (residue (hullPolynomial m P)) := by
    have h1 : Cardinal.mk (hullField (m := m) T.K') ≤ Cardinal.mk T.K' := by
      refine Cardinal.mk_le_of_surjective (f := fun c : T.K' => (⟨hullCoeff m P c, algebraMap_mem_ker c.2⟩ : hullField (m := m) T.K')) ?_
      rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
    have h2 : Cardinal.mk T.K' ≤ Cardinal.mk (T.KK : Set P) :=
      Cardinal.mk_le_mk_of_subset (fun x hx => T.le₂ hx)
    exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le T.small.1 card_residue_pointIdeal)
  have hcard2 : Cardinal.aleph0 < Cardinal.mk (residue (hullPolynomial m P)) := lt_of_lt_of_le T.small.2 card_residue_pointIdeal
  have hwKK : ∀ i, (wK i : P) ∈ T.KK := fun i => (wK i).2
  have halg : IsAlgebraic KcH (hullMap hR y0K) := isAlgebraic_homomorphism hR wK Kc hKc KcH rfl e hspan y0K hy
  have hMU' := hRootsOfUnityIntegral (hullAlgebra m P) (hullPolynomial m P) (hullField (m := m) T.K') KcH Pc m wH (hullMap hR y0K)
    (isMaximallyComplete_hullPolynomial T.big.sph T.big.onto) (ker_le_pointIdeal T.K') (isSphericallyComplete_ker T.sph) hcard1 hcard2 hGw rfl halg rfl hM
  exact minpoly_map_eq T.KK T.closed T.K' T.le₂ (fun i => (wK i : P)) hwKK hw1 (hullMap hR) (norm_homomorphism hR)
    Kc hKc (hullField (m := m) T.K') hK'H wH (fun i => rfl) KcH rfl y0K hMU'

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {m : ℕ}

lemma smul_mem_tateAlgebra {K' : Subfield P} {w : Fin m → P} {ρ : ℝ} {x : P} (hx : MemTateAlgebra K' w ρ x) {a : P}
    (ha : a ∈ K') : MemTateAlgebra K' w (‖a‖ * ρ) (a * x) := by
  obtain ⟨c, hr, hc, rfl⟩ := hx
  refine ⟨a • c, Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_smul a hr, fun I => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_smul]
    exact ⟨K'.mul_mem ha (hc I).1, by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc I).2 (norm_nonneg _)⟩
  · rw [evalAt, evalAt, ← tsum_mul_left]
    refine tsum_congr fun I => ?_
    rw [MvPowerSeries.coeff_smul, mul_assoc]

lemma minpoly_coeff_mem_integers (K' : Subfield P) (hK' : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) (w : Fin m → P)
    (Kc : Subfield P) (hKK : K' ≤ Kc) (A : Subring P) (hKA : ∀ c ∈ K', c ∈ A)
    (hunit : ∀ y ∈ A, ‖y‖ ≤ 1 → ∀ i, MemTateAlgebra K' w 1 ((minpoly Kc y).coeff i : Kc)) :
    ∀ y ∈ A, ∀ i, ∃ ρ, MemTateAlgebra K' w ρ ((minpoly Kc y).coeff i : Kc) := by
  intro y hy i
  by_cases hy1 : ‖y‖ ≤ 1
  · exact ⟨1, hunit y hy hy1 i⟩
  push Not at hy1
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1; linarith
  obtain ⟨l, hlK, hl⟩ := hK' ‖y‖⁻¹ (by positivity)
  have hl0 : l ≠ 0 := by rintro rfl; rw [norm_zero] at hl; exact (inv_ne_zero (norm_ne_zero_iff.2 hy0)) hl.symm
  set y' := l * y with hy'
  have hy'A : y' ∈ A := A.mul_mem (hKA l hlK) hy
  have hy'1 : ‖y'‖ ≤ 1 := by rw [hy', norm_mul, hl, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  set r : Kc := ⟨l⁻¹, hKK (K'.inv_mem hlK)⟩ with hr
  have hr0 : r ≠ 0 := fun h => inv_ne_zero hl0 (congrArg Subtype.val h)
  have hyr : y = r • y' := by
    rw [Subfield.smul_def]; show y = l⁻¹ * (l * y); field_simp
  by_cases hint : IsIntegral Kc y'
  · rw [hyr, IsIntegrallyClosed.minpoly_smul hr0 hint, Polynomial.coeff_scaleRoots]
    refine ⟨‖l⁻¹ ^ ((minpoly Kc y').natDegree - i)‖ * 1, ?_⟩
    have := smul_mem_tateAlgebra (hunit y' hy'A hy'1 i) (K'.pow_mem (K'.inv_mem hlK) ((minpoly Kc y').natDegree - i))
    convert this using 1
    push_cast
    rw [mul_comm]
  · have hnot : ¬ IsIntegral Kc y := by
      intro h'
      apply hint
      have : y' = (⟨l, hKK hlK⟩ : Kc) • y := by rw [Subfield.smul_def]; exact hy'
      rw [this]; exact h'.smul _
    rw [minpoly.eq_zero hnot, Polynomial.coeff_zero]
    exact ⟨1, by simpa using zero_mem_tateAlgebra K' w⟩

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
