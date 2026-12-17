import Desingularization.SemistableReduction.InitialFrames.LiftedGeneratorRestriction
import Desingularization.SemistableReduction.InitialFrames.OrthogonalBasisClosure
import Desingularization.SemistableReduction.InitialFrames.MinpolyCoeffTateAlgebra
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.SemistableReduction.AffinoidFrames.TateClosure Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} (hR : RestrictionProperties T)

lemma adjoinSubfield_le_ambientField (w : Fin m → P) (hw : ∀ i, w i ∈ T.KK) : adjoinSubfield T.K' w ≤ T.KK :=
  sup_le T.le₂ (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hw i))

include hR

lemma restrictionCompletion_mem_adjoinSubfield (wK : Fin m → T.KK) (r : T.KK) (hr : (r : P) ∈ adjoinSubfield T.K' (fun i => (wK i : P))) :
    restrictionCompletion hR r ∈ adjoinSubfield (E := completedField m P) (subfieldToCompletion (m := m) T.K') (fun i => restrictionCompletion hR (wK i)) := by
  set S : Subfield T.KK :=
    Subfield.comap (restrictionCompletion hR) (adjoinSubfield (E := completedField m P) (subfieldToCompletion (m := m) T.K') (fun i => restrictionCompletion hR (wK i)))
  have hle : adjoinSubfield T.K' (fun i => (wK i : P)) ≤ S.map T.KK.subtype := by
    refine sup_le (fun c hc => ?_) (Subfield.closure_le.2 ?_)
    · refine ⟨⟨c, T.le₂ hc⟩, Subfield.mem_comap.2 ?_, rfl⟩
      rw [restrictionCompletion_eq_completedConst_of_mem hR (x := ⟨c, T.le₂ hc⟩) hc]
      exact (le_sup_left : subfieldToCompletion (m := m) T.K' ≤ adjoinSubfield (E := completedField m P) _ _) (completedConst_mem_subfieldToCompletion hc)
    · rintro _ ⟨i, rfl⟩
      refine ⟨wK i, Subfield.mem_comap.2 ?_, rfl⟩
      exact (le_sup_right : Subfield.closure _ ≤ adjoinSubfield (E := completedField m P) _ _)
        (Subfield.subset_closure ⟨i, rfl⟩)
  obtain ⟨z, hz, hzr⟩ := hle hr
  have : z = r := Subtype.ext hzr
  rw [← this]; exact hz

lemma restrictionCompletion_mem_closure_adjoinSubfield (wK : Fin m → T.KK) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (adjoinSubfield T.K' (fun i => (wK i : P)) : Set P)) (x : T.KK)
    (hx : (x : P) ∈ Kc) :
    restrictionCompletion hR x ∈ closure (adjoinSubfield (E := completedField m P) (subfieldToCompletion (m := m) T.K') (fun i => restrictionCompletion hR (wK i)) : Set (completedField m P)) := by
  rw [← SetLike.mem_coe, hKc] at hx
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨r, hr, hd⟩ := hx ε hε
  have hrK : r ∈ T.KK := adjoinSubfield_le_ambientField _ (fun i => (wK i).2) hr
  refine ⟨restrictionCompletion hR ⟨r, hrK⟩, restrictionCompletion_mem_adjoinSubfield hR wK ⟨r, hrK⟩ hr, ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_restrictionCompletion]
  rw [dist_eq_norm] at hd
  exact hd

lemma mem_ambientField_of_mem_closure_adjoinSubfield (wK : Fin m → T.KK) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (adjoinSubfield T.K' (fun i => (wK i : P)) : Set P)) {x : P} (hx : x ∈ Kc) :
    x ∈ T.KK := by
  rw [← SetLike.mem_coe, hKc] at hx
  exact closure_minimal (adjoinSubfield_le_ambientField _ (fun i => (wK i).2)) T.closed hx

lemma isAlgebraic_restrictionCompletion (wK : Fin m → T.KK) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (adjoinSubfield T.K' (fun i => (wK i : P)) : Set P)) (KcH : Subfield (completedField m P))
    (hKcH : (KcH : Set (completedField m P)) = closure (adjoinSubfield (E := completedField m P) (subfieldToCompletion (m := m) T.K') (fun i => restrictionCompletion hR (wK i)) : Set (completedField m P)))
    {d : ℕ} (e : Fin d → T.KK)
    (hspan : ∀ y ∈ T.toTangentSetting.adjoinClosure, y ∈ Submodule.span Kc (Set.range fun i => (e i : P)))
    (y : T.KK) (hy : (y : P) ∈ T.toTangentSetting.adjoinClosure) : IsAlgebraic KcH (restrictionCompletion hR y) := by
  refine isAlgebraic_of_pow_mem_span KcH (fun i => restrictionCompletion hR (e i)) _ fun N => ?_
  have hyN : ((y ^ N : T.KK) : P) ∈ T.toTangentSetting.adjoinClosure := by
    push_cast; exact (adjoinClosureSubring T.toTangentSetting).pow_mem hy N
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspan _ hyN)
  have hcK : ∀ i, ((c i : Kc) : P) ∈ T.KK := fun i => mem_ambientField_of_mem_closure_adjoinSubfield hR wK Kc hKc (c i).2
  have hyN' : y ^ N = ∑ i, (⟨(c i : P), hcK i⟩ : T.KK) * e i := by
    apply Subtype.ext
    rw [← hc]
    push_cast
    rfl
  rw [← map_pow, hyN', map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : restrictionCompletion hR ⟨(c i : P), hcK i⟩ ∈ KcH := by
    rw [← SetLike.mem_coe, hKcH]; exact restrictionCompletion_mem_closure_adjoinSubfield hR wK Kc hKc _ (c i).2
  rw [map_mul]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : KcH) (Submodule.subset_span ⟨i, rfl⟩)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : HullSetting p η n n' j m} (hR : RestrictionProperties T)
include hR

set_option maxHeartbeats 800000 in
theorem memTateAlgebra_one_minpoly_coeff_of_norm_le_one [hp : Fact p.Prime] [CharP k p] (hMT : MinpolyMemTate.{u}) (hMinpolyMemTateOfMaximal : MinpolyMemTateOfMaximal.{u} p)
    (wK : Fin m → T.KK) (hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1) (hwA : ∀ i, (wK i : P) ∈ T.toTangentSetting.adjoinClosure)
    (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restriction (wK i)))
    (hind : AlgebraicIndependent (Desingularization.NilpotentDerivations.Reduction.residueField P) wb)
    (hfin : Module.Finite (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb)) (MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)))
    (Kc : Subfield P) (hKc : (Kc : Set P) = closure (adjoinSubfield T.K' (fun i => (wK i : P)) : Set P))
    {d : ℕ} (e : Fin d → T.KK)
    (hspan : ∀ y ∈ T.toTangentSetting.adjoinClosure, y ∈ Submodule.span Kc (Set.range fun i => (e i : P))) :
    ∀ y ∈ T.toTangentSetting.adjoinClosure, ‖y‖ ≤ 1 → ∀ i, MemTateAlgebra T.K' (fun i => (wK i : P)) 1 ((minpoly Kc y).coeff i : Kc) := by
  classical
  haveI : CharP P p := charP_of_charP_base (k := k)
  haveI : IsAlgClosed P := T.big.ac
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  set f : Fin m → Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P := fun i => restrictionBounded hR (wK i) with hfdef
  have hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i : MvPowerSeries (Fin m) P) := fun i => isIntegralSeries_restriction hR (hw1 i)
  have hfr : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i : MvPowerSeries (Fin m) P) := fun i => hR.restr (wK i) (hwA i)
  set wH : Fin m → completedField m P := fun i => restrictionCompletion hR (wK i) with hwH
  have hGw : IsGaussVariables (constantSubfield m P) wH := isGaussVariables_constantSubfield_of_algebraicIndependent T.big.onto f hf wb hwr hind
  obtain ⟨s', bt, hbt⟩ := Module.Finite.exists_fin (R := Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb))
    (M := MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
  choose bt' hbt' using fun i => MvPolynomial.map_surjective _ IsLocalRing.residue_surjective (bt i)
  have hspan' : Submodule.span (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range wb))
      (Set.range fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (bt' i)) = ⊤ := by
    have : (fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (bt' i)) = bt := funext hbt'
    rw [this]; exact hbt
  set b' := liftedGenerator bt' with hb'def
  have hb'T : ∀ i, b' i ∈ tateClosure (constantSubfield m P) (completedVar m P) := by
    intro i
    rw [hb'def, liftedGenerator, boundedToCompletion_coe]
    obtain ⟨A', hA'⟩ := exists_eval₂_constantSubfield_eq (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i)) (completedVar m P)
    exact Desingularization.SemistableReduction.AffinoidFrames.TateClosure.polynomialValues_le_tateClosure ⟨A', by rw [MvPolynomial.coe_eval₂Hom, hA']⟩
  have hb'1 : ∀ i, ‖b' i‖ ≤ 1 := fun i => by
    rw [hb'def, liftedGenerator, norm_boundedToCompletion]
    exact supNorm_le_one_of_isIntegralSeries fun I => by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  have hwT : ∀ i, wH i ∈ tateClosure (constantSubfield m P) (completedVar m P) := fun i => boundedToCompletion_mem_tateClosure (hfr i) (f i).2
  have hmar := exists_isIntegralPolyCombination_norm_sub_lt_one f hf hfr wb hwr bt' hspan'
  have h1 : ∃ l, IsIntegralPolyCombination (constantSubfield m P) wH b' l ∧ ‖1 - l‖ < 1 := by
    obtain ⟨l, hl, hlt⟩ := hmar 1
    have e1 : (⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (1 : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) :
        MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P), isBounded_coe _⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) = 1 :=
      Subtype.ext (by simp)
    rw [e1, map_one] at hlt
    exact ⟨l, hl, hlt⟩
  have hX : ∀ i, ∃ l, IsIntegralPolyCombination (constantSubfield m P) wH b' l ∧ ‖completedVar m P i - l‖ < 1 := by
    intro i
    obtain ⟨l, hl, hlt⟩ := hmar (MvPolynomial.X i)
    have e1 : (⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (MvPolynomial.X i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) :
        MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P), isBounded_coe _⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) =
        ⟨X i, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i⟩ :=
      Subtype.ext (by simp)
    rw [e1] at hlt
    exact ⟨l, hl, hlt⟩
  have hbb : ∀ i i', ∃ l, IsIntegralPolyCombination (constantSubfield m P) wH b' l ∧ ‖b' i * b' i' - l‖ < 1 := by
    intro i i'
    obtain ⟨l, hl, hlt⟩ := hmar (bt' i * bt' i')
    have e1 : (⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i * bt' i') :
        MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P), isBounded_coe _⟩ : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) =
        ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i) : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P),
          isBounded_coe _⟩ * ⟨((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (bt' i') : MvPolynomial (Fin m) P) :
          MvPowerSeries (Fin m) P), isBounded_coe _⟩ :=
      Subtype.ext (by simp)
    rw [e1, map_mul] at hlt
    exact ⟨l, hl, hlt⟩
  have hdec := exists_sum_mul_eq_of_mem_tateClosure (exists_mem_constantSubfield_norm_eq T.big.onto) isGaussVariables_completedVar hwT hb'T hb'1 h1 hX hbb
  set Pc : Subfield (completedField m P) := (adjoinSubfield (constantSubfield m P) wH).topologicalClosure with hPcdef
  have hTT : (tateClosure (constantSubfield m P) wH : Set (completedField m P)) ⊆ tateClosure (constantSubfield m P) (completedVar m P) :=
    closure_minimal (polynomialValues_le_tateClosure hwT) isClosed_tateClosure
  have hMinT := hMT (completedField m P) (constantSubfield m P) Pc (tateClosure (constantSubfield m P) (completedVar m P)) m s' wH b' isClosed_constantSubfield
    (exists_mem_constantSubfield_norm_eq T.big.onto) hGw rfl (fun i => ⟨hb'T i, hb'1 i⟩)
    (fun y ρ hy => hTT (mem_tateClosure_of_memTateAlgebra hGw.1 hy))
    (fun y hy => by
      obtain ⟨c, hc, hyc⟩ := hdec y hy
      exact ⟨c, fun i => memTateAlgebra_mono (memTateAlgebra_norm_of_mem_tateClosure isClosed_constantSubfield hGw (hc i).1) (hc i).2, hyc⟩)
  intro y0 hy hy1
  set y0K : T.KK := ⟨y0, hR.sub y0 hy⟩
  have hyA : restrictionCompletion hR y0K ∈ tateClosure (constantSubfield m P) (completedVar m P) := boundedToCompletion_mem_tateClosure (hR.restr y0K hy) _
  have hM := hMinT _ hyA (by rw [norm_restrictionCompletion]; exact hy1)
  set KcH : Subfield (completedField m P) :=
    (adjoinSubfield (E := completedField m P) (subfieldToCompletion (m := m) T.K') wH).topologicalClosure with hKcHdef
  have hK'H : ∀ z, z ∈ subfieldToCompletion (m := m) T.K' ↔ ∃ c : T.KK, (c : P) ∈ T.K' ∧ restrictionCompletion hR c = z := by
    intro z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, T.le₂ ha⟩, ha, restrictionCompletion_eq_completedConst_of_mem hR (x := ⟨a, T.le₂ ha⟩) ha⟩
    · rintro ⟨c, hc, rfl⟩
      rw [restrictionCompletion_eq_completedConst_of_mem hR hc]; exact completedConst_mem_subfieldToCompletion hc
  have hcard1 : Cardinal.mk (subfieldToCompletion (m := m) T.K') < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (constantSubfield m P)) := by
    have h1 : Cardinal.mk (subfieldToCompletion (m := m) T.K') ≤ Cardinal.mk T.K' := by
      refine Cardinal.mk_le_of_surjective
        (f := fun c : T.K' => (⟨completedConst m P c, completedConst_mem_subfieldToCompletion c.2⟩ : subfieldToCompletion (m := m) T.K')) ?_
      rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
    have h2 : Cardinal.mk T.K' ≤ Cardinal.mk (T.KK : Set P) :=
      Cardinal.mk_le_mk_of_subset (fun x hx => T.le₂ hx)
    exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le T.small.1 card_residueField_le_constantSubfield)
  have hcard2 : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (constantSubfield m P)) :=
    lt_of_lt_of_le T.small.2 card_residueField_le_constantSubfield
  have hwKK : ∀ i, (wK i : P) ∈ T.KK := fun i => (wK i).2
  have halg : IsAlgebraic KcH (restrictionCompletion hR y0K) := isAlgebraic_restrictionCompletion hR wK Kc hKc KcH rfl e hspan y0K hy
  have hMU' := hMinpolyMemTateOfMaximal (completedField m P) (constantSubfield m P) (subfieldToCompletion (m := m) T.K') KcH Pc m wH (restrictionCompletion hR y0K)
    (isMaximalValuedField_constantSubfield T.big.sph T.big.onto) (subfieldToCompletion_le_constantSubfield T.K') (sphericallyComplete_subfieldToCompletion T.sph) hcard1 hcard2 hGw rfl halg rfl hM
  exact minpoly_coeff_memTateAlgebra_of_isometry T.KK T.closed T.K' T.le₂ (fun i => (wK i : P)) hwKK hw1 (restrictionCompletion hR)
    (norm_restrictionCompletion hR) Kc hKc (subfieldToCompletion (m := m) T.K') hK'H wH (fun i => rfl) KcH rfl y0K hMU'

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {m : ℕ}

lemma memTateAlgebra_mul_of_mem {K' : Subfield P} {w : Fin m → P} {ρ : ℝ} {x : P} (hx : MemTateAlgebra K' w ρ x) {a : P}
    (ha : a ∈ K') : MemTateAlgebra K' w (‖a‖ * ρ) (a * x) := by
  obtain ⟨c, hr, hc, rfl⟩ := hx
  refine ⟨a • c, Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_smul a hr, fun I => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_smul]
    exact ⟨K'.mul_mem ha (hc I).1, by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc I).2 (norm_nonneg _)⟩
  · rw [Desingularization.NonarchimedeanAnalysis.evalTsum, Desingularization.NonarchimedeanAnalysis.evalTsum, ← tsum_mul_left]
    refine tsum_congr fun I => ?_
    rw [MvPowerSeries.coeff_smul, mul_assoc]

lemma exists_memTateAlgebra_minpoly_coeff (K' : Subfield P) (hK' : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) (w : Fin m → P)
    (Kc : Subfield P) (hKK : K' ≤ Kc) (A : Subring P) (hKA : ∀ c ∈ K', c ∈ A)
    (hunit : ∀ y ∈ A, ‖y‖ ≤ 1 → ∀ i, MemTateAlgebra K' w 1 ((minpoly Kc y).coeff i : Kc)) :
    ∀ y ∈ A, ∀ i, ∃ ρ, MemTateAlgebra K' w ρ ((minpoly Kc y).coeff i : Kc) := by
  intro y hy i
  by_cases hy1 : ‖y‖ ≤ 1
  · exact ⟨1, hunit y hy hy1 i⟩
  push Not at hy1
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1; linarith
  obtain ⟨l, hlK, hl⟩ := hK' ‖y‖⁻¹ (by positivity)
  have hl0 : l ≠ 0 := by
    rintro rfl; rw [norm_zero] at hl; exact (inv_ne_zero (norm_ne_zero_iff.2 hy0)) hl.symm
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
    have := memTateAlgebra_mul_of_mem (hunit y' hy'A hy'1 i)
      (K'.pow_mem (K'.inv_mem hlK) ((minpoly Kc y').natDegree - i))
    convert this using 1
    push_cast
    rw [mul_comm]
  · have hnot : ¬ IsIntegral Kc y := by
      intro h'
      apply hint
      have : y' = (⟨l, hKK hlK⟩ : Kc) • y := by rw [Subfield.smul_def]; exact hy'
      rw [this]; exact h'.smul _
    rw [minpoly.eq_zero hnot, Polynomial.coeff_zero]
    exact ⟨1, by simpa using memTateAlgebra_zero K' w⟩

end

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
