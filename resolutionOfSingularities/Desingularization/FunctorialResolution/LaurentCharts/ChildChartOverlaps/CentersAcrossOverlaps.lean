import Desingularization.FunctorialResolution.GradedLaurentCharts.ChildOverlap
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDegreeZeroSide
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapSpanLift
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.CentreStepCharts
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialInversion.MonomialInversion
namespace Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.CentersAcrossOverlaps
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_singleton {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ Y) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {x} = Ideal.span {(⟨x, hx⟩ : Y)} := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_le_of_mul {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x y a a' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ha : a ∈ Y) (ha' : a' ∈ Y)
    (hx : x = a * y) (hy : y = a' * x) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {x} ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {y} := by
  refine Ideal.span_le.2 fun z hz => ?_
  have hz' : (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = x := hz
  have hyY : y ∈ Y := by rw [hy, ← hz']; exact Y.mul_mem ha' z.2
  have e : z = ⟨a, ha⟩ * ⟨y, hyY⟩ := Subtype.ext (by rw [hz', hx]; rfl)
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (show (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ ({y} : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) from rfl))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_eq_of_mul {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x y a a' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ha : a ∈ Y) (ha' : a' ∈ Y)
    (hx : x = a * y) (hy : y = a' * x) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {x} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {y} :=
  le_antisymm (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_le_of_mul ha ha' hx hy) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_le_of_mul ha' ha hy hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.exists_mul_of_idealSpan_eq {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ Y) (hy : y ∈ Y)
    (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {x} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {y}) : ∃ a ∈ Y, x = a * y := by
  have h1 : (⟨x, hx⟩ : Y) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {y} := by
    rw [← h, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_singleton hx]; exact Ideal.mem_span_singleton_self _
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_singleton hy] at h1
  refine (Ideal.mem_span_singleton'.1 h1).elim fun a ha => ⟨a, a.2, ?_⟩
  have := congrArg Subtype.val ha
  exact this.symm

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_eq_of_le {X Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hXY : X ≤ Y) {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ X) (hy : y ∈ X)
    (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X {x} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X {y}) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {x} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet Y {y} := by
  refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.exists_mul_of_idealSpan_eq hx hy h).elim fun a ha => (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.exists_mul_of_idealSpan_eq hy hx h.symm).elim fun a' ha' => ?_
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_eq_of_mul (hXY ha.1) (hXY ha'.1) ha.2 ha'.2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedNeighborhood_congr {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ U) (hy : y ∈ U)
    (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {x} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {y}) (P : Ideal U) [P.IsPrime] : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount U x P = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount U y P := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount
  rw [dif_pos hx, dif_pos hy]
  have E : ∀ z : U, Ideal.span {algebraMap U (Localization.AtPrime P) z} =
      (Ideal.span {z}).map (algebraMap U (Localization.AtPrime P)) := fun z => by
    rw [Ideal.map_span, Set.image_singleton]
  rw [E, E, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_singleton hx, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_singleton hy, h]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedCenter_congr {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ U) (hy : y ∈ U)
    (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {x} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {y}) (b : ℕ) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre U x b = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre U y b := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre
  congr 1
  ext P
  constructor
  · rintro ⟨hP, hh, hb⟩
    exact ⟨hP, hh, le_of_le_of_eq hb (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedNeighborhood_congr hx hy h P)⟩
  · rintro ⟨hP, hh, hb⟩
    exact ⟨hP, hh, le_of_le_of_eq hb (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedNeighborhood_congr hx hy h P).symm⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.mem_gradedCenter_of_eq {V W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : V = W) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (b : ℕ) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hV : x ∈ V) (hW : x ∈ W) (hx : (⟨x, hV⟩ : V) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre V π b) : (⟨x, hW⟩ : W) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre W π b := by
  subst h; exact hx

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_mem_homogeneousLocalization (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (m : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.oddQuotientMonomial_neg_eq (c : K) (m : Fin r → ℤ) (M : ℕ) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c m (-(M : ℤ)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ^ M := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow]
  congr 1
  · rw [neg_smul, natCast_zsmul, smul_neg]
  · rw [zpow_neg, zpow_natCast, inv_pow]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.single_zero_pow (x : K) (N : ℕ) : (single 0 (x ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 x ^ N := by
  rw [single_pow, smul_zero]

end

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_pow_mul_single_pow {c : K} (hc : c ≠ 0) (m : Fin r → ℤ) (M : ℕ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * single m c ^ M = 1 := by
  rw [← mul_pow, mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c m hc, one_pow]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.exists_pow_mul_mem_of_mem_map {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {m : Fin r → ℤ} (hc : c ≠ 0) (hm : single m c ∈ R)
    (I : Ideal R) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m)
    (hx : x ∈ I.map (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m))) :
    ∃ (N : ℕ) (y : R), y ∈ I ∧ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m c ^ N := by
  unfold Ideal.map at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    refine hz.elim fun y hy => ⟨0, y, hy.1, ?_⟩
    rw [← hy.2, pow_zero, mul_one]; rfl
  | zero => exact ⟨0, 0, I.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    refine ha.elim fun N1 h1 => h1.elim fun y1 hy1 => hb.elim fun N2 h2 => h2.elim fun y2 hy2 => ?_
    refine ⟨N1 + N2, y1 * ⟨_, R.pow_mem hm N2⟩ + y2 * ⟨_, R.pow_mem hm N1⟩,
      I.add_mem (I.mul_mem_right _ hy1.1) (I.mul_mem_right _ hy2.1), ?_⟩
    show (y1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m c ^ N2 + (y2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m c ^ N1 = ((a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) + b) * single m c ^ (N1 + N2)
    rw [hy1.2, hy2.2, pow_add]; ring
  | smul a z _ hz =>
    refine hz.elim fun N h1 => h1.elim fun y hy => ?_
    refine ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hc hm).1 a.2).elim fun a0 ha0 => ha0.2.elim fun M hM => ?_
    refine ⟨N + M, ⟨a0, ha0.1⟩ * y, I.mul_mem_left _ hy.1, ?_⟩
    have E := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_pow_mul_single_pow hc m M
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.oddQuotientMonomial_neg_eq] at hM
    show a0 * (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ((a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * z) * single m c ^ (N + M)
    rw [hy.2, hM, pow_add]
    linear_combination (-(a0 * (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m c ^ N)) * E

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedCenter_across_overlap {R R' U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c c' : K} {m m' : Fin r → ℤ} {ρ ρ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {b : ℕ}
    [IsNoetherianRing R] [IsNoetherianRing R'] (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hR' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R') (hρ : ρ ∈ R)
    (hρ' : ρ' ∈ R') (hc : c ≠ 0) (hm : single m c ∈ R) (hc' : c' ≠ 0) (hm' : single m' c' ∈ R')
    (hT : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) (hT' : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m') (hsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {ρ} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {ρ'})
    (x : R) (hx : x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b) :
    ∃ (N : ℕ) (y : R'), y ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R' ρ' b ∧ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m' c' ^ N := by
  have h1 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) ρ b = (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b).map (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m)) :=
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_map_monomialInversion k K r R ρ b c m hc hm hR hρ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have h2 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m') ρ' b =
      (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R' ρ' b).map (Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted : R' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m')) :=
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_map_monomialInversion k K r R' ρ' b c' m' hc' hm' hR' hρ' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hxU : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted x.2
  have hxU' : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m' := by rw [← hT', hT]; exact hxU
  have m1 : (⟨_, hxU⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) ρ b := by
    rw [h1]; exact Ideal.mem_map_of_mem _ hx
  have m2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.mem_gradedCenter_of_eq (hT.symm.trans hT') ρ b hxU hxU' m1
  have hsp' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m') {ρ} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m') {ρ'} := by rw [← hT']; exact hsp
  have hρU : ρ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m' := by rw [← hT', hT]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hρ
  have m3 : (⟨_, hxU'⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m') ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m') ρ' b := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedCenter_congr hρU (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hρ') hsp' b]; exact m2
  rw [h2] at m3
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.exists_pow_mul_mem_of_mem_map hc' hm' _ _ m3

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {s : ℕ} {e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    {ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {cπ : FractionRing A} {nπ : Fin r → ℤ} {τ : Fin r → FractionRing A} {b : ℕ}
    (hI : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e ρ cπ nπ τ b) (w : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w ∈ R :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_mem (fun D => (hI.2.2.2.2.2.2.2.2.1 D).1) R
    (fun D => ⟨(hI.2.2.2.2.2.2.2.2.1 D).2.1, (hI.2.2.2.2.2.2.2.2.1 D).2.2.1⟩) w

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.ratioMonomial_inv (τ τ' : Fin r → FractionRing A) (w : Fin r → ℤ) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio τ τ' w)⁻¹ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio τ τ' (-w) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio
  rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun D _ => ?_
    rw [Pi.neg_apply, neg_neg, zpow_neg, inv_inv]
  · refine Finset.prod_congr rfl fun D _ => ?_
    rw [Pi.neg_apply, zpow_neg]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.generators_le {R R' U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C' S : Subalgebra A (FractionRing A)}
    {s s' : ℕ} {e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {e' : Fin s' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    {ρ ρ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {cπ cπ' : FractionRing A} {nπ nπ' : Fin r → ℤ}
    {τ τ' : Fin r → FractionRing A} {b : ℕ}
    (hI : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e ρ cπ nπ τ b) (hI' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R' e' ρ' cπ' nπ' τ' b)
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C' : Set (FractionRing A)))
    (hC'S : C' ≤ S) {c c' : FractionRing A} {m m' : Fin r → ℤ} (hc : c ≠ 0) (hm : single m c ∈ R)
    (hc' : c' ≠ 0) (hm' : single m' c' ∈ R') (hT : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) (hT' : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m')
    (hsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {ρ} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {ρ'})
    (hT0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart U : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (S : Set (FractionRing A)))
    {L L' : List (FractionRing A × (Fin r → ℤ))} (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList R ρ b τ L) (hL' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList R' ρ' b τ' L') :
    Submodule.span S {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ L} ≤ Submodule.span S {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ' L'} := by
  have := hI.2.2.1.2.1
  have := hI'.2.2.1.2.1
  have hτ' : ∀ D, τ' D ≠ 0 := fun D => (hI'.2.2.2.2.2.2.2.2.1 D).1
  have hRU : R ≤ U := by rw [hT]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hR'U : R' ≤ U := by rw [hT']; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hinv' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m' ∈ U := by rw [hT']; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_mem_homogeneousLocalization _ _ _
  refine Submodule.span_le.2 fun g hg => ?_
  refine (List.mem_map.1 hg).elim fun p hp => ?_
  rw [← hp.2]
  have hp1 := hL.2.1 p hp.1
  refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.gradedCenter_across_overlap hI.2.2.1.1 hI'.2.2.1.1 hI.2.2.1.2.2.1 hI'.2.2.1.2.2.1 hc hm hc' hm' hT hT' hsp
    ⟨_, hp1.2.fst⟩ hp1.2.snd).elim fun N hN => hN.elim fun y hy => ?_
  have hyv : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single (p.2 + N • m') (p.1 * c' ^ N) := by
    rw [hy.2]; simp only [single_pow, single_mul_single]
  have hyR : (single (p.2 + N • m') (p.1 * c' ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ R' := hyv ▸ y.2
  have hyc : (⟨_, hyR⟩ : R') ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R' ρ' b := by
    have e0 : (⟨_, hyR⟩ : R') = y := Subtype.ext hyv.symm
    rw [e0]; exact hy.1
  have hsq := hL'.2.2.2 _ _ hyR hyc
  have h1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' (p.1 * c' ^ N) (p.2 + N • m') ∈ Submodule.span C' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ' L'} :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_of_single_mem_span_squareNorm (x := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' (p.1 * c' ^ N) (p.2 + N • m')) hC' hsq
  have h2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_le hC'S h1
  have E : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' c' m')⁻¹ ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' c' m' ^ N = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero hτ' hc' m'), one_pow]
  have key : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ p.1 p.2 = ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' c' m')⁻¹ ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio τ τ' p.2) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' (p.1 * c' ^ N) (p.2 + N • m') := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_mul hτ', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_pow hτ', ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_mul_weightsRatio hτ' τ p.1 p.2]
    linear_combination (-(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' p.1 p.2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio τ τ' p.2)) * E
  have hz : (single 0 ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' c' m')⁻¹ ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio τ τ' p.2) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ U := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.single_zero_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_normQuotient_inv, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_weightsRatio]
    exact U.mul_mem (U.pow_mem (U.mul_mem (U.pow_mem hinv' 2) (hR'U (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant hI' _))) _)
      (U.mul_mem (hRU (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant hI _)) (hR'U (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant hI' _)))
  have hz' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hT0 hz
  show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ p.1 p.2 ∈ _
  rw [key]
  have := Submodule.smul_mem (Submodule.span S {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ' L'}) (⟨_, hz'⟩ : S) h2
  rw [Subalgebra.smul_def, smul_eq_mul] at this
  exact this

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.CentersAcrossOverlaps
