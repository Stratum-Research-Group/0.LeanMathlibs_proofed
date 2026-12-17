import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildGoodTerms
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDegreeZeroSide
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.CentersAcrossOverlaps
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
namespace Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.DegreeZeroLocalization
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.homogeneousLocalization_eq_degree_zero {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {τ : Fin r → K} (hτ : ∀ D, τ D ≠ 0) (htp : ∀ w, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w ∈ Y)
    {c : K} {w : Fin r → ℤ} (hc : c ≠ 0) (hY : single w c ∈ Y) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y c w = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ c w) 0 := by
  have E1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c w hc
  have E2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ c w) (0 : Fin r → ℤ) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero hτ hc w)
  have E3 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient τ c w
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hx) ?_))
    (Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hx) ?_))
  · rw [Set.singleton_subset_iff]
    have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c w = single w c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ c w) 0 := by
      linear_combination (-(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * E2 + (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ c w) 0 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c w) * E3 +
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ c w) 0 * single w c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ w) * E1
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hY) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (htp w)))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_mem_homogeneousLocalization _ _ _)
  · rw [Set.singleton_subset_iff]
    have e : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ c w) 0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c w ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-w) := by
      rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_normQuotient_inv]; unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse; rw [neg_zero]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_mem_homogeneousLocalization _ _ _) 2) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (htp _))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.offDegreeZero_homogeneousLocalization_le (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (w : Fin r → ℤ) (cπ : K) (nπ : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y c w) cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted Y cπ nπ) c w :=
  Algebra.adjoin_le (Set.union_subset (Algebra.adjoin_le (Set.union_subset
    (fun _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hx)) (Set.singleton_subset_iff.2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_mem_homogeneousLocalization _ _ _))))
    (Set.singleton_subset_iff.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.coordinateIdeal_span_le {Y V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hYV : Y ≤ V) {cπ cπ' : K} {nπ nπ' : Fin r → ℤ}
    (hoff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted Y cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V cπ' nπ') (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V ((fun x : Y => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D Y cπ nπ : Set Y)) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D V cπ' nπ' := by
  have key : ∀ y : Y, y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D Y cπ nπ → Subalgebra.inclusion hYV y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D V cπ' nπ' := by
    intro y hy
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      refine Ideal.subset_span ?_
      obtain ⟨N, h, hh, e, hN⟩ := hx
      exact ⟨N, h, hoff hh, e, hN⟩
    | zero => rw [map_zero]; exact Ideal.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
    | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  refine Ideal.span_le.2 fun z hz => ?_
  obtain ⟨y, hy, hyz⟩ := hz
  have e : z = Subalgebra.inclusion hYV y := Subtype.ext hyz.symm
  rw [e]; exact key y hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.coordinateIdeal_localization_le {Y V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {w : Fin r → ℤ} (hc : c ≠ 0) (hY : single w c ∈ Y)
    (hV : V = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y c w) (cπ : K) (nπ : Fin r → ℤ) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D V cπ nπ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V ((fun x : Y => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D Y cπ nπ : Set Y)) := by
  subst hV
  refine Ideal.span_le.2 fun f hf => ?_
  obtain ⟨N, h, hh, e, hN⟩ := hf
  obtain ⟨f0, hf0, a, ha⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hc hY).1 f.2
  obtain ⟨h0, hh0, a', ha'⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hc (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hY)).1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.offDegreeZero_homogeneousLocalization_le Y c w cπ nπ hh)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.oddQuotientMonomial_neg_eq] at ha ha'
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have Ea := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_pow_mul_single_pow hc w a
  have Ea' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_pow_mul_single_pow hc w a'
  have hf0e : f0 = (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single w c ^ a := by
    rw [ha]; linear_combination (-f0) * Ea
  have hh0e : h0 = h * single w c ^ a' := by
    rw [ha']; linear_combination (-h0) * Ea'
  have hF : f0 * single w c ^ a' ∈ Y := Y.mul_mem hf0 (Y.pow_mem hY _)
  have hFI : (⟨_, hF⟩ : Y) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D Y cπ nπ := by
    refine Ideal.subset_span ⟨N' + 1, h0 * single w c ^ (a * (N' + 1) + a' * N'),
      Subalgebra.mul_mem _ hh0 (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hY) _), ?_, hN⟩
    show (f0 * single w c ^ a') ^ (N' + 1) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * (h0 * single w c ^ (a * (N' + 1) + a' * N'))
    rw [hf0e, hh0e, mul_pow, mul_pow, e]
    ring
  have hiV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c w ^ (a + a') ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y c w := Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.monomialInverse_mem_homogeneousLocalization _ _ _) _
  have ef : f = ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hF⟩ * ⟨_, hiV⟩ := by
    apply Subtype.ext
    show (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = f0 * single w c ^ a' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c w ^ (a + a')
    rw [ha, pow_add]
    linear_combination (-(f0 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c w ^ a)) * Ea'
  rw [ef, mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨_, hF⟩, hFI, rfl⟩)

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.degreeZero_localization {Y V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C T : Subalgebra A (FractionRing A)}
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C : Set (FractionRing A)))
    (hCT : C ≤ T) {q : FractionRing A} (hq : q ≠ 0) (hqY : (single 0 q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Y)
    (hqT : q⁻¹ ∈ T) (hV : V = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y q 0) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart V) :
    x ∈ (fun x => single 0 x) '' (T : Set (FractionRing A)) := by
  subst hV
  have hx2 := Algebra.mem_inf.1 hx
  refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.exists_eq_mul_of_mem_monomialInverted hq hqY hx2.1 hx2.2).elim fun z hz => hz.2.elim fun N hN => ?_
  have hz1 : z ∈ (fun x => single 0 x) '' (C : Set (FractionRing A)) := by rw [← hC]; exact hz.1
  refine hz1.elim fun z0 hz0 => ⟨z0 * q⁻¹ ^ N, T.mul_mem (hCT hz0.1) (T.pow_mem hqT N), ?_⟩
  show single 0 (z0 * q⁻¹ ^ N) = x
  rw [hN, ← hz0.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mul, zpow_neg, zpow_natCast, inv_pow]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.mul_inv_mem_of_mem_span {S T : Subalgebra A (FractionRing A)} (hST : S ≤ T) {G : Set (FractionRing A)}
    {d x : FractionRing A} (hG : ∀ g ∈ G, g * d⁻¹ ∈ T) (hx : x ∈ Submodule.span S G) : x * d⁻¹ ∈ T := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hG y hy
  | zero => rw [zero_mul]; exact T.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact T.add_mem ha hb
  | smul s a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact T.mul_mem (hST s.2) ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.uniformizer_invariant {R R' T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {S : Subalgebra A (FractionRing A)}
    {s s' : ℕ} {e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {e' : Fin s' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    {ρ ρ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {cπ cπ' : FractionRing A} {nπ nπ' : Fin r → ℤ}
    {τ τ' : Fin r → FractionRing A} {b b' : ℕ}
    (hI : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e ρ cπ nπ τ b) (hI' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R' e' ρ' cπ' nπ' τ' b') (hRT : R ≤ T) (hR'T : R' ≤ T)
    (hT0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (S : Set (FractionRing A)))
    {t : FractionRing A} (ht : t ∈ S) (n : ℕ) (hpn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ' cπ' nπ' ^ n = t * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient τ cπ nπ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted T cπ' nπ' := by
  have hc : cπ ≠ 0 := hI.2.2.2.2.1
  have hπ : single nπ cπ ∈ R := hI.2.2.2.2.2.1
  have hc' : cπ' ≠ 0 := hI'.2.2.2.2.1
  have hτ' : ∀ D, τ' D ≠ 0 := fun D => (hI'.2.2.2.2.2.2.2.2.1 D).1
  have Ekey : (single nπ' cπ' ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' nπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ n =
      single 0 t * (single nπ cπ ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ) := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.single_zero_pow, hpn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mul]
  have E1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse cπ nπ hc
  have E2n : (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ (2 * n) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' ^ (2 * n) = 1 := by
    rw [← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse cπ' nπ' hc', one_pow]
  have E3n : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' nπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n = 1 := by
    rw [← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mul_neg (fun D => Or.inl (hτ' D)), one_pow]
  have key : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ = single nπ cπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ * single 0 t * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' ^ (2 * n) *
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n := by
    linear_combination (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' ^ (2 * n) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n) * Ekey +
      (-_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' nπ' ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n) * E2n + (-_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) * E3n +
      (single nπ cπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ * single 0 t * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' ^ (2 * n) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n) * E1
  rw [key]
  have hT : T ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted T cπ' nπ' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    (hT (hRT hπ)) (hT (hRT (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant hI _)))) (hT (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hT0 ht)))
    (Subalgebra.pow_mem _ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted _)) (Subalgebra.pow_mem _ (hT (hR'T (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant hI' _))) _)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.DegreeZeroLocalization
