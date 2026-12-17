import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDegreeZeroSide
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDivisorIdeals
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.SquaredPi
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapPiInverse
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mul_le {X V T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ cπ' a a' : K} {nπ nπ' μ μ' : Fin r → ℤ} (hXV : X ≤ V)
    (hTV : T ≤ V) (hpi : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted T cπ' nπ') (hf' : single μ' a' ∈ V) (hπ' : single nπ' cπ' ∈ V)
    (ha' : a' ≠ 0) (hcπ' : cπ' ≠ 0) (hff : single μ' a' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ ∈ V) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V (cπ' * a') (nπ' + μ') := by
  have hV : V ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V (cπ' * a') (nπ' + μ') := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted
  have hi : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (cπ' * a') (nπ' + μ') ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V (cπ' * a') (nπ' + μ') := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted
  have h1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V (cπ' * a') (nπ' + μ') := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_eq_single_mul ha' cπ' nπ' μ']
    exact Subalgebra.mul_mem _ (hV hf') hi
  have h2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V (cπ' * a') (nπ' + μ') := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_eq_single_mul hcπ' a' μ' nπ', mul_comm a' cπ', add_comm μ' nπ']
    exact Subalgebra.mul_mem _ (hV hπ') hi
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mono hXV ?_
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_mul]
  refine Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mono hTV h1 hpi) ?_
  have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ = (single μ' a' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ' := by
    rw [mul_comm (single μ' a'), mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse a' μ' ha', mul_one]
  rw [e]
  exact Subalgebra.mul_mem _ (hV hff) h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_zeroPart_le {D : Fin r} {X V U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c c' cτ cτ' : K} {n n' mτ : Fin r → ℤ}
    (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D X cτ mτ) (ht' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D V cτ' mτ) (hc : c ≠ 0) (hπ : single n c ∈ X) (hc' : c' ≠ 0)
    (hπ' : single n' c' ∈ V) (h1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X c n ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V c' n') (hVU : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D V ≤ U) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) (c ^ 2 * cτ ^ (-(n D))) (2 • n - (n D) • mτ) ≤
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted U (c' ^ 2 * cτ' ^ (-(n' D))) (2 • n' - (n' D) • mτ) := by
  intro x hx
  have hW : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) (c ^ 2 * cτ ^ (-(n D))) (2 • n - (n D) • mτ) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X y).1 hy).2) ?_)
    refine Set.singleton_subset_iff.2 ?_
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_eq_monomialPower]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_mem_weightZero _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_degree_eq_zero ht.weight_eq_two) _
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_zeroPart_piInverted ht' hc' hπ' (h1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.zeroPart_piInverted_le ht hc hπ hx)) (hW hx)
  exact Algebra.adjoin_mono (Set.union_subset_union hVU subset_rfl) this

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.overlap_pi_clause {R R' T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {S : Subalgebra A (FractionRing A)}
    {s s' : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {zG' : Fin s' → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {cπ cπ' : FractionRing A} {nπ nπ' : Fin r → ℤ} {τ τ' : Fin r → FractionRing A} {Dset : Finset (Fin r)}
    {dG dG' : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) (hI' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R' zG' cπ' nπ' τ' Dset dG') (hRT : R ≤ T) (hR'T : R' ≤ T)
    (hT0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (S : Set (FractionRing A)))
    {p p' t : FractionRing A} (hp : (single 0 p : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ cπ nπ)
    (hp' : (single 0 p' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ' cπ' nπ') (ht : t ∈ S) (n : ℕ) (hpn : p' ^ n = t * p) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted T cπ' nπ' := by
  have hc : cπ ≠ 0 := hI.2.2.2.2.2.2.2.1
  have hπ : single nπ cπ ∈ R := hI.2.2.2.2.2.2.2.2.1
  have hc' : cπ' ≠ 0 := hI'.2.2.2.2.2.2.2.1
  have hπ' : single nπ' cπ' ∈ R' := hI'.2.2.2.2.2.2.2.2.1
  have hs := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem hI hc hπ
  have hs' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem hI' hc' hπ'
  have e1 : (single nπ' cπ' ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' nπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 p' := by
    rw [hp']
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient τ' cπ' nπ').symm
  have e2 : (single nπ cπ ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 p := by
    rw [hp]
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient τ cπ nπ).symm
  have Ekey : (single nπ' cπ' ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' nπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ n =
      single 0 t * (single nπ cπ ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ) := by
    rw [e1, e2, single_pow, smul_zero, hpn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mul]
  have E1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse cπ nπ hc
  have E2n : (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ (2 * n) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' ^ (2 * n) = 1 := by
    rw [← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse cπ' nπ' hc', one_pow]
  have E3n : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' nπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n = 1 := by
    rw [← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mul_neg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ne_zero_or_eq_zero hI' hs'), one_pow]
  have key : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ = single nπ cπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ * single 0 t * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' ^ (2 * n) *
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n := by
    linear_combination (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' ^ (2 * n) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n) * Ekey +
      (-_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' nπ' ^ n * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n) * E2n + (-_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) * E3n +
      (single nπ cπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ * single 0 t * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ' nπ' ^ (2 * n) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ' (-nπ') ^ n) * E1
  rw [key]
  have hT : T ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted T cπ' nπ' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted
  have hns : ∀ D ∉ Dset, (-nπ') D = 0 := fun D hD => by simp [hs' D hD]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    (hT (hRT hπ)) (hT (hRT (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI hs)))) (hT (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hT0 ht)))
    (Subalgebra.pow_mem _ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted _)) (Subalgebra.pow_mem _ (hT (hR'T (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI' hns))) _)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapPiInverse
