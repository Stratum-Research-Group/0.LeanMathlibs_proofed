import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.RootFactorization
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDegreeZeroSide
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mul (x y : FractionRing A) :
    (single 0 (x * y) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 x * single 0 y := by
  rw [single_mul_single, add_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.le_traceBlowupChart (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (a : FractionRing A) (μ : Fin r → ℤ) :
    R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mem_zeroPart {D : Fin r} {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {x : FractionRing A}
    (hx : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ X) : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X :=
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X _).2 ⟨hx, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.constants_le_weightZero D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _)⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.degreeZeroPart_side_eq_of_monomialInverted_eq {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C C' : Subalgebra A (FractionRing A)}
    {s s' : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {zG' : Fin s' → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {cπ cπ' : FractionRing A} {nπ nπ' : Fin r → ℤ} {τ τ' : Fin r → FractionRing A} {Dset : Finset (Fin r)}
    {dG dG' : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) (hI' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R' zG' cπ' nπ' τ' Dset dG')
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C : Set (FractionRing A)))
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C' : Set (FractionRing A)))
    {c c' : FractionRing A} {m m' : Fin r → ℤ} (hc : c ≠ 0) (hm : single m c ∈ R)
    (hc' : c' ≠ 0) (hm' : single m' c' ∈ R') (hTT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m')
    (hT0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => single 0 x) '' (Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C') : Set (FractionRing A)))
    {D : Fin r} {a a' : FractionRing A} {μ μ' : Fin r → ℤ} (ha : a ≠ 0) (hf : single μ a ∈ R) (ha' : a' ≠ 0)
    (hf' : single μ' a' ∈ R') (hft : ∀ z : R', z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R' →
      ∃ M : ℕ, ∃ y : R, y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ∧ (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * single m c ^ M = y)
    {N N' : ℕ} (he : single (μ' + N • m - μ) (a' * c ^ N * a⁻¹) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ)
    (he' : single (μ + N' • m' - μ') (a * c' ^ N' * a'⁻¹) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ') :
    ∃ Qv : FractionRing A, Qv ≠ 0 ∧ (single 0 Qv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ) ∧
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ')) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ)) Qv 0 ∧
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ') =
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ) Qv 0 ∧
      (∃ x' : FractionRing A, (single 0 x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ') ∧
        ∃ s ∈ Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C'), Qv⁻¹ = x' * s) ∧
      single μ a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ' ∈
        Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ') := by
  set X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ with hXdef
  set X' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R' a' μ' with hX'def
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu' := hI'.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ D ≠ 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights_ne_zero fun D hD => (hu D hD).1
  have hτ' : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ' D ≠ 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights_ne_zero fun D hD => (hu' D hD).1
  have hμ : ∀ D ∉ Dset, μ D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem hI ha hf
  have hμ' : ∀ D ∉ Dset, μ' D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem hI' ha' hf'
  have hm0 : ∀ D ∉ Dset, m D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem hI hc hm
  have hm'0 : ∀ D ∉ Dset, m' D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.weight_eq_zero_of_single_mem hI' hc' hm'
  have hwe : ∀ D ∉ Dset, (μ' + N • m - μ) D = 0 := fun D hD => by simp [hμ D hD, hμ' D hD, hm0 D hD]
  have hwe' : ∀ D ∉ Dset, (μ + N' • m' - μ') D = 0 := fun D hD => by simp [hμ D hD, hμ' D hD, hm'0 D hD]
  have hRX : R ≤ X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.le_traceBlowupChart D R a μ
  have hRX' : R' ≤ X' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.le_traceBlowupChart D R' a' μ'
  have hRT : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hR'T : R' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m := hTT ▸ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hiHT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m := Algebra.subset_adjoin (Or.inr rfl)
  have hiH'T : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m := hTT ▸ (Algebra.subset_adjoin (Or.inr rfl) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m')
  set Qv := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) c m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) (a' * c ^ N * a⁻¹) (μ' + N • m - μ) with hQdef
  have hbe : a' * c ^ N * a⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero ha' (pow_ne_zero _ hc)) (inv_ne_zero ha)
  have hQne : Qv ≠ 0 := mul_ne_zero (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero hτ hc m) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero hτ hbe _)
  have hQs : (single 0 Qv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single m c ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) m *
      (single (μ' + N • m - μ) (a' * c ^ N * a⁻¹) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) (μ' + N • m - μ)) := by
    rw [hQdef, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient]
  have hSeX : single (μ' + N • m - μ) (a' * c ^ N * a⁻¹) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) (μ' + N • m - μ) ∈ X :=
    X.mul_mem (X.pow_mem he _) (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.tauTwist_maskedWeights_mem hu _ hwe))
  have htmX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) m ∈ X := hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.tauTwist_maskedWeights_mem hu _ hm0)
  have hQX : (single 0 Qv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ X := by
    rw [hQs]; exact X.mul_mem (X.mul_mem (X.pow_mem (hRX hm) _) htmX) hSeX
  set x' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ') (a * c' ^ N' * a'⁻¹) (μ + N' • m' - μ') with hx'def
  set s0 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) c m)⁻¹ ^ (N + 1) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) c' m')⁻¹ ^ N' *
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ') (μ + N' • m' - μ') with hs0def
  have hQinv : Qv⁻¹ = x' * s0 := by
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_mul_weightsRatio hτ' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) (a * c' ^ N' * a'⁻¹) (μ + N' • m' - μ')
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_mul_pow_div hτ] at h1
    rw [hQdef, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.normQuotient_mul_pow_div hτ, hs0def,
      show ∀ P Q' ρ : FractionRing A, x' * (P * Q' * ρ) = (x' * ρ) * P * Q' from fun _ _ _ => by ring, h1]
    have n1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero hτ hc m
    have n2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero hτ hc' m'
    have n3 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero hτ ha μ
    have n4 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero hτ ha' μ'
    simp only [inv_pow]
    field_simp
    ring
  have hx'Z : (single 0 x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X' := by
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mem_zeroPart ?_
    rw [hx'def, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient]
    exact X'.mul_mem (X'.pow_mem he' _) (hRX' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.tauTwist_maskedWeights_mem hu' _ hwe'))
  have hs0 : s0 ∈ Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C') := by
    have m1 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) c m)⁻¹ ∈ Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C') := by
      refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hT0 ?_
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_normQuotient_inv]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hiHT _) (hRT (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.tauTwist_maskedWeights_mem hu _ fun D hD => by simp [hm0 D hD]))
    have m2 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) c' m')⁻¹ ∈ Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C') := by
      refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hT0 ?_
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_normQuotient_inv]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hiH'T _) (hRT (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.tauTwist_maskedWeights_mem hu _ fun D hD => by simp [hm'0 D hD]))
    have m3 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightsRatio (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.maskedWeights Dset τ') (μ + N' • m' - μ') ∈
        Algebra.adjoin A ((C : Set (FractionRing A)) ∪ C') := by
      refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hT0 ?_
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_weightsRatio]
      have hnw : ∀ D ∉ Dset, (-(μ + N' • m' - μ')) D = 0 := fun D hD => by simp [hμ D hD, hμ' D hD, hm'0 D hD]
      exact Subalgebra.mul_mem _ (hRT (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.tauTwist_maskedWeights_mem hu _ hwe')) (hR'T (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.tauTwist_maskedWeights_mem hu' _ hnw))
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ m1 _) (Subalgebra.pow_mem _ m2 _)) m3
  have hiQ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Qv 0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 x' * single 0 s0 := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mul, ← hQinv, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero]
  have hiQV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Qv 0 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted X Qv 0 := Algebra.subset_adjoin (Or.inr rfl)
  have hXV : X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted X Qv 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have E3 : (single 0 Qv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse Qv 0 = 1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse Qv 0 hQne
  have hiH : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted X Qv 0 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.inv_eq_of_relations (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c m hc) hQs E3]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hXV (hRX hm)) (hXV hSeX))
      (hXV htmX)) hiQV
  have hTV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted X Qv 0 := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hXV (hRX hx)) ?_)
    exact Set.singleton_subset_iff.2 hiH
  have Ee : single (μ' + N • m - μ) (a' * c ^ N * a⁻¹) = single μ' a' * single m c ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ := by
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow, single_mul_single, sub_eq_add_neg]
  have hff : single μ a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted X Qv 0 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mul_eq_of_relations N hQs E3 Ee (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse a μ ha) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse a' μ' ha')]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (hXV (hRX hm)) _) (hXV he)) (hXV (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.tauTwist_maskedWeights_mem hu _ hwe))))
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hXV (hRX hm)) _) (hXV htmX))) hiQV
  have hX'V : X' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted X Qv 0 := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hTV (hR'T hx)) ?_)
    rintro _ ⟨z, hz, rfl⟩
    have H := hft z hz
    refine H.elim fun M hM => hM.elim fun yz hyz => ?_
    show (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a' μ' ∈ _
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mul_eq_of_pow_relations M hyz.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse a μ ha) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c m hc)]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hXV ?_) hff) (Subalgebra.pow_mem _ hiH _)
    exact Algebra.subset_adjoin (Or.inr ⟨yz, hyz.1, rfl⟩)
  have hV : Algebra.adjoin k ((X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ X') = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted X Qv 0 := by
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset hXV hX'V)) ?_
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
    refine Set.singleton_subset_iff.2 ?_
    rw [hiQ]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X' _).1 hx'Z).1)) ?_
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_zero_mem_of_mem_adjoin (fun x hx => Algebra.subset_adjoin (Or.inl (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hx))))
      (fun x hx => Algebra.subset_adjoin (Or.inr (hRX' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC' hx)))) hs0
  have hU : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X') =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) Qv 0 := by
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted hx) ?_)) ?_
    · intro x hx
      have hx2 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D X' x).1 hx
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_monomialInverted_zeroPart hQne hQX (hX'V hx2.1) hx2.2
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
    refine Set.singleton_subset_iff.2 ?_
    rw [hiQ]
    refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr hx'Z)) ?_
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_zero_mem_of_mem_adjoin (fun x hx => Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mem_zeroPart (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hx)))))
      (fun x hx => Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mem_zeroPart (hRX' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC' hx))))) hs0
  exact ⟨Qv, hQne, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mem_zeroPart hQX, hU, hV, ⟨x', hx'Z, s0, hs0, hQinv⟩, hV ▸ hff⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDegreeZeroSide
