import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.OddGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.RootFactorization
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealFlatBaseChange
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalZeroPartBaseChange
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_zeroPart {φ : K →+* K'} {B : Set K'} {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) := by
  refine le_antisymm ?_ ?_
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap]
      exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hx.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_weightZeroSubalgebra φ D hx.2⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_baseChange_of_mem hb, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.constants_le_weightZero D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _)⟩
  · intro z hz
    have hz2 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).1 hz
    have key : ∀ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B X, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, rfl⟩ := hy
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.directionProjection_coefficientMap]
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem hX D 0 x.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mem_weightZero D 0 _ rfl⟩)
      | zero => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero]; exact Subalgebra.zero_mem _
      | add a b _ _ ha hb => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_add]; exact Subalgebra.add_mem _ ha hb
      | smul c a _ ha =>
        rw [Subalgebra.smul_def, smul_eq_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mul_weightZero D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.constants_mem_weightZeroSubalgebra D c.2)]
        exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_le φ B _ c.2) ha
    have := key z (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_combinationSpan_of_mem_baseChange hz2.1)
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_of_weightZero D hz2.2] at this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.le_traceBlowupChart (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (a : K) (μ : Fin r → ℤ) : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_traceBlowupChart {φ : K →+* K'} {B : Set K'} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hN : IsNoetherianRing R) (D : Fin r) (a : K) (μ : Fin r → ℤ)
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) (hfl : ψ.Flat) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ a) μ := by
  have hψ' : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := fun x => (hψ x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap φ _)
  have hRb := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.le_traceBlowupChart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (φ a) μ
  refine le_antisymm ?_ ?_
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap]
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | ⟨t, ht, rfl⟩
        · exact hRb (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hx)
        · rw [map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_monomialInverse]
          exact Algebra.subset_adjoin (Or.inr ⟨ψ t, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_traceIdeal R D φ B hR ψ hψ' t ht, by
            show ((ψ t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ a) μ = _; rw [hψ']⟩)
      | algebraMap c => exact hRb (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (R.algebraMap_mem c))
      | add x y _ _ h1 h2 => rw [map_add]; exact Subalgebra.add_mem _ h1 h2
      | mul x y _ _ h1 h2 => rw [map_mul]; exact Subalgebra.mul_mem _ h1 h2
    · rintro _ ⟨b, hb, rfl⟩
      exact hRb (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_baseChange_of_mem hb)
  · refine Algebra.adjoin_le (Set.union_subset (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_mono (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.le_traceBlowupChart D R a μ) hx) ?_)
    rintro _ ⟨y, hy, rfl⟩
    have hy2 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_flatBaseChange_eq_span k K K' r R D φ B hR hN ψ hψ hfl y).1 hy
    clear hy
    show (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ a) μ ∈ _
    induction hy2 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t, ht, rfl⟩ := hz
      show AddMonoidAlgebra.ofCoeff _ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ a) μ ∈ _
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_monomialInverse, ← map_mul]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩))
    | zero => show (0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * _ ∈ _; rw [zero_mul]; exact Subalgebra.zero_mem _
    | add x y _ _ h1 h2 =>
      show ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) + y) * _ ∈ _; rw [add_mul]; exact Subalgebra.add_mem _ h1 h2
    | smul c x _ h =>
      show ((c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * x) * _ ∈ _
      rw [mul_assoc]
      exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_mono (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.le_traceBlowupChart D R a μ) c.2) h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.component_zero_of_mem_degreeZeroSubalgebra {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K' r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component 0 z = z := by
  rw [← coeff_inj]
  ext n
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · by_contra hne
    apply h
    funext D
    have hW : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K' r D := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.constants_le_weightZero D hz
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff] at hW
    exact (hW n (Finsupp.mem_support_iff.2 (Ne.symm hne))).symm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.constant_coeff_mem {B : Set K'} {c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hc : c ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B)) {T : Subalgebra k K'}
    (hB : B ⊆ T) : ∃ x ∈ T, c = single 0 x := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨b, hb, rfl⟩ := hx; exact ⟨b, hB hb, rfl⟩
  | algebraMap a => exact ⟨algebraMap k K' a, T.algebraMap_mem a, by rw [AddMonoidAlgebra.coe_algebraMap]; rfl⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨x1, m1, rfl⟩ := h1; obtain ⟨y1, m2, rfl⟩ := h2
    exact ⟨x1 + y1, T.add_mem m1 m2, by rw [single_add]⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨x1, m1, rfl⟩ := h1; obtain ⟨y1, m2, rfl⟩ := h2
    exact ⟨x1 * y1, T.mul_mem m1 m2, by rw [single_mul_single, add_zero]⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.degreeZeroPart_baseChange {φ : K →+* K'} {B : Set K'} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {C : Set K}
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' C) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) =
      (fun x => single 0 x) '' (Algebra.adjoin k (φ '' C ∪ B) : Set K') := by
  set T := Algebra.adjoin k (φ '' C ∪ B)
  ext z
  constructor
  · intro hz
    have key : ∀ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R, ∃ x ∈ T, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component 0 w = single 0 x := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, rfl⟩ := hy
        have h0 : (single 0 ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :=
          ⟨hR _ x.2 0, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
        rw [hC] at h0
        obtain ⟨c, hc, hce⟩ := h0
        refine ⟨φ c, Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩), ?_⟩
        have e := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation K r) hce
        simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single] at e
        show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = _
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_mapRingHom, ← e]
      | zero => exact ⟨0, T.zero_mem, by simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component]⟩
      | add a b _ _ ha hb =>
        obtain ⟨x1, m1, e1⟩ := ha; obtain ⟨y1, m2, e2⟩ := hb
        refine ⟨x1 + y1, T.add_mem m1 m2, ?_⟩
        rw [single_add, ← e1, ← e2]; simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, single_add]
      | smul c a _ ha =>
        obtain ⟨x1, m1, e1⟩ := ha
        obtain ⟨c1, mc, ec⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.constant_coeff_mem c.2 (T := T) (fun b hb => Algebra.subset_adjoin (Or.inr hb))
        refine ⟨x1 * c1, T.mul_mem m1 mc, ?_⟩
        rw [Subalgebra.smul_def, smul_eq_mul, ec, mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous 0 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single 0 c1), sub_zero, e1,
          single_mul_single, add_zero]
    obtain ⟨x, hx, e⟩ := key z (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_combinationSpan_of_mem_baseChange hz.1)
    exact ⟨x, hx, by show single 0 x = z; rw [← e, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.component_zero_of_mem_degreeZeroSubalgebra hz.2]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
    show (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | hb
      · have h0 : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := by rw [hC]; exact ⟨c, hc, rfl⟩
        rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange h0.1
      · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_baseChange_of_mem hb
    | algebraMap a =>
      have e : (single 0 (algebraMap k K' a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) a := by
        rw [AddMonoidAlgebra.coe_algebraMap]; rfl
      rw [e]; exact Subalgebra.algebraMap_mem _ a
    | add x y _ _ h1 h2 => rw [single_add]; exact Subalgebra.add_mem _ h1 h2
    | mul x y _ _ h1 h2 =>
      have := Subalgebra.mul_mem _ h1 h2
      rwa [single_mul_single, add_zero] at this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.weight_support_baseChange {φ : K →+* K'} {B : Set K'} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {Dset : Finset (Fin r)}
    (hw : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0)
    {b : K'} {m : Fin r → ℤ} (hb : b ≠ 0) (h : single m b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : ∀ D ∉ Dset, m D = 0 := by
  intro D hD
  by_contra hmD
  have key : ∀ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component m w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component m (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.component_coefficientMap φ _ m
      rw [e]
      by_cases h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component m (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0
      · rw [h0, map_zero]
      · exact absurd (hw _ (hR _ x.2 m) m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component m _) h0 D hD) hmD
    | zero => simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component]
    | add a b _ _ ha hb =>
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_add, Finsupp.add_apply, single_add] at ha hb ⊢
      rw [ha, hb, add_zero]
    | smul c a _ ha =>
      obtain ⟨c1, -, ec⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.constant_coeff_mem c.2 (T := ⊤) (fun _ _ => Algebra.mem_top)
      rw [Subalgebra.smul_def, smul_eq_mul, ec, mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous m _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single 0 c1), sub_zero, ha,
        zero_mul]
  have := key _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_combinationSpan_of_mem_baseChange h)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_single, Finsupp.single_eq_same] at this
  exact hb (by simpa using congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r => f.coeff m) this)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.oddIdeal_baseChange_fg {φ : K →+* K'} {B : Set K'} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hN : IsNoetherianRing R) (D : Fin r) (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
    (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)).FG := by
  have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map ψ := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal, Ideal.map_span]
    refine le_antisymm (Ideal.span_le.2 fun f hf => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.oddElements_mem_span_image R D φ B hR ψ hψ f hf) ?_
    exact Ideal.span_le.2 (fun _ ⟨g, hg, he⟩ => he ▸ Ideal.subset_span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_oddElements R D φ B ψ hψ g hg))
  rw [e]
  exact Ideal.FG.map (IsNoetherian.noetherian _) _

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalZeroPartBaseChange
