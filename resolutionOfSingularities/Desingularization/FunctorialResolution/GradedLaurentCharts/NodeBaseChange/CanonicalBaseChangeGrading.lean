import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.OddElementDescent
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalZeroPartBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceLocalizationFiniteness
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeGrading
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.isGradedSubalgebra_baseChange {φ : K →+* K'} {B : Set K'} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) := by
  intro z hz n
  have key : ∀ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component n (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.component_coefficientMap φ _ n
      rw [e]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (hR _ x.2 n)
    | zero =>
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_zero, Finsupp.coe_zero, Pi.zero_apply, single_zero]
      exact Subalgebra.zero_mem _
    | add a b _ _ ha hb =>
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_add, Finsupp.add_apply, single_add] at ha hb ⊢
      exact Subalgebra.add_mem _ ha hb
    | smul c a _ ha =>
      obtain ⟨c1, -, ec⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.constant_coeff_mem c.2 (T := ⊤) (fun _ _ => Algebra.mem_top)
      rw [Subalgebra.smul_def, smul_eq_mul, ec, mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous n _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single 0 c1), sub_zero]
      exact Subalgebra.mul_mem _ ha (by rw [← ec]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_le φ B R c.2)
  exact key z (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_combinationSpan_of_mem_baseChange hz)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.weightTwoUnits_baseChange {φ : K →+* K'} {B : Set K'} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Dset : Finset (Fin r)} {τ : Fin r → K}
    (hu : ∀ D ∈ Dset, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) :
    ∀ D ∈ Dset, φ (τ D) ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (φ (τ D)) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R ∧
      single (-(2 • Pi.single D (1 : ℤ))) (φ (τ D))⁻¹ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R := by
  intro D hD
  obtain ⟨h1, h2, h3, h4⟩ := hu D hD
  refine ⟨(map_ne_zero φ).2 h1, ?_, ?_, ?_⟩
  · have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (φ := φ) (B := B) h2
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single] at this
  · have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (φ := φ) (B := B) h3
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single, map_inv₀] at this
  · have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (φ := φ) (B := B) h4
    rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single, map_one] at this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.adjoin_union_image_eq {φ₁ φ₂ : K →+* K'} {B : Set K'} (C C' : Set K) :
    Algebra.adjoin k (φ₁ '' C ∪ φ₂ '' C' ∪ B) =
      Algebra.adjoin k ((Algebra.adjoin k (φ₁ '' C ∪ B) : Set K') ∪ Algebra.adjoin k (φ₂ '' C' ∪ B)) := by
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le (Set.union_subset ?_ ?_))
  · rintro x ((hx | hx) | hx)
    · exact Or.inl (Algebra.subset_adjoin (Or.inl hx))
    · exact Or.inr (Algebra.subset_adjoin (Or.inl hx))
    · exact Or.inl (Algebra.subset_adjoin (Or.inr hx))
  · exact Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl hx)))
      (fun x hx => Algebra.subset_adjoin (Or.inr hx)))
  · exact Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl (Or.inr hx)))
      (fun x hx => Algebra.subset_adjoin (Or.inr hx)))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.traceIdeal_transfer {R R' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hfg : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).FG) {c c' : K}
    {m m' : Fin r → ℤ} (hc : c ≠ 0) (hm : single m c ∈ R) (hc' : c' ≠ 0) (hm' : single m' c' ∈ R')
    (hTT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R' c' m') (z : R') (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R') :
    ∃ (M : ℕ) (y : R), y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ∧ (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m c ^ M = y := by
  obtain ⟨h1, h2⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.traceIdeal_ascends hc' hm' D z hz
  have h3 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_traceIdeal_congr hTT.symm D h1 (hTT ▸ h1) h2
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_descends_from_localization k K r R D c m hR hfg hc hm _ h3

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_traceBlowupChart {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} {c a a' : K} {m μ μ' : Fin r → ℤ} {M : ℕ} {y : R}
    (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R) (he : (single μ' a' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m c ^ M = y) :
    single (μ' + M • m - μ) (a' * c ^ M * a⁻¹) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ := by
  have h : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ := Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
  rw [← he, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_pow, single_mul_single, single_mul_single, ← sub_eq_add_neg] at h
  exact h

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeGrading
