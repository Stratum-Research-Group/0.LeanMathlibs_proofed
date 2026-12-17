import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.OddGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceLocalizationFiniteness
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealFlatBaseChange
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceGeneratorBaseChange
universe u

section

open AddMonoidAlgebra

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_mem_baseChange (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ x ▸ Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.component_mul_constant (B : Set K') {β : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hβ : β ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (β * z) n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component z n * β := by
  rw [mul_comm, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous z β 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_degree_zero B _ hβ), sub_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.isGradedSubalgebra_baseChange (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) := by
  have key : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R, ∀ n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component z n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      intro n
      refine hx.elim fun a ha => ?_
      rw [← ha, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.component_coefficientMap]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coefficientMap_mem_baseChange φ B R (hR _ a.2 n)
    | zero => intro n; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero]; exact zero_mem _
    | add x y _ _ h1 h2 => intro n; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add]; exact add_mem (h1 n) (h2 n)
    | smul c x _ h =>
      intro n
      rw [Subalgebra.smul_def, smul_eq_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.component_mul_constant B c.2]
      exact Subalgebra.mul_mem _ (h n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_le φ B R c.2)
  intro f hf n
  exact key f (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.mem_combinationSpan φ B R f hf) n

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.weight_support_baseChange {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}
    {τ : Fin r → K} {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG)
    (φ : K →+* K') (B : Set K') {b : K'} {w : Fin r → ℤ} (hb : b ≠ 0) (h : single w b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) :
    ∀ D ∉ Dset, w D = 0 := by
  have hw := hI.2.2.2.2.2.2.2.2.2.2.1
  have key : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R, (∃ D ∉ Dset, w D ≠ 0) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component z w = 0 := by
    intro z hz hD
    induction hz using Submodule.span_induction with
    | mem x hx =>
      refine hx.elim fun a ha => ?_
      rw [← ha, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.component_coefficientMap]
      by_cases h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) w = 0
      · rw [h0, map_zero]
      · exfalso
        refine hD.elim fun D hD' => hD'.2 (hw _ (hI.1 _ a.2 w) w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ w) h0 D hD'.1)
    | zero => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero]
    | add x y _ _ h1 h2 => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add, h1, h2, add_zero]
    | smul c x _ h1 => rw [Subalgebra.smul_def, smul_eq_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.component_mul_constant B c.2, h1, zero_mul]
  intro D hD
  by_contra hne
  have h0 := key _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.mem_combinationSpan φ B R _ h) ⟨D, hD, hne⟩
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ w (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single w b)] at h0
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero hb h0

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.oddIdeal_baseChange_fg (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hN : IsNoetherianRing R) (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R)
    (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R)).FG := by
  have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map ψ := by
    refine le_antisymm ?_ ?_
    · refine Ideal.span_le.2 fun f hf => ?_
      have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.oddElements_mem_span_image R D φ B hR ψ hψ f hf
      rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal, Ideal.map_span]
    · refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun g hg => ?_)
      exact Ideal.subset_span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_oddElements R D φ B ψ hψ g hg)
  rw [e]
  exact Ideal.FG.map (IsNoetherian.noetherian (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R)) ψ

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceGenerators (φ : K →+* K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) :=
  {v | ∃ t : R, t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ∧ v = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.combinationSpan_mul_traceGenerators (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r}
    (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R) (hy : y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceGenerators φ R D)) :
    x * y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceGenerators φ R D) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    refine hx.elim fun a ha => ?_
    rw [← ha]
    induction hy using Submodule.span_induction with
    | mem y hy =>
      refine hy.elim fun t ht => ?_
      rw [ht.2, ← map_mul]
      exact Submodule.subset_span ⟨a * t, Ideal.mul_mem_left _ _ ht.1, rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.mem_span_traceGenerators (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R)
    (hz : z ∈ Ideal.span ((fun y : R => (⟨AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff),
          Algebra.subset_adjoin (Or.inl ⟨y, y.2, rfl⟩)⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R)) '' {y : R | y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R})) :
    (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceGenerators φ R D) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    refine hx.elim fun y hy => ?_
    rw [← hy.2]
    exact Submodule.subset_span ⟨y, hy.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ _⟩
  | zero => exact zero_mem _
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | smul c x _ h =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.combinationSpan_mul_traceGenerators φ B R D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.mem_combinationSpan φ B R _ c.2) h

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceCoefficients (φ : K →+* K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (μ : Fin r → ℤ) : Set K' :=
  φ '' {e | ∃ h : (single μ e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.coeff_traceGenerators (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (S : Subalgebra k K') (hS : ∀ β ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B, β.coeff 0 ∈ S) (μ : Fin r → ℤ) :
    ∀ v ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceGenerators φ R D), v.coeff μ ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceCoefficients φ R D μ) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    refine hx.elim fun t ht => ?_
    rw [ht.2]
    have hc : (single μ ((t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff μ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hR _ t.2 μ
    refine Submodule.subset_span ⟨_, ⟨hc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.isHomogeneousIdeal_traceIdeal hR t ht.1 μ hc⟩, ?_⟩
    simp
  | zero => simp
  | add x y _ _ h1 h2 => rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem h1 h2
  | smul c x _ h =>
    have e : (c • x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r).coeff μ = (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r).coeff 0 * x.coeff μ := by
      have e1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.component_mul_constant B c.2 x μ
      conv_rhs at e1 => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_degree_zero B _ c.2)]
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, single_mul_single, add_zero] at e1
      have e3 := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r => f.coeff μ) e1
      simp only [coeff_single, Finsupp.single_eq_same] at e3
      rw [Subalgebra.smul_def, smul_eq_mul, e3, mul_comm]
    rw [e]
    have := Submodule.smul_mem (Submodule.span S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.traceCoefficients φ R D μ)) (⟨_, hS _ c.2⟩ : S) h
    rwa [Subalgebra.smul_def] at this

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceGeneratorBaseChange
