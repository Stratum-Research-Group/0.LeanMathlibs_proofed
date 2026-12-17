import Desingularization.FunctorialResolution.GradedLaurentCharts.CanonicalSquareNorms
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareDirections
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceGeneratorBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceSquares
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CenterExtension
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.TransportedCoefficients
universe u

section

open AddMonoidAlgebra

section

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transportedGenerators (φ : K →+* K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (I : Ideal R) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) :=
  {v | ∃ t : R, t ∈ I ∧ v = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.combination_mul_mem_span_transportedGenerators (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (I : Ideal R) {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r}
    (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R) (hy : y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transportedGenerators φ R I)) :
    x * y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transportedGenerators φ R I) := by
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

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_span_transportedGenerators (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (I : Ideal R)
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (hz : z ∈ I.map ψ) :
    (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transportedGenerators φ R I) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact Submodule.subset_span ⟨y, hy, hψ y⟩
  | zero => exact zero_mem _
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | smul c x _ h =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.combination_mul_mem_span_transportedGenerators φ B R I (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.mem_combinationSpan φ B R _ c.2) h

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transportedCoefficients (φ : K →+* K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (I : Ideal R) (μ : Fin r → ℤ) : Set K' :=
  φ '' {e | ∃ h : (single μ e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R, (⟨_, h⟩ : R) ∈ I}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.coeff_mem_of_transportedGenerators (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (I : Ideal R) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I) (S : Subalgebra k K') (hS : ∀ β ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B, β.coeff 0 ∈ S)
    (μ : Fin r → ℤ) :
    ∀ v ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transportedGenerators φ R I), v.coeff μ ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transportedCoefficients φ R I μ) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    refine hx.elim fun t ht => ?_
    rw [ht.2]
    have hc : (single μ ((t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff μ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hR _ t.2 μ
    refine Submodule.subset_span ⟨_, ⟨hc, hI t ht.1 μ hc⟩, ?_⟩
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
    have := Submodule.smul_mem (Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transportedCoefficients φ R I μ)) (⟨_, hS _ c.2⟩ : S) h
    rwa [Subalgebra.smul_def] at this

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
variable {K' : Type u} [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.squares_mem_of_columnList {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C : Subalgebra A (FractionRing A)}
    {τ : Fin r → FractionRing A} {ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {b : ℕ} {L : List (FractionRing A × (Fin r → ℤ))}
    (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList R ρ b τ L)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (C : Set (FractionRing A)))
    (S : Subalgebra k K') (φ : FractionRing A →+* K') (hCS : ∀ c ∈ C, φ c ∈ S) (μ : Fin r → ℤ) :
    ∀ v ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transportedCoefficients φ R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b) μ), v ^ 2 * ∏ D : Fin r, φ (τ D) ^ (-(μ D)) ∈
      Submodule.span S (φ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ L}) := by
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.sq_mul_mem_of_mem_span ?_ ?_
  · rintro _ ⟨e, ⟨h, ht⟩, rfl⟩
    have hsq := hL.2.2.2 e μ h ht
    have hsq2 : (single 0 (e ^ 2 * ∏ D : Fin r, τ D ^ (-(μ D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
        Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun g => single 0 g) '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ L}) := by
      refine Submodule.span_mono ?_ hsq
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, List.mem_map_of_mem hq, rfl⟩
    have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.map_mem_span_image φ hCS (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_span_of_single_zero_mem_span hC _ hsq2)
    simpa [map_mul, map_pow, map_prod, map_zpow₀] using this
  · rintro _ ⟨e, ⟨h, ht⟩, rfl⟩ _ ⟨f, ⟨h', ht'⟩, rfl⟩
    have hm : (single μ (e + f) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ R := by rw [single_add]; exact R.add_mem h h'
    refine ⟨e + f, ⟨hm, ?_⟩, map_add φ e f⟩
    have eq : (⟨_, hm⟩ : R) = ⟨_, h⟩ + ⟨_, h'⟩ := Subtype.ext (by simp [single_add])
    rw [eq]; exact add_mem ht ht'

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.tauMonomial_mem_of_columnInvariant {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {e0 : ℕ} {e : Fin e0 → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    {ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} {cπ : FractionRing A} {nπ : Fin r → ℤ} {τ : Fin r → FractionRing A} {b : ℕ}
    (hI : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e ρ cπ nπ τ b) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ n ∈ R :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_mem (fun D => (hI.2.2.2.2.2.2.2.2.1 D).1) R
    (fun D => ⟨(hI.2.2.2.2.2.2.2.2.1 D).2.1, (hI.2.2.2.2.2.2.2.2.1 D).2.2.1⟩) n

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.TransportedCoefficients
