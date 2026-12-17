import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianPerfectField
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace LogNormalizer
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} {L : IntermediateField k Ω}

omit [IsUltrametricDist Ω] in
theorem exists_eq_aeval_div_aeval_of_mem_adjoinTuple {F : IntermediateField k Ω} {m : ℕ} (b : Fin m → Ω) {f : Ω} (hf : f ∈ adjoinTuple F b) :
    ∃ r s : MvPolynomial (Fin m) F, f = aeval b r / aeval b s := by
  rw [adjoinTuple, ← restrictScalars_adjoin_eq_sup] at hf
  obtain ⟨r, hr, s, hs, rfl⟩ := (mem_adjoin_iff_div (F := F)).1 hf
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨r', rfl⟩ := hr
  obtain ⟨s', rfl⟩ := hs
  exact ⟨r', s', rfl⟩

theorem isGaussTuple_mono {F F' : IntermediateField k Ω} (h : F' ≤ F) {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val a r) : IsGaussTuple (normValuation Ω) F'.val a r := isGaussTuple_of_le h hG

omit [IsUltrametricDist Ω] in
theorem mem_adjoinTuple_iff {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {x : Ω} :
    x ∈ adjoinTuple L b ↔ x ∈ adjoin L (Set.range b) := by
  rw [adjoinTuple, ← restrictScalars_adjoin_eq_sup]; rfl

omit [IsUltrametricDist Ω] in
theorem fieldRange_le_adjoinTuple {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} (Qb : adjoinTuple L b →ₐ[k] Ω)
    (Q : L →ₐ[k] Ω) (hQ : ∀ (f : L) (f' : adjoinTuple L b), (f : Ω) = f' → Qb f' = Q f)
    (hb : ∀ i (f' : adjoinTuple L b), (f' : Ω) = b i → Qb f' = b i) : Qb.fieldRange ≤ adjoinTuple Q.fieldRange b := by
  have key : ∀ x (hx : x ∈ adjoin L (Set.range b)) (h' : x ∈ adjoinTuple L b),
      Qb ⟨x, h'⟩ ∈ adjoinTuple Q.fieldRange b := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      intro h'; obtain ⟨i, rfl⟩ := hx
      rw [hb i _ rfl]; exact (le_sup_right : adjoin k _ ≤ adjoinTuple _ b) (subset_adjoin k _ ⟨i, rfl⟩)
    | algebraMap x =>
      intro h'; rw [hQ x _ rfl]
      exact (le_sup_left : Q.fieldRange ≤ adjoinTuple _ b) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    | add x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x + y, h'⟩ : adjoinTuple L b) = ⟨x, mem_adjoinTuple_iff.2 hx⟩ + ⟨y, mem_adjoinTuple_iff.2 hy⟩ := rfl
      rw [e, map_add]; exact add_mem (ihx _) (ihy _)
    | inv x hx ih =>
      intro h'
      have e : (⟨x⁻¹, h'⟩ : adjoinTuple L b) = (⟨x, mem_adjoinTuple_iff.2 hx⟩ : adjoinTuple L b)⁻¹ := rfl
      rw [e, map_inv₀]; exact inv_mem (ih _)
    | mul x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x * y, h'⟩ : adjoinTuple L b) = ⟨x, mem_adjoinTuple_iff.2 hx⟩ * ⟨y, mem_adjoinTuple_iff.2 hy⟩ := rfl
      rw [e, map_mul]; exact mul_mem (ihx _) (ihy _)
  rintro _ ⟨x, rfl⟩
  exact key x (mem_adjoinTuple_iff.1 x.2) x.2

theorem logNormalizer_mem_centerRing (C : ValuationChart (normValuation Ω) L) (i : C.CoordinateIndex) : C.logNormalizer i ∈ C.R := by
  rcases i with i | i
  · exact (C.x_mem i).1
  · exact one_mem _
theorem isMonomial_logNormalizer (C : ValuationChart (normValuation Ω) L) (i : C.CoordinateIndex) : C.IsMonomial (C.logNormalizer i) := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.isMonomial_logNormalizer C i
theorem nnnorm_le_one_of_mem_centerRing (C : ValuationChart (normValuation Ω) L) (f : Ω) (hf : f ∈ C.R) : ‖f‖₊ ≤ 1 := C.valuation_le_one hf
theorem mem_of_mem_centerRing (C : ValuationChart (normValuation Ω) L) (f : Ω) (hf : f ∈ C.R) : f ∈ L := C.mem_of_mem_centerRing hf
theorem isTrivialOn_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : Henselization.IsTrivialOn k Ω (normValuation Ω) := hB.normValuation_algebraMap_eq_one

theorem exists_isDominatedBy_isAdaptedMonomial [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hE : HasLocalMonomialization κg (normValuation Ω) L) (C : ValuationChart (normValuation Ω) L) (hC : C.IsCenterOfFiniteType κg) (h : Ω) (hh : h ∈ L)
    (h0 : h ≠ 0) : ∃ C' : ValuationChart (normValuation Ω) L, C.IsDominatedBy C' ∧ C'.IsAdaptedMonomial h := by
  have hw : Henselization.IsTrivialOn k Ω (normValuation Ω) := fun c hc => NNReal.eq (by simpa using norm_algebraMap_eq_one_of_ne_zero (Ω := Ω) c hc)
  obtain ⟨B, hB, -⟩ := id hC
  obtain ⟨C₂, h2, -, hs⟩ := hE B hB {h} (by simp [hh, h0])
  obtain ⟨C', -, h3, h4⟩ := (LocalUniformizationCharts.TrivialOnGroundField.localMonomializationOneModelDirected_of_isTrivialOn hw κg L).2 hE C C₂ hC h2
  exact ⟨C', h3, ((LocalUniformizationCharts.TrivialOnGroundField.chartMonomialProperties_of_isTrivialOn hw L C₂).2.2.2 C' h4).2 h (hs h (by simp))⟩

theorem ringExpChar_prime_and_charP (k Ω : Type u) [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field Ω] [Algebra k Ω] :
    Fact (ringExpChar Ω).Prime ∧ CharP Ω (ringExpChar Ω) := by
  obtain ⟨p, h1, h2, -⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain rfl := LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  exact ⟨h1, h2⟩

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}
theorem firstChart_centerRing_le_thirdChart (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₃.R := fun _ hx => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 hx)
theorem isMonomial_thirdChart_of_firstChart (X : ChartTower p K a FF ℓA) {f : Ω} (hf : X.C₁.IsMonomial f) : X.C₃.IsMonomial f :=
  (X.h₃ true).le.isMonomial ((X.h₂ true).le.isMonomial hf)

end LogNormalizer
end Desingularization.LogResolution.PushedBall
