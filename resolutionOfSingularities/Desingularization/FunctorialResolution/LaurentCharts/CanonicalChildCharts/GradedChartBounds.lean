import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeSubalgebraFlat
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildIdeals
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDivisorIdeals
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.ColumnSteps
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.GradedChartBounds
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedChart_le_homogeneousLocalization (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (b : ℕ) (a : K) (μ : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b a μ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R a μ := by
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
  rintro _ ⟨x, -, rfl⟩
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl x.2)) (Algebra.subset_adjoin (Or.inr rfl))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.le_gradedChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (b : ℕ) (a : K) (μ : Fin r → ℤ) :
    R ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b a μ := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.monomialInverse_mem_of_factor {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {ρ Q : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {cπ a : K} {nπ μ : Fin r → ℤ} {b : ℕ}
    (hb : 1 ≤ b) (hcπ : cπ ≠ 0) (ha : a ≠ 0) (hfX : single μ a ∈ X) (hρ'X : ρ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ ^ b ∈ X) (hQ : Q ∈ X)
    (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ρ * Q) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X cπ nπ := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have E1 : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ = 1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse cπ nπ hcπ
  have E2 : ((single μ a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ) ^ b' = 1 := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse a μ ha, one_pow]
  have e : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (ρ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ ^ (b' + 1)) * Q * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ * single μ a ^ b' := by
    calc (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ * ((single nπ cπ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ) * (single μ a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ) ^ b') := by
          rw [E1, E2, one_mul, mul_one]
      _ = _ := by rw [hπ, mul_pow, pow_succ]; ring
  rw [e]
  have hO : X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X cπ nπ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hO hρ'X) (hO hQ)) _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted)
    (Subalgebra.pow_mem _ (hO hfX) _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.offDegreeZero_eq {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ a : K} {nπ μ : Fin r → ℤ} (ha : a ≠ 0) (hfX : single μ a ∈ X)
    (hi : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X cπ nπ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X cπ nπ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ) := by
  refine le_antisymm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mono le_rfl ?_) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mono le_rfl ?_)
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_eq_single_mul ha cπ nπ μ]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hfX) _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.monomialInverse_mul]
    exact Subalgebra.mul_mem _ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_mem_piInverted hi

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.coordinateIdeal_congr (D : Fin r) (X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {c c' : K} {n n' : Fin r → ℤ}
    (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X c n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X c' n') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D X c n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D X c' n' := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal; rw [h]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.image_coordinateIdeal {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ a : K} {nπ μ : Fin r → ℤ} (hR : R ≤ X)
    (hXl : X ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R a μ) (hcπ : cπ ≠ 0) (ha : a ≠ 0) (hπR : single nπ cπ ∈ R) (hfR : single μ a ∈ R)
    (D : Fin r) (hoff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X cπ nπ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (cπ * a) (nπ + μ)) :
    (fun x : X => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D X cπ nπ : Set X) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.divisorSet D R cπ nπ) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.coordinateIdeal_congr D X hoff]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_divisorIdeal_iff_mem_strictTransformSet hR hXl hcπ ha hπR hfR D y).1 hy
  · intro hx
    exact ⟨⟨x, hx.1⟩, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_divisorIdeal_iff_mem_strictTransformSet hR hXl hcπ ha hπR hfR D ⟨x, hx.1⟩).2 hx, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.columnGenerators_snoc_lt {s : ℕ} (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (x ρ ρ0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {i : ℕ} (h : i < s + 1 + 1) (h2 : i < s + 1)
    (hi : i < s) : _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets (Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e x) ρ ⟨i, h⟩ = _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets e ρ0 ⟨i, h2⟩ := by
  have e1 : (⟨i, h⟩ : Fin (s + 1 + 1)) = Fin.castSucc (Fin.castSucc ⟨i, hi⟩) := rfl
  have e2 : (⟨i, h2⟩ : Fin (s + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets
  rw [e1, e2, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.columnGenerators_snoc_middle {s : ℕ} (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (x ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {i : ℕ} (h : i < s + 1 + 1) (hi : i = s) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets (Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e x) ρ ⟨i, h⟩ = {x} := by
  subst hi
  have e1 : (⟨i, h⟩ : Fin (i + 1 + 1)) = Fin.castSucc (Fin.last i) := rfl
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets
  rw [e1, Fin.snoc_castSucc, Fin.snoc_last]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.columnGenerators_last {s : ℕ} (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {i : ℕ} (h : i < s + 1) (hi : i = s) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets e ρ ⟨i, h⟩ = {ρ} := by
  subst hi
  have e1 : (⟨i, h⟩ : Fin (i + 1)) = Fin.last i := rfl
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets
  rw [e1, Fin.snoc_last]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.columnGenerators_subset {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {s : ℕ} {e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (he : ∀ j, e j ∈ R)
    (hρ : ρ ∈ R) (j : Fin (s + 1)) : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets e ρ j, z ∈ R := by
  intro z hz
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets, Set.mem_singleton_iff] at hz
  rw [hz]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last]; exact hρ
  · rw [Fin.snoc_castSucc]; exact he j

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.exists_mul_of_mem_idealSpan_singleton {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ U) (hx : x ∈ U)
    (h : (⟨x, hx⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {y}) : ∃ v ∈ U, x = v * y := by
  have e : {z : U | (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ ({y} : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))} = {⟨y, hy⟩} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, e, Ideal.mem_span_singleton'] at h
  obtain ⟨v, hv⟩ := h
  exact ⟨v, v.2, (congrArg Subtype.val hv).symm⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.idealSpan_singleton_le_of_eq_mul {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x y u : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ U) (hu : u ∈ U) (e : x = u * y) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {x} ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {y} := by
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_le_of_mem fun z hz hzx => ?_
  have e2 : (⟨z, hz⟩ : U) = ⟨u, hu⟩ * ⟨y, hy⟩ := Subtype.ext (by show z = u * y; rw [Set.mem_singleton_iff.1 hzx, e])
  rw [e2]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton y))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.idealSpan_le_of_eq {V S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hVS : V ≤ S) {T T' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hT : T ⊆ V)
    (heq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V T = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V T') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet S T ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet S T' := by
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_le_of_mem fun z _ hzT => ?_
  have h1 : (⟨z, hT hzT⟩ : V) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V T' := by rw [← heq]; exact Ideal.subset_span hzT
  obtain ⟨_, h3⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_mem_idealOfSet_of_mem_span S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.idealOfSet_le_span hVS T' _ h1)
  exact h3

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_span_of_idealSpan_eq {V S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hVS : V ≤ S) {T T' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hT : T ⊆ V)
    (heq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V T = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V T') : ∀ w ∈ T, w ∈ Submodule.span S {w | w ∈ T' ∧ w ∈ S} := by
  intro w hw
  have h1 : (⟨w, hT hw⟩ : V) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V T' := by rw [← heq]; exact Ideal.subset_span hw
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.idealOfSet_le_span hVS T' _ h1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.chartRestriction_le {V S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hVS : V ≤ S) {p₁ p₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hp₁ : p₁ ∈ V) (hp₂ : p₂ ∈ V)
    (heq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V {p₁} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V {p₂}) {c₁ c₂ : K} {n₁ n₂ : Fin r → ℤ} (hc₂ : c₂ ≠ 0) (b : ℕ)
    (hq' : single n₂ c₂ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c₁ n₁ ∈ S) (hx₂ : p₂ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c₂ n₂ ^ b ∈ S) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet S {p₁ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c₁ n₁ ^ b} ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet S {p₂ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c₂ n₂ ^ b} := by
  have h1 : (⟨p₁, hp₁⟩ : V) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet V {p₂} := by rw [← heq]; exact Ideal.subset_span (Set.mem_singleton p₁)
  obtain ⟨v, hv, e⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.exists_mul_of_mem_idealSpan_singleton hp₂ hp₁ h1
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.idealSpan_singleton_le_of_eq_mul hx₂ (S.mul_mem (hVS hv) (S.pow_mem hq' b)) ?_
  have E : ((single n₂ c₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c₂ n₂) ^ b = 1 := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c₂ n₂ hc₂, one_pow]
  rw [e]
  linear_combination (-(v * p₂ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c₁ n₁ ^ b)) * E

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.idealSpan_single_le {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c₁ c₂ : K} {n₁ n₂ : Fin r → ℤ} (hc₂ : c₂ ≠ 0)
    (h₂ : (single n₂ c₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S) (hq : single n₁ c₁ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c₂ n₂ ∈ S) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet S {(single n₁ c₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet S {single n₂ c₂} := by
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.idealSpan_singleton_le_of_eq_mul h₂ hq ?_
  rw [mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c₂ n₂), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c₂ n₂ hc₂, mul_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_of_eq_mul_pow {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {I : Ideal U} {y z ti : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hti : ti ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) (M : ℕ) (e : y = z * ti ^ M) (h : (⟨z, hz⟩ : U) ∈ I) : (⟨y, hy⟩ : U) ∈ I := by
  have e2 : (⟨y, hy⟩ : U) = ⟨z, hz⟩ * ⟨ti, hti⟩ ^ M :=
    Subtype.ext (by simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]; exact e)
  rw [e2]
  exact Ideal.mul_mem_right _ _ h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.exists_pow_mul_mem_span {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {m : Fin r → ℤ} (hc : c ≠ 0)
    (hcY : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Y) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hG : G ⊆ Y) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y c m) {w | w ∈ G ∧ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted Y c m}) :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M → x * single m c ^ M ∈ Submodule.span Y {w | w ∈ G ∧ w ∈ Y} := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    refine ⟨0, fun M _ => ?_⟩
    have := Submodule.smul_mem (Submodule.span Y {w | w ∈ G ∧ w ∈ Y}) (⟨_, Y.pow_mem hcY M⟩ : Y)
      (Submodule.subset_span (⟨hy.1, hG hy.1⟩ : y ∈ {w | w ∈ G ∧ w ∈ Y}))
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    rw [mul_comm]; exact this
  | zero => exact ⟨0, fun M _ => by rw [zero_mul]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    refine ha.elim fun M1 h1 => hb.elim fun M2 h2 => ⟨max M1 M2, fun M hM => ?_⟩
    rw [add_mul]
    exact Submodule.add_mem _ (h1 M (le_of_max_le_left hM)) (h2 M (le_of_max_le_right hM))
  | smul s a _ ha =>
    refine ha.elim fun M1 h1 => (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hc hcY s.2).elim fun N hN => ⟨N + M1, fun M hM => ?_⟩
    have e : (s • a) * single m c ^ M = ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m c ^ N) * (a * single m c ^ (M - N)) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [e]
    have := Submodule.smul_mem (Submodule.span Y {w | w ∈ G ∧ w ∈ Y}) (⟨_, hN N le_rfl⟩ : Y) (h1 (M - N) (by omega))
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    exact this

end

section

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.transfer_homogeneous {X X' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {φ₁ φ₂ : K →+* K'} {B : Set K'} {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)}
    (hXS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X ≤ S) {c : K'} {m : Fin r → ℤ} (hc : c ≠ 0) (hm : single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X')
    (hS : S = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') c m)
    {a a' : K} {μ μ' : Fin r → ℤ} (ha : φ₁ a ≠ 0)
    (hff : single μ' (φ₂ a') * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ a) μ ∈ S)
    {G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hG' : G' ⊆ X')
    (hGG : ∀ w ∈ G, w ∈ X → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ w ∈ Submodule.span S {w | w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ∧ w ∈ S})
    (hsat : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X', ∀ N : ℕ, z * (single μ' (φ₂ a') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ N ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G') →
        z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G'))
    (hstX' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G' ⊆ S)
    {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G) (hyS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y ∈ S) :
    (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y, hyS⟩ : S) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G') := by
  obtain ⟨_, n, w, hw, he⟩ := hy
  have h1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ w ∈ Submodule.span S {w | w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ∧ w ∈ S} := by
    clear he
    induction hw using Submodule.span_induction with
    | mem z hz => exact hGG z hz.1 hz.2
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a1 b1 _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul x a1 _ h1 =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have := Submodule.smul_mem _ (⟨_, hXS (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange x.2)⟩ : S) h1
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have h2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y * single μ (φ₁ a) ^ n ∈ Submodule.span S {w | w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ∧ w ∈ S} := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single, ← map_pow, ← map_mul, he]; exact h1
  have h3 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y * single μ' (φ₂ a') ^ n ∈ Submodule.span S {w | w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ∧ w ∈ S} := by
    have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y * single μ' (φ₂ a') ^ n =
        (single μ' (φ₂ a') * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ a) μ) ^ n * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y * single μ (φ₁ a) ^ n) := by
      have En : (single μ (φ₁ a) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ a) μ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ n = 1 := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse _ μ ha, one_pow]
      linear_combination (-(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y * single μ' (φ₂ a') ^ n)) * En
    rw [e]
    have := Submodule.smul_mem _ (⟨_, S.pow_mem hff n⟩ : S) h2
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have hYS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X' ≤ S := by rw [hS]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted
  have hti : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m ∈ S := by rw [hS]; exact Algebra.subset_adjoin (Or.inr rfl)
  have h3' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y * single μ' (φ₂ a') ^ n ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') c m)
      {w | w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ∧ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') c m} := by rw [← hS]; exact h3
  have hyS' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') c m := by rw [← hS]; exact hyS
  have hG2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ⊆ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X' := by rintro _ ⟨g, hg, rfl⟩; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (hG' hg)
  obtain ⟨M1, hM1⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.exists_pow_mul_mem_span hc hm hG2 h3'
  obtain ⟨M2, hM2⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hc hm hyS'
  have hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y * single m c ^ max M1 M2 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X' := hM2 _ (le_max_right _ _)
  have hz2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y * single m c ^ max M1 M2 * single μ' (φ₂ a') ^ n ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G') := by
    have := hM1 (max M1 M2) (le_max_left _ _)
    rw [mul_right_comm] at this
    exact Submodule.span_mono (Set.sep_subset _ _) this
  have h5 := hsat _ hz n hz2
  obtain ⟨hzS, h6⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.exists_mem_idealOfSet_of_mem_span hYS hstX' h5
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_of_eq_mul_pow hti hyS hzS (max M1 M2) (by rw [mul_assoc, ← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse c m hc, one_pow, mul_one]) h6

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.GradedChartBounds
