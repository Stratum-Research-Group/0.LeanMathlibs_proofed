import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.DominatedPrimes
section
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.spanIn_spanIn_of_le {R0 R' : Subalgebra k K} (h : R0 ≤ R') (S : Set K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R0 S) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' S := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      have e : (r • x : K) = ((⟨(r : K), h r.2⟩ : R') • x) := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isUnitIn_iff_isUnit {R : Subalgebra k K} (r : R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (r : K) ↔ IsUnit r := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine IsUnit.of_mul_eq_one (⟨(r : K)⁻¹, hi⟩ : R) (Subtype.ext ?_)
    show (r : K) * (r : K)⁻¹ = 1
    exact mul_inv_cancel₀ h0
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := congrArg Subtype.val u.mul_inv
    have h0 : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨((u : R)).2, h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact ((u⁻¹ : Rˣ) : R).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.prime_le_of_dominates {A R' : Subalgebra k K} {P Q : Ideal A} (hP : P.IsPrime) (hQ : Q.IsPrime)
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P)) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Q)) : P ≤ Q := by
  intro a ha
  by_contra hq
  have hn : (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' :=
    h1.2 ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P a.2, fun hU => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP a).1 hU) ha⟩
  exact hn.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isUnitIn_mono h2.1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hQ a).2 hq))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.prime_eq_of_dominates {A R' : Subalgebra k K} {P Q : Ideal A} (hP : P.IsPrime) (hQ : Q.IsPrime)
    (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P)) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A Q)) : P = Q :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.prime_le_of_dominates hP hQ h1 h2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.prime_le_of_dominates hQ hP h2 h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.exists_prime_dominated {A R' : Subalgebra k K} (hA : A ≤ R') [IsLocalRing R'] :
    ∃ P : Ideal A, P.IsPrime ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) := by
  let P : Ideal A := (IsLocalRing.maximalIdeal R').comap (Subalgebra.inclusion hA)
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have memP : ∀ a : A, a ∈ P ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (a : K) := by
    intro a
    show Subalgebra.inclusion hA a ∈ IsLocalRing.maximalIdeal R' ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isUnitIn_iff_isUnit (Subalgebra.inclusion hA a)]
    rfl
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P ≤ R' := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hA hx
    · exact (not_not.1 (fun h => hb ((memP b).2 h))).2.2
  refine ⟨P, hP, hle, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨hle hx, fun hU => hnu ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).1 hx
  have hbU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (b : K) := not_not.1 (fun h => hb ((memP b).2 h))
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    apply hU.2.1
    rw [h0, zero_div]
  have haU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (a : K) := by
    refine ⟨hA a.2, ha0, ?_⟩
    have e : (a : K)⁻¹ = ((a : K) / b)⁻¹ * (b : K)⁻¹ := by
      have := hbU.2.1
      field_simp
    rw [e]
    exact mul_mem hU.2.2 hbU.2.2
  have haP : a ∉ P := fun h => (memP a).1 h haU
  have h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP a).2 haP
  have h2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hP b).2 hb
  refine ⟨hx, div_ne_zero h1.2.1 h2.2.1, ?_⟩
  rw [inv_div, div_eq_mul_inv]
  exact mul_mem h2.1 h1.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.pullback_spec_eq_of_le {A R' : Subalgebra k K} (hA : A ≤ R') [IsLocalRing R'] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (g : K)
    (hpull : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) π R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {g} := by
  obtain ⟨P, hP, hdom⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.exists_prime_dominated hA
  set R0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P
  have hdom0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R0 R0 := ⟨le_rfl, fun _ h => h⟩
  have s1 : ∀ R'' : Subalgebra k K, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R'' R0 →
      {f | ∃ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R'' R ∧ f ∈ π R} = π R0 := by
    intro R'' hd
    ext f
    constructor
    · rintro ⟨R, ⟨Q, hQ, rfl⟩, hR, hf⟩
      rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.prime_eq_of_dominates hQ hP hR hd] at hf
    · intro hf
      exact ⟨R0, ⟨P, hP, rfl⟩, hd, hf⟩
  have h0 := hpull R0 ⟨P, hP, rfl⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback at h0 ⊢
  rw [s1 R0 hdom0] at h0
  rw [s1 R' hdom, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.spanIn_spanIn_of_le hdom.1, h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.spanIn_spanIn_of_le hdom.1]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.DominatedPrimes
