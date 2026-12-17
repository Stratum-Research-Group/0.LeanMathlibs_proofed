import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.RoundInputs
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.Domination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def logCoordCastBoundary {R : Subalgebra k K} {A B : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R A) (h : A = B) : _root_.Desingularization.LogRegularModels.LogCoordinates R B :=
  { C with bdry := h ▸ C.bdry }

theorem monomial_logCoordCastBoundary {R : Subalgebra k K} {A B : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R A) (h : A = B) :
    monomial (logCoordCastBoundary C h) = monomial C := rfl

def LogMonomialPresentation.castBoundary {π π' II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (P : LogMonomialPresentation π II R) :
    LogMonomialPresentation π' II R :=
  ⟨logCoordCastBoundary P.coordinates h, P.snc, P.coefficient', P.unit, P.unit_injective, P.initialSize, P.size, P.presentation_eq, P.nondegenerate⟩

theorem monomialHull_congr_boundary {π π' II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) :
    monomialHull π II R = monomialHull π' II R := by
  simp only [monomialHull, _root_.Desingularization.LogRegularModels.monomials, h]

theorem orderAtLeast_congr_boundary {π π' II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {n : ℕ} (h : π R = π' R)
    (hr : OrderAtLeast π II R n) : OrderAtLeast π' II R n := by
  unfold OrderAtLeast at hr ⊢
  intro P
  have key := hr (LogMonomialPresentation.castBoundary h.symm P)
  rw [monomialHull_congr_boundary h] at key
  exact key

theorem orderAtLeast_congr_boundary_iff {π π' II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {n : ℕ} (h : π R = π' R) :
    OrderAtLeast π II R n ↔ OrderAtLeast π' II R n := by
  exact ⟨orderAtLeast_congr_boundary h, orderAtLeast_congr_boundary h.symm⟩

theorem inNonMonomialLocus_congr_boundary_iff {π π' II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {ρ₀ : ℕ} (h : π R = π' R) :
    InNonMonomialLocus π II ρ₀ R ↔ InNonMonomialLocus π' II ρ₀ R := by
  unfold InNonMonomialLocus
  rw [monomialHull_congr_boundary h, orderAtLeast_congr_boundary_iff h]

theorem residualExponents_castBoundary {π π' II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (P : LogMonomialPresentation π II R) :
    residualExponents (LogMonomialPresentation.castBoundary h P) = residualExponents P := by
  unfold residualExponents hullIndices
  rw [monomialHull_congr_boundary h] <;> rfl

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_blowup_cases (hP : PermissibleBlowup k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C)
    {R' : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C) :
    (R' ∈ X ∧ (1 : K) ∈ C R') ∨ ∃ R ∈ X, (1 : K) ∉ C R ∧ _root_.Desingularization.LogRegularModels.Dominates R' R := by
  unfold PermissibleBlowup at hP
  have hmem := hR'
  simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq] at hmem
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hmem
  by_cases h1 : (1 : K) ∈ C R
  · left
    obtain ⟨-, huniq⟩ := (hP K X π C hX hC).2 R hR h1
    obtain rfl := huniq R' hR' hd
    exact ⟨hR, h1⟩
  · exact Or.inr ⟨R, hR, h1, hd⟩

private theorem point_eq_of_dominates {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    {R R₀ : Subalgebra k K} (hR : R ∈ X) (h₀ : R₀ ∈ X) (hd : _root_.Desingularization.LogRegularModels.Dominates R R₀) : R₀ = R := by
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hX
  obtain ⟨⟨s, -, -, -, hXs⟩, hsep⟩ := hX
  have hRs := hR
  rw [hXs] at hRs
  simp only [Set.mem_iUnion] at hRs
  obtain ⟨A, -, hRA⟩ := hRs
  unfold _root_.Desingularization.LogRegularModels.spec at hRA
  obtain ⟨p, hp, hRp⟩ := hRA
  have hloc : IsLocalSubalgebra R := by
    rw [hRp]
    exact Localizations.isLocalSubalgebra_localizationAt hp
  obtain ⟨O, hO, hOR⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_valuation_dominates hloc
  have hO₀ : _root_.Desingularization.LogRegularModels.Dominates O R₀ := by
    unfold _root_.Desingularization.LogRegularModels.Dominates at hd hOR ⊢
    exact ⟨le_trans hd.1 hOR.1, fun x hx => hOR.2 (hd.2 hx)⟩
  exact hsep R₀ h₀ R hR O hO hO₀ hOR

private theorem pullback_eq_spanIn_self {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {R : Subalgebra k K} (hR : R ∈ X) :
    _root_.Desingularization.LogRegularModels.pullback X J R = _root_.Desingularization.LogRegularModels.spanIn R (J R) := by
  simp only [_root_.Desingularization.LogRegularModels.pullback]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R₀, h₀, hd, hf⟩
    rwa [point_eq_of_dominates hX hR h₀ hd] at hf
  · intro hf
    refine ⟨R, hR, ?_, hf⟩
    unfold _root_.Desingularization.LogRegularModels.Dominates
    exact ⟨le_rfl, subset_rfl⟩

private theorem exists_spanIn_of_coherent {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) :
    ∃ S : Set K, J R = _root_.Desingularization.LogRegularModels.spanIn R S := by
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hX
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  have hRs := hR
  rw [hXs] at hRs
  simp only [Set.mem_iUnion] at hRs
  obtain ⟨A, hA, hRA⟩ := hRs
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA
  unfold _root_.Desingularization.LogRegularModels.IsCoherentIdeal at hJ
  obtain ⟨S, -, -, -, hS⟩ := hJ A (hs A hA) hsub
  exact ⟨S, hS R hRA⟩

private theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

theorem boundary_pullback_away_from_center {X : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C) {R : Subalgebra k K}
    (hR : R ∈ X) (h1 : (1 : K) ∈ C R) : _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C) R = π R := by
  have hCR : C R ⊆ R := by
    unfold Desingularization.WeakFactorization.IsPermissibleCenter Desingularization.WeakFactorization.IsRegularCenter at hC
    exact (hC.1.2 R hR).1
  obtain ⟨hN, hπ, -, -⟩ := hX
  obtain ⟨S, hS⟩ := exists_spanIn_of_coherent hN hπ hR
  rw [pullback_eq_spanIn_self hN _ hR]
  simp only [Desingularization.SemistableReduction.BallPresentations.mulIdeal, spanIn_spanIn]
  apply Set.Subset.antisymm
  · intro x hx
    rw [hS]
    unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
    refine Submodule.span_le.mpr ?_ hx
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [hS] at ha
    unfold _root_.Desingularization.LogRegularModels.spanIn at ha
    have hba := (Submodule.span (↥R) S).smul_mem (⟨b, hCR hb⟩ : R) ha
    rw [Subalgebra.smul_def, smul_eq_mul] at hba
    rw [mul_comm]
    exact hba
  · intro a ha
    exact Submodule.subset_span ⟨a, ha, 1, h1, (mul_one a).symm⟩

theorem ideal_pullback_self {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) {R : Subalgebra k K}
    (hR : R ∈ X) : _root_.Desingularization.LogRegularModels.pullback X II R = II R := by
  have hN := hX.is_variety
  obtain ⟨S, hS⟩ := exists_spanIn_of_coherent hN hII hR
  rw [pullback_eq_spanIn_self hN II hR, hS, spanIn_spanIn]

theorem monomialHull_blowup_away {X : _root_.Desingularization.LogRegularModels.Model k K} {π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II)
    {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∈ C R) :
    monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R = monomialHull π II R := by
  rw [monomialHull_congr_boundary (boundary_pullback_away_from_center hX hC hR h1),
    monomialHull_congr (ideal_pullback_self hX hII hR)]

theorem orderAtLeast_blowup_away_iff {X : _root_.Desingularization.LogRegularModels.Model k K} {π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II)
    {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∈ C R) {n : ℕ} :
    OrderAtLeast (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R n ↔ OrderAtLeast π II R n := by
  exact (orderAtLeast_congr_boundary_iff (boundary_pullback_away_from_center hX hC hR h1)).trans
    (orderAtLeast_congr_iff (ideal_pullback_self hX hII hR))

theorem inNonMonomialLocus_blowup_away_iff {X : _root_.Desingularization.LogRegularModels.Model k K} {π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II)
    {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∈ C R) {ρ₀ : ℕ} :
    InNonMonomialLocus (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ R ↔ InNonMonomialLocus π II ρ₀ R := by
  exact (inNonMonomialLocus_congr_boundary_iff (boundary_pullback_away_from_center hX hC hR h1)).trans
    (inNonMonomialLocus_congr_iff (ideal_pullback_self hX hII hR))

theorem residualExponents_nonempty_blowup_away {X : _root_.Desingularization.LogRegularModels.Model k K} {π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II)
    {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∈ C R)
    (h : ∀ P : LogMonomialPresentation π II R, (residualExponents P).Nonempty) :
    ∀ P : LogMonomialPresentation (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R, (residualExponents P).Nonempty := by
  intro P
  have hne := h (LogMonomialPresentation.castIdeal (ideal_pullback_self hX hII hR)
    (LogMonomialPresentation.castBoundary (boundary_pullback_away_from_center hX hC hR h1) P))
  rwa [residualExponents_castIdeal, residualExponents_castBoundary] at hne

theorem roundInput_blowup (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (hin : RoundInput X π II ρ₀) (hC : IsPermissibleCenter X π C)
    (hcoord : ∀ R ∈ X, (1 : K) ∉ C R → ∃ P : LogMonomialPresentation π II R, ∃ (S : Finset (Fin P.coordinates.r)) (T : Finset (Fin P.coefficient')),
      C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((P.coordinates.e i : Kˣ) : K)) '' (S : Set (Fin P.coordinates.r)) ∪
        (fun j => P.coordinates.y (P.unit j)) '' (T : Set (Fin P.coefficient'))))
    (hover : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C, ∀ R ∈ X, (1 : K) ∉ C R → _root_.Desingularization.LogRegularModels.Dominates R' R →
      Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II)) R' ∧
      (_root_.Desingularization.LogRegularModels.pullback X II R' ≠ monomialHull (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' →
        OrderAtLeast (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' ρ₀)) :
    RoundInput (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ := by
  unfold RoundInput at hin ⊢
  obtain ⟨hX, hII, hLM, hprin, hord⟩ := hin
  have hPB := hP
  unfold PermissibleBlowup at hPB
  have hY := (hPB K X π C hX hC).1
  have hlies : LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) X := by
    unfold LiesOver
    intro R' hR'
    simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq] at hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'
    exact ⟨R, hR, hd⟩
  refine ⟨hY, ?_, ?_, ?_, ?_⟩
  · exact ((ChartProperties.idealSheafAxioms k).pull_idl hX.is_variety
      (NormalizedBlowupModelProperties.isOpenSubspace_self hY.is_variety) hlies hII).1
  · have hL' := hL
    unfold LogMonomialPersists at hL'
    exact hL' K X π C II hX hC hII hLM hcoord
  · intro R' hR'
    rcases mem_blowup_cases hP hX hC hR' with ⟨hR'X, h1⟩ | ⟨R, hR, h1, hd⟩
    · have hpr := hprin R' hR'X
      unfold Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt at hpr ⊢
      obtain ⟨g, hg⟩ := hpr
      exact ⟨g, (monomialHull_blowup_away hX hC hII hR'X h1).trans hg⟩
    · exact (hover R' hR' R hR h1 hd).1
  · intro R' hR' hne
    rcases mem_blowup_cases hP hX hC hR' with ⟨hR'X, h1⟩ | ⟨R, hR, h1, hd⟩
    · rw [orderAtLeast_blowup_away_iff hX hC hII hR'X h1]
      rw [monomialHull_blowup_away hX hC hII hR'X h1, ideal_pullback_self hX hII hR'X] at hne
      exact hord R' hR'X hne
    · exact (hover R' hR' R hR h1 hd).2 hne

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
