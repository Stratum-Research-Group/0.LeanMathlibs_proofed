import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.MonomialHulls
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K}

theorem residualExponents_eq_empty_iff {P : LogMonomialPresentation π II R} : residualExponents P = ∅ ↔ P.initialSize = ∅ ∧ ∀ j, j ∉ hullIndices P → P.size j = ∅ := by
  simp only [residualExponents, Set.union_empty_iff, Set.iUnion_eq_empty]

theorem card_hull_indices_eq (P : LogMonomialPresentation π II R) :
    Fintype.card {j : Fin P.coefficient' // _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R} = (hullIndices P).ncard := by
  rw [Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]
  rfl

theorem card_hullIndices_le_of_inNonMonomialLocus (hN : ResidualExponentsIntrinsic k) (hS : SncSpace X π) (hRX : R ∈ X) (hMp : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R)
    {ρ₀ : ℕ} (hJ : InNonMonomialLocus π II ρ₀ R) (P : LogMonomialPresentation π II R) : (hullIndices P).ncard ≤ ρ₀ := by
  obtain ⟨hne, hnot⟩ := hJ
  unfold OrderAtLeast at hnot
  push Not at hnot
  obtain ⟨P', hP'⟩ := hnot
  rw [Fintype.card_eq_nat_card] at hP'
  change Nat.card ↥(hullIndices P') < ρ₀ + 1 at hP'
  rw [Nat.card_coe_set_eq] at hP'
  have hint := (hN K X π II R P P' hS hRX hMp hne).1
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hint
  omega

theorem least_exponent_of_induced {P : LogMonomialPresentation π II R} {P'' : LogMonomialPresentation π II R''} (σ : Fin P''.coordinates.r → Fin P.coordinates.r)
    (τ : Fin P''.coefficient' → Fin P.coefficient')
    (hyU : ∀ j, _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)) ↔ ∀ j'', τ j'' ≠ j)
    (hn : ∀ j'', P''.size j'' = (fun a => a ∘ σ) '' P.size (τ j''))
    (hn0 : P''.initialSize = (fun a => a ∘ σ) '' (P.initialSize ∪ ⋃ (j : Fin P.coefficient') (_ : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))), P.size j))
    {μ : Fin P.coordinates.r → ℕ} (hμ : μ ∈ presentationExponents P) (hle : ∀ a ∈ presentationExponents P, μ ≤ a) :
    μ ∘ σ ∈ presentationExponents P'' ∧ ∀ a'' ∈ presentationExponents P'', μ ∘ σ ≤ a'' := by
  classical
  unfold presentationExponents at hμ hle ⊢
  refine ⟨?_, ?_⟩
  · rcases hμ with h | h
    · apply Set.mem_union_left
      rw [hn0]
      exact ⟨μ, Or.inl h, rfl⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      by_cases hu : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))
      · apply Set.mem_union_left
        rw [hn0]
        exact ⟨μ, Or.inr (Set.mem_iUnion₂.2 ⟨j, hu, hj⟩), rfl⟩
      · have hex : ∃ j'', τ j'' = j := by
          by_contra hc
          push Not at hc
          exact hu ((hyU j).2 hc)
        obtain ⟨j'', rfl⟩ := hex
        apply Set.mem_union_right
        refine Set.mem_iUnion.2 ⟨j'', ?_⟩
        rw [hn]
        exact ⟨μ, hj, rfl⟩
  · intro a'' ha''
    have hex : ∃ a ∈ P.initialSize ∪ ⋃ j, P.size j, a'' = a ∘ σ := by
      rcases ha'' with h | h
      · rw [hn0] at h
        obtain ⟨a, ha, rfl⟩ := h
        rcases ha with ha | ha
        · exact ⟨a, Or.inl ha, rfl⟩
        · obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.1 ha
          exact ⟨a, Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩), rfl⟩
      · obtain ⟨j'', hj''⟩ := Set.mem_iUnion.1 h
        rw [hn] at hj''
        obtain ⟨a, ha, rfl⟩ := hj''
        exact ⟨a, Or.inr (Set.mem_iUnion.2 ⟨τ j'', ha⟩), rfl⟩
    obtain ⟨a, ha, rfl⟩ := hex
    exact fun i => hle a ha (σ i)

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem emptyResidualLocusDescription_of_induced (hLN : PresentationsExtendToChart k) (hN : ResidualExponentsIntrinsic k) : EmptyResidualLocusDescription k := by
  classical
  intro K _ _ X π II ρ₀ hRI R hRloc P hP R' hR'X hRR'
  obtain ⟨hS, hCoh, _, hPrin, _⟩ := hRI
  simp only [emptyResidualLocus, Set.mem_ofPred_eq] at hRloc
  obtain ⟨hRX, hJ, _⟩ := hRloc
  obtain ⟨hinit, hnh⟩ := residualExponents_eq_empty_iff.1 hP
  obtain ⟨μ, hμ, hle⟩ := exists_least_presentationExponent hS hRX P (hPrin R hRX)
  obtain ⟨A, _, hRA, hAX, hind⟩ := hLN K X π II R P hS hCoh hRX
  have hR'A : R' ∈ _root_.Desingularization.LogRegularModels.spec A :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.mem_spec_of_le_of_mem_variety
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
      hS.is_variety hAX hR'X
      (le_trans (Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.le_of_mem_spec hRA) hRR')
  obtain ⟨P'', hP''⟩ := hind R' hR'A
  obtain ⟨σ, τ, _, hτ, _, _, _, hyU, hn, hn0⟩ := hP''
  obtain ⟨hμ'', hle''⟩ := least_exponent_of_induced σ τ hyU hn hn0 hμ hle
  have hEq'' := eq_monomialHull_iff_least_mem hS hR'X P'' hμ'' hle''
  have hHull'' := mem_hullIndices_iff hS hR'X P'' hμ'' hle''
  have hHull := mem_hullIndices_iff hS hRX P hμ hle
  constructor
  · intro hmem
    simp only [emptyResidualLocus, InNonMonomialLocus, Set.mem_ofPred_eq] at hmem
    obtain ⟨_, ⟨hne', _⟩, _⟩ := hmem
    intro j hj
    have hyR : P.coordinates.y (P.unit j) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [P.coordinates.maxl]
      exact Submodule.subset_span (Or.inr ⟨P.unit j, rfl⟩)
    refine ⟨hRR' hyR.1, fun hu => hne' ?_⟩
    rw [hEq'', hn0]
    exact ⟨μ, Or.inr (Set.mem_iUnion₂.2 ⟨j, hu, (hHull j).1 hj⟩), rfl⟩
  · intro hall
    have hinit'' : P''.initialSize = ∅ := by
      rw [hn0, Set.image_eq_empty, hinit, Set.empty_union]
      simp only [Set.iUnion_eq_empty]
      intro j hu
      by_contra hne
      have hj : j ∈ hullIndices P := by
        by_contra hj
        exact hne (hnh j hj)
      have hnu := hall j hj
      unfold _root_.Desingularization.LogRegularModels.nonUnits at hnu
      exact hnu.2 hu
    have hsub : ∀ j'', (P''.size j'').Nonempty → τ j'' ∈ hullIndices P := by
      intro j'' hne
      by_contra hj
      rw [hn, hnh _ hj, Set.image_empty] at hne
      exact Set.not_nonempty_empty hne
    simp only [emptyResidualLocus, InNonMonomialLocus, Set.mem_ofPred_eq]
    refine ⟨hR'X, ⟨?_, ?_⟩, P'', ?_⟩
    · intro h
      rw [hEq'', hinit''] at h
      simp at h
    · intro hOrd
      unfold OrderAtLeast at hOrd
      have h1 := hOrd P''
      rw [Fintype.card_eq_nat_card] at h1
      change ρ₀ + 1 ≤ Nat.card ↥(hullIndices P'') at h1
      rw [Nat.card_coe_set_eq] at h1
      have h2 : (hullIndices P'').ncard ≤ (hullIndices P).ncard := by
        rw [← Set.ncard_image_of_injective _ hτ]
        refine Set.ncard_le_ncard ?_
        rintro _ ⟨j'', hj'', rfl⟩
        exact hsub j'' ⟨μ ∘ σ, (hHull'' j'').1 hj''⟩
      have h3 := card_hullIndices_le_of_inNonMonomialLocus hN hS hRX (hPrin R hRX) hJ P
      omega
    · rw [residualExponents_eq_empty_iff]
      refine ⟨hinit'', fun j'' hj'' => ?_⟩
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      apply hj''
      rw [hHull'', hn]
      exact ⟨μ, (hHull _).1 (hsub j'' ⟨a, ha⟩), rfl⟩

theorem emptyResidualLocusClosed_of_induced (hLN : PresentationsExtendToChart k) (hN : ResidualExponentsIntrinsic k) : EmptyResidualLocusClosed k := by
  classical
  intro K _ _ X π II ρ₀ hRI
  obtain ⟨hS, hCoh, hLM, hPrin, hOrdX⟩ := hRI
  unfold _root_.Desingularization.LogRegularModels.IsOpenSubspace
  refine ⟨fun R hR => hR.1, ?_⟩
  intro R hR
  obtain ⟨hRX, hRnot⟩ := hR
  obtain ⟨P⟩ := hLM R hRX
  obtain ⟨μ, hμ, hle⟩ := exists_least_presentationExponent hS hRX P (hPrin R hRX)
  obtain ⟨A, hA, hRA, hAX, hind⟩ := hLN K X π II R P hS hCoh hRX
  refine ⟨A, hA, hRA, ?_⟩
  intro R'' hR''A
  have hR''X := hAX hR''A
  show R'' ∈ X ∧ R'' ∉ emptyResidualLocus X π II ρ₀
  refine ⟨hR''X, fun hR''loc => hRnot ?_⟩
  obtain ⟨P'', hP''⟩ := hind R'' hR''A
  obtain ⟨σ, τ, _, _, _, _, _, hyU, hn, hn0⟩ := hP''
  obtain ⟨hμ'', hle''⟩ := least_exponent_of_induced σ τ hyU hn hn0 hμ hle
  have hEq'' := eq_monomialHull_iff_least_mem hS hR''X P'' hμ'' hle''
  have hHull'' := mem_hullIndices_iff hS hR''X P'' hμ'' hle''
  have hHull := mem_hullIndices_iff hS hRX P hμ hle
  have hEq := eq_monomialHull_iff_least_mem hS hRX P hμ hle
  have hloc := hR''loc
  simp only [emptyResidualLocus, Set.mem_ofPred_eq] at hloc
  obtain ⟨_, hJ'', Q, hQ⟩ := hloc
  have hres'' : residualExponents P'' = ∅ := by
    have hsp := (hN K X π II R'' P'' Q hS hR''X (hPrin R'' hR''X) hJ''.1).2
    rw [hQ, Set.image_empty] at hsp
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hm : monomial P''.coordinates a ∈ _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P''.coordinates '' residualExponents P'') := by
      unfold _root_.Desingularization.LogRegularModels.spanIn
      exact Submodule.subset_span ⟨a, ha, rfl⟩
    rw [hsp] at hm
    unfold _root_.Desingularization.LogRegularModels.spanIn at hm
    simp only [Submodule.span_empty, Submodule.bot_coe, Set.mem_singleton_iff] at hm
    exact monomial_ne_zero_of_coords P''.coordinates a hm
  obtain ⟨hinit'', hnh''⟩ := residualExponents_eq_empty_iff.1 hres''
  have hμinit : μ ∉ P.initialSize := fun h =>
    hJ''.1 (hEq''.2 (by rw [hn0]; exact ⟨μ, Or.inl h, rfl⟩))
  have hnonunit : ∀ j, j ∈ hullIndices P →
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)) := fun j hj hu =>
    hJ''.1 (hEq''.2 (by rw [hn0]; exact ⟨μ, Or.inr (Set.mem_iUnion₂.2 ⟨j, hu, (hHull j).1 hj⟩), rfl⟩))
  have hpre : ∀ j, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)) →
      ∃ j'', τ j'' = j := fun j hu => by
    by_contra hc
    push Not at hc
    exact hu ((hyU j).2 hc)
  have hsub : hullIndices P ⊆ τ '' hullIndices P'' := by
    intro j hj
    obtain ⟨j'', rfl⟩ := hpre _ (hnonunit _ hj)
    refine ⟨j'', (hHull'' j'').2 ?_, rfl⟩
    rw [hn]
    exact ⟨μ, (hHull _).1 hj, rfl⟩
  have hcard'' := card_hullIndices_le_of_inNonMonomialLocus hN hS hR''X (hPrin R'' hR''X) hJ'' P''
  have himg : (τ '' hullIndices P'').ncard ≤ (hullIndices P'').ncard := Set.ncard_image_le
  have hle1 : (hullIndices P).ncard ≤ (τ '' hullIndices P'').ncard := Set.ncard_le_ncard hsub
  have hne : II R ≠ monomialHull π II R := fun h => hμinit (hEq.1 h)
  have hρ : ρ₀ ≤ (hullIndices P).ncard := by
    have h := hOrdX R hRX hne
    unfold OrderAtLeast at h
    have h1 := h P
    rw [Fintype.card_eq_nat_card] at h1
    change ρ₀ ≤ Nat.card ↥(hullIndices P) at h1
    rwa [Nat.card_coe_set_eq] at h1
  simp only [emptyResidualLocus, Set.mem_ofPred_eq]
  refine ⟨hRX, ⟨hne, ?_⟩, P, ?_⟩
  · intro hOrd
    unfold OrderAtLeast at hOrd
    have h1 := hOrd P
    rw [Fintype.card_eq_nat_card] at h1
    change ρ₀ + 1 ≤ Nat.card ↥(hullIndices P) at h1
    rw [Nat.card_coe_set_eq] at h1
    omega
  · rw [residualExponents_eq_empty_iff]
    refine ⟨?_, fun j hj => ?_⟩
    · ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      have h' : a ∘ σ ∈ P''.initialSize := by
        rw [hn0]
        exact ⟨a, Or.inl ha, rfl⟩
      rw [hinit''] at h'
      exact h'
    · ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      by_cases hu : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))
      · have h' : a ∘ σ ∈ P''.initialSize := by
          rw [hn0]
          exact ⟨a, Or.inr (Set.mem_iUnion₂.2 ⟨j, hu, ha⟩), rfl⟩
        rw [hinit''] at h'
        exact h'
      · obtain ⟨j'', rfl⟩ := hpre _ hu
        have hmem : a ∘ σ ∈ P''.size j'' := by
          rw [hn]
          exact ⟨a, ha, rfl⟩
        by_cases hj'' : j'' ∈ hullIndices P''
        · have hss : hullIndices P ⊂ τ '' hullIndices P'' :=
            (Set.ssubset_iff_of_subset hsub).2 ⟨τ j'', ⟨j'', hj'', rfl⟩, hj⟩
          have hlt := Set.ncard_lt_ncard hss
          omega
        · rw [hnh'' j'' hj''] at hmem
          exact hmem

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
