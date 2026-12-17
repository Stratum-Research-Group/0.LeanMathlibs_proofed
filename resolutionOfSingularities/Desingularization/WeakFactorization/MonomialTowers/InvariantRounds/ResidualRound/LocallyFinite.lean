import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound.Reindexing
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
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem residualSpans_eq_of_induced (hME : MonomialHullEq k) (hNI : ResidualExponentsIntrinsic k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ}
    (hin : RoundInput X π II ρ₀) {R R'' : Subalgebra k K} (hR : R ∈ X) (hR'' : R'' ∈ X) (hj : InNonMonomialLocus π II ρ₀ R)
    (hj'' : InNonMonomialLocus π II ρ₀ R'') (P : LogMonomialPresentation π II R) (P'' : LogMonomialPresentation π II R'') (hind : IsInducedPresentation P P'') :
    Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R'' ∧ ∀ P3 : LogMonomialPresentation π II R'',
      _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P3.coordinates '' residualExponents P3) = _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P.coordinates '' residualExponents P) := by
  classical
  obtain ⟨hX, -, -, hPrin, hOrd⟩ := hin
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hS := (Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.birational_algebra_facts k).snc_log_coordinates
  have hXn := hX.is_variety
  refine ⟨hPrin R'' hR'', ?_⟩
  unfold IsInducedPresentation at hind
  obtain ⟨σ, τ, hσ, hτ, he, heu, -, hyu, hsize, hinit⟩ := hind
  
  have hIIhull : ∀ R0 : Subalgebra k K, II R0 ⊆ monomialHull π II R0 := fun R0 => by
    unfold monomialHull
    exact Set.subset_iInter₂ (fun S hS => hS.2)
  
  have hcover : ∀ j : Fin P.coefficient',
      _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)) ∨ ∃ j'', τ j'' = j := by
    intro j
    by_cases h : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))
    · exact Or.inl h
    · right
      have h' := (hyu j).not.mp h
      push Not at h'
      exact h'
  
  have hA'' : P''.initialSize ∪ ⋃ j'', P''.size j'' = (fun a => a ∘ σ) '' (P.initialSize ∪ ⋃ j, P.size j) := by
    ext b
    constructor
    · rintro (hb | hb)
      · rw [hinit] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        refine ⟨a, ?_, rfl⟩
        rcases ha with ha | ha
        · exact Or.inl ha
        · obtain ⟨j, -, ha⟩ := Set.mem_iUnion₂.1 ha
          exact Or.inr (Set.mem_iUnion.2 ⟨j, ha⟩)
      · obtain ⟨j'', hb⟩ := Set.mem_iUnion.1 hb
        rw [hsize] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        exact ⟨a, Or.inr (Set.mem_iUnion.2 ⟨τ j'', ha⟩), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases ha with ha | ha
      · left
        rw [hinit]
        exact ⟨a, Or.inl ha, rfl⟩
      · obtain ⟨j, ha⟩ := Set.mem_iUnion.1 ha
        rcases hcover j with hu | ⟨j'', rfl⟩
        · left
          rw [hinit]
          exact ⟨a, Or.inr (Set.mem_iUnion₂.2 ⟨j, hu, ha⟩), rfl⟩
        · right
          refine Set.mem_iUnion.2 ⟨j'', ?_⟩
          rw [hsize]
          exact ⟨a, ha, rfl⟩
  
  obtain ⟨g, hg⟩ := hPrin R hR
  have hMR := hME K X π II R P hX hR
  have hL := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isLocalSubalgebra_of_mem hB hV hXn hR
  have hE := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isEssentiallyFiniteType_of_mem hV hXn hR
  obtain ⟨c, hcA, hcle⟩ := exists_least_exponent_of_principal hB hS hL hE P.coordinates P.snc
    (P.initialSize ∪ ⋃ j, P.size j) P.nondegenerate g (hMR.symm.trans hg)
  have hH : ∀ j, j ∈ hullIndices P ↔ c ∈ P.size j :=
    mem_hullIndices_iff_least hB hS hL hE P hMR hcA hcle
  
  have hMR'' := hME K X π II R'' P'' hX hR''
  have hL'' := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isLocalSubalgebra_of_mem hB hV hXn hR''
  have hE'' := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isEssentiallyFiniteType_of_mem hV hXn hR''
  have hc''A : c ∘ σ ∈ P''.initialSize ∪ ⋃ j'', P''.size j'' := by
    rw [hA'']
    exact ⟨c, hcA, rfl⟩
  have hc''le : ∀ a'' ∈ P''.initialSize ∪ ⋃ j'', P''.size j'', c ∘ σ ≤ a'' := by
    intro a'' ha''
    rw [hA''] at ha''
    obtain ⟨a, ha, rfl⟩ := ha''
    exact fun i => hcle a ha (σ i)
  have hH'' : ∀ j'', j'' ∈ hullIndices P'' ↔ c ∘ σ ∈ P''.size j'' :=
    mem_hullIndices_iff_least hB hS hL'' hE'' P'' hMR'' hc''A hc''le
  
  have hnotinit : c ∘ σ ∉ P''.initialSize := by
    intro hci
    apply hj''.1
    apply Set.Subset.antisymm (hIIhull R'')
    rw [hMR'', span_monomials_eq_of_least P''.coordinates P''.snc hc''A hc''le, P''.presentation_eq]
    apply span_subset_span_of_subset_span
    rw [Set.singleton_subset_iff]
    apply subset_span
    exact Or.inl ⟨c ∘ σ, hci, rfl⟩
  have hsub : hullIndices P ⊆ τ '' hullIndices P'' := by
    intro j hj
    have hc : c ∈ P.size j := (hH j).1 hj
    rcases hcover j with hu | ⟨j'', rfl⟩
    · exact absurd (by rw [hinit]; exact ⟨c, Or.inr (Set.mem_iUnion₂.2 ⟨j, hu, hc⟩), rfl⟩) hnotinit
    · refine ⟨j'', (hH'' j'').2 ?_, rfl⟩
      rw [hsize]
      exact ⟨c, hc, rfl⟩
  
  have hcard : ∀ R0 : Subalgebra k K, R0 ∈ X → InNonMonomialLocus π II ρ₀ R0 →
      ∀ Q : LogMonomialPresentation π II R0, (hullIndices Q).ncard = ρ₀ := by
    intro R0 hR0 hj0 Q
    have h1 := hOrd R0 hR0 hj0.1 Q
    have h2 := hj0.2
    unfold OrderAtLeast at h2
    push Not at h2
    obtain ⟨Q0, hQ0⟩ := h2
    have h3 := (hNI K X π II R0 Q Q0 hX hR0 (hPrin R0 hR0) hj0.1).1
    rw [← Nat.card_eq_fintype_card] at h1 hQ0
    change ρ₀ ≤ Nat.card ↥(hullIndices Q) at h1
    change Nat.card ↥(hullIndices Q0) < ρ₀ + 1 at hQ0
    rw [← Nat.card_coe_set_eq]
    omega
  have hHeq : hullIndices P = τ '' hullIndices P'' :=
    Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_image_of_injective _ hτ, hcard R'' hR'' hj'' P'', hcard R hR hj P]) (Set.toFinite _)
  
  have hres : residualExponents P'' = (fun a => a ∘ σ) '' residualExponents P := by
    unfold residualExponents
    ext b
    constructor
    · rintro (hb | hb)
      · rw [hinit] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        refine ⟨a, ?_, rfl⟩
        rcases ha with ha | ha
        · exact Or.inl ha
        · obtain ⟨j, hu, ha⟩ := Set.mem_iUnion₂.1 ha
          refine Or.inr (Set.mem_iUnion₂.2 ⟨j, ?_, ha⟩)
          intro hjH
          rw [hHeq] at hjH
          obtain ⟨j'', -, rfl⟩ := hjH
          exact (hyu _).1 hu j'' rfl
      · obtain ⟨j'', hj''n, hb⟩ := Set.mem_iUnion₂.1 hb
        rw [hsize] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        refine ⟨a, Or.inr (Set.mem_iUnion₂.2 ⟨τ j'', ?_, ha⟩), rfl⟩
        intro hjH
        rw [hHeq] at hjH
        obtain ⟨j3, hj3, he3⟩ := hjH
        apply hj''n
        rw [← hτ he3]
        exact hj3
    · rintro ⟨a, ha, rfl⟩
      rcases ha with ha | ha
      · left
        rw [hinit]
        exact ⟨a, Or.inl ha, rfl⟩
      · obtain ⟨j, hjn, ha⟩ := Set.mem_iUnion₂.1 ha
        rcases hcover j with hu | ⟨j'', rfl⟩
        · left
          rw [hinit]
          exact ⟨a, Or.inr (Set.mem_iUnion₂.2 ⟨j, hu, ha⟩), rfl⟩
        · right
          refine Set.mem_iUnion₂.2 ⟨j'', ?_, ?_⟩
          · intro h
            apply hjn
            rw [hHeq]
            exact ⟨j'', h, rfl⟩
          · rw [hsize]
            exact ⟨a, ha, rfl⟩
  intro P3
  rw [(hNI K X π II R'' P3 P'' hX hR'' (hPrin R'' hR'') hj''.1).2, hres, span_monomials_reindex P P'' σ hσ he heu]

theorem residualSpansLocallyFinite_of_induced (hLN : PresentationsExtendToChart k) (hME : MonomialHullEq k) (hNI : ResidualExponentsIntrinsic k) : ResidualSpansLocallyFinite k := by
  classical
  intro K _ _ X π II ρ₀ hin R hR hj
  obtain ⟨P⟩ := hin.2.2.1 R hR
  obtain ⟨A, hA, hRA, hAX, hind⟩ := hLN K X π II R P hin.1 hin.2.1 hR
  obtain ⟨B, hBsub, hBfin, hBle⟩ := dickson_lemma (residualExponents P)
  refine ⟨A, monomial P.coordinates '' B, hA, hAX, hRA, hBfin.image _, ?_⟩
  intro R' hR' hj'
  obtain ⟨P'', hP''⟩ := hind R' hR'
  have hR'X := hAX hR'
  have key := residualSpans_eq_of_induced hME hNI hin hR hR'X hj hj' P P'' hP''
  unfold IsInducedPresentation at hP''
  obtain ⟨σ, τ, hσ, hτ, he, heu, -⟩ := hP''
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R' (monomial P.coordinates '' residualExponents P) =
      _root_.Desingularization.LogRegularModels.spanIn R' (monomial P.coordinates '' B) := by
    apply Set.Subset.antisymm
    · apply span_subset_span_of_subset_span
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hba⟩ := hBle a ha
      rw [monomial_eq_mul_of_le P.coordinates hba]
      have hm : monomial P.coordinates (a - b) ∈ R' := monomial_reindex_mem P P'' σ hσ he heu (a - b)
      have hmem := Submodule.smul_mem (Submodule.span R' (monomial P.coordinates '' B)) (⟨_, hm⟩ : R')
        (Submodule.subset_span ⟨b, hb, rfl⟩)
      have h2 : (⟨_, hm⟩ : R') • monomial P.coordinates b = monomial P.coordinates b * monomial P.coordinates (a - b) := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
      rw [h2] at hmem
      exact hmem
    · exact span_mono (Set.image_mono hBsub)
  refine ⟨?_, fun P3 => (key.2 P3).trans hspan⟩
  rintro _ ⟨b, -, rfl⟩
  obtain ⟨w, hw, hweq⟩ := monomial_reindex P P'' σ hσ he heu b
  obtain ⟨hw1, hw2⟩ := hw
  rw [hweq]
  apply Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.unit_mul_mem_monomials
  · refine ⟨hw1, Units.ne_zero w, ?_⟩
    simpa using hw2
  · exact Desingularization.WeakFactorization.MonomialTowers.TowerComposition.logMonomial_mem_monomials hin.1 hR'X P''.coordinates P''.snc (b ∘ σ)

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
