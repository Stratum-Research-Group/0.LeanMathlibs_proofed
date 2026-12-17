import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.LogMonomialNeighborhood
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subset_monomialHull {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} : II R ⊆ monomialHull π II R := by
  intro x hx
  simp only [monomialHull, Set.mem_iInter]
  intro S hS
  exact hS.2 hx

theorem spanIn_monomials_minimal {R R'' : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (he : ∀ i, ((C.e i : Kˣ) : K) ∈ R'') (N : Set (Fin C.r → ℕ)) :
    _root_.Desingularization.LogRegularModels.spanIn R'' (monomial C '' N) = _root_.Desingularization.LogRegularModels.spanIn R'' (monomial C '' {a | Minimal (· ∈ N) a}) := by
  apply Set.Subset.antisymm
  · unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba⟩ := (dickson_minimal_finite N).2 a ha
    rw [monomial_split_sub C hba]
    exact Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mul_mem_submodule
      (monomial_mem_of_exponents_mem C he (a - b)) (Submodule.subset_span ⟨b, hb, rfl⟩)
  · unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (Set.image_mono fun a ha => ha.prop)

theorem induced_monomial_split {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P'' : LogMonomialPresentation π II R'')
    (σ : Fin P''.coordinates.r → Fin P.coordinates.r) (hσ : Function.Injective σ)
    (he : ∀ i'', ((P''.coordinates.e i'' : Kˣ) : K) = ((P.coordinates.e (σ i'') : Kˣ) : K))
    (heU : ∀ i, _root_.Desingularization.LogRegularModels.IsUnitIn R'' ((P.coordinates.e i : Kˣ) : K) ↔ ∀ i'', σ i'' ≠ i) :
    ∃ U : (Fin P.coordinates.r → ℕ) → K, (∀ a, _root_.Desingularization.LogRegularModels.IsUnitIn R'' (U a)) ∧ ∀ a, monomial P.coordinates a = monomial P''.coordinates (a ∘ σ) * U a := by
  classical
  refine ⟨fun a => ∏ i ∈ (Finset.univ.image σ)ᶜ, ((P.coordinates.e i : Kˣ) : K) ^ a i, fun a => ?_, fun a => ?_⟩
  · refine Finset.prod_induction _ (fun x => _root_.Desingularization.LogRegularModels.IsUnitIn R'' x)
      (fun _ _ h1 h2 => isUnitIn_mul h1 h2) isUnitIn_one ?_
    intro i hi
    refine isUnitIn_pow ((heU i).2 ?_) _
    intro i'' h
    exact (Finset.mem_compl.1 hi) (Finset.mem_image.2 ⟨i'', Finset.mem_univ _, h⟩)
  · dsimp only
    unfold monomial
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image σ) (fun i => ((P.coordinates.e i : Kˣ) : K) ^ a i),
      Finset.prod_image hσ.injOn]
    congr 1
    refine Finset.prod_congr rfl fun i'' _ => ?_
    rw [he i'']
    rfl

theorem induced_spanIn_monomials {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P'' : LogMonomialPresentation π II R'')
    (σ : Fin P''.coordinates.r → Fin P.coordinates.r) (U : (Fin P.coordinates.r → ℕ) → K) (hU : ∀ a, _root_.Desingularization.LogRegularModels.IsUnitIn R'' (U a))
    (hs : ∀ a, monomial P.coordinates a = monomial P''.coordinates (a ∘ σ) * U a) (N : Set (Fin P.coordinates.r → ℕ)) :
    _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P''.coordinates '' ((fun a => a ∘ σ) '' N)) = _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P.coordinates '' N) := by
  have hne : ∀ a, U a ≠ 0 := fun a => (hU a).2.1
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_unit_mul
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨(U a)⁻¹, monomial P.coordinates a, isUnitIn_inv (hU a), ⟨a, ha, rfl⟩, ?_⟩
    rw [hs a, mul_comm (monomial P''.coordinates (a ∘ σ)) (U a), inv_mul_cancel_left₀ (hne a)]
  · apply spanIn_subset_of_unit_mul
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨U a, monomial P''.coordinates (a ∘ σ), hU a, ⟨a ∘ σ, ⟨a, ha, rfl⟩, rfl⟩, by rw [hs a, mul_comm]⟩

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

private theorem isUnitIn_left_of_mul {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {a b : K}
    (ha : a ∈ R) (hb : b ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R a := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  obtain ⟨-, h0, hinv⟩ := h
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨ha, left_ne_zero_of_mul h0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
  rw [this]
  exact R.mul_mem hb hinv

private theorem induced_all_exponents {k K : Type u} [Field k] [Field K] [Algebra k K]
    {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K}
    (P : LogMonomialPresentation π II R) (P'' : LogMonomialPresentation π II R'')
    (σ : Fin P''.coordinates.r → Fin P.coordinates.r) (τ : Fin P''.coefficient' → Fin P.coefficient')
    (hτU : ∀ j, _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)) ↔ ∀ j'', τ j'' ≠ j)
    (hsize : ∀ j'', P''.size j'' = (fun a => a ∘ σ) '' P.size (τ j''))
    (hinit : P''.initialSize = (fun a => a ∘ σ) ''
      (P.initialSize ∪ ⋃ j, ⋃ (_ : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))), P.size j)) :
    P''.initialSize ∪ ⋃ j'', P''.size j'' = (fun a => a ∘ σ) '' (P.initialSize ∪ ⋃ j, P.size j) := by
  apply Set.Subset.antisymm
  · rintro b (hb | hb)
    · rw [hinit] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      refine ⟨a, ?_, rfl⟩
      rcases ha with ha | ha
      · exact Or.inl ha
      · obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 ha
        exact Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩)
    · obtain ⟨j'', hj''⟩ := Set.mem_iUnion.1 hb
      rw [hsize] at hj''
      obtain ⟨a, ha, rfl⟩ := hj''
      exact ⟨a, Or.inr (Set.mem_iUnion.2 ⟨τ j'', ha⟩), rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    rcases ha with ha | ha
    · left
      rw [hinit]
      exact ⟨a, Or.inl ha, rfl⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ha
      by_cases hu : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))
      · left
        rw [hinit]
        exact ⟨a, Or.inr (Set.mem_iUnion₂.2 ⟨j, hu, hj⟩), rfl⟩
      · right
        obtain ⟨j'', rfl⟩ : ∃ j'', τ j'' = j := by
          by_contra hc
          exact hu ((hτU j).2 fun j'' h => hc ⟨j'', h⟩)
        refine Set.mem_iUnion.2 ⟨j'', ?_⟩
        rw [hsize]
        exact ⟨a, hj, rfl⟩

private theorem coord_mem_of_snc {k K : Type u} [Field k] [Field K] [Algebra k K]
    {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (P : LogMonomialPresentation π II R) (i : Fin P.coordinates.r) : ((P.coordinates.e i : Kˣ) : K) ∈ R := by
  have hmem : ((P.coordinates.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    rw [P.coordinates.maxl]
    refine Submodule.subset_span (Or.inl ⟨Pi.single i 1, (P.snc _).2 (fun j => ?_), ?_, ?_⟩)
    · by_cases h : j = i <;> simp [Pi.single_apply, h]
    · intro h
      have := congrFun h i
      simp at this
    · rw [Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_apply, hj])]
      simp
  simp only [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq] at hmem
  exact hmem.1

theorem rhoGe_locus_open_of_intrinsic_exponents (hN : ResidualExponentsIntrinsic k) : RhoGeLocusOpen k := by
  classical
  intro K _ _ X π II n hS hII hL hM A hA hAX R hR hne hord
  have hRX : R ∈ X := hAX hR
  obtain ⟨P⟩ := hL R hRX
  obtain ⟨A', hA', hRA', hA'X, hind⟩ := log_monomial_neighborhood k K X π II R P hS hII hRX
  obtain ⟨f1, hf1A, g, hgA', hf1, hg, heq⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_away_eq_away_of_mem_spec hA hA' hR hRA'
  have hEq := TowerComposition.monomialHull_eq_span_presentation (k := k)
  have heR : ∀ i, ((P.coordinates.e i : Kˣ) : K) ∈ R := coord_mem_of_snc P
  have hwit : ∀ j : Fin P.coefficient', ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ ∀ R'' : Subalgebra k K, T ⊆ R'' →
      (∀ i, ((P.coordinates.e i : Kˣ) : K) ∈ R'') → j ∈ hullIndices P →
      _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P.coordinates '' P.size j) =
        _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P.coordinates '' (P.initialSize ∪ ⋃ j, P.size j)) := by
    intro j
    by_cases hj : j ∈ hullIndices P
    · have hj' : _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R := hj
      have h1 : _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' {a | Minimal (· ∈ P.size j) a}) =
          _root_.Desingularization.LogRegularModels.spanIn R
            (monomial P.coordinates '' {a | Minimal (· ∈ P.initialSize ∪ ⋃ j, P.size j) a}) := by
        rw [← spanIn_monomials_minimal P.coordinates heR, ← spanIn_monomials_minimal P.coordinates heR, hj']
        exact hEq K X π II R P hS hRX
      obtain ⟨T, hTf, hTR, hT⟩ := spanIn_eq_finite_witness ((dickson_minimal_finite _).1.image _)
        ((dickson_minimal_finite _).1.image _) h1
      refine ⟨T, hTf, hTR, fun R'' hT'' he'' _ => ?_⟩
      rw [spanIn_monomials_minimal P.coordinates he'', spanIn_monomials_minimal P.coordinates he'' (P.initialSize ∪ ⋃ j, P.size j)]
      exact hT R'' hT''
    · exact ⟨∅, Set.finite_empty, Set.empty_subset _, fun _ _ _ h => absurd h hj⟩
  choose T hTf hTR hT using hwit
  have hT0f : ((⋃ j, T j) ∪ Set.range (fun i => ((P.coordinates.e i : Kˣ) : K))).Finite :=
    (Set.finite_iUnion hTf).union (Set.finite_range _)
  have hT0R : (⋃ j, T j) ∪ Set.range (fun i => ((P.coordinates.e i : Kˣ) : K)) ⊆ R :=
    Set.union_subset (Set.iUnion_subset hTR) (Set.range_subset_iff.2 heR)
  obtain ⟨f2, hf2A, hf2, hT0⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isUnitIn_subset_away hR hT0f hT0R
  refine ⟨f1 * f2, A.mul_mem hf1A hf2A, isUnitIn_mul hf1 hf2, ?_⟩
  intro R'' hR'' hu hne''
  have hAR'' : A ≤ R'' := le_of_mem_spec hR''
  have hu1 : _root_.Desingularization.LogRegularModels.IsUnitIn R'' f1 :=
    isUnitIn_left_of_mul (hAR'' hf1A) (hAR'' hf2A) hu
  have hu2 : _root_.Desingularization.LogRegularModels.IsUnitIn R'' f2 :=
    isUnitIn_left_of_mul (hAR'' hf2A) (hAR'' hf1A) (by rwa [mul_comm] at hu)
  have hR''A' : R'' ∈ _root_.Desingularization.LogRegularModels.spec A' := by
    have h1 := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_away_of_isUnitIn
      hf1A hf1.2.1 hR'' hu1
    rw [heq] at h1
    exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away
      hgA' hg.2.1 h1).1
  have hR''X : R'' ∈ X := hA'X hR''A'
  have hT0R'' : (⋃ j, T j) ∪ Set.range (fun i => ((P.coordinates.e i : Kˣ) : K)) ⊆ R'' := fun x hx =>
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.away_le_of_inv_mem hAR'' hu2.2.2 (hT0 hx)
  have he'' : ∀ i, ((P.coordinates.e i : Kˣ) : K) ∈ R'' := fun i => hT0R'' (Set.mem_union_right _ ⟨i, rfl⟩)
  have hTj : ∀ j, T j ⊆ R'' := fun j x hx => hT0R'' (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨j, hx⟩))
  obtain ⟨P'', hP''⟩ := hind R'' hR''A'
  obtain ⟨σ, τ, hσ, hτ, he, heU, -, hτU, hsize, hinit⟩ := hP''
  obtain ⟨U, hU, hs⟩ := induced_monomial_split P P'' σ hσ he heU
  have hspan := induced_spanIn_monomials P P'' σ U hU hs
  have hhull'' : monomialHull π II R'' =
      _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P.coordinates '' (P.initialSize ∪ ⋃ j, P.size j)) := by
    rw [hEq K X π II R'' P'' hS hR''X, induced_all_exponents P P'' σ τ hτU hsize hinit, hspan]
  have hHj : ∀ j ∈ hullIndices P,
      _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P.coordinates '' P.size j) = monomialHull π II R'' :=
    fun j hj => by rw [hhull'']; exact hT j R'' (hTj j) he'' hj
  have hrange : hullIndices P ⊆ Set.range τ := by
    intro j hj
    by_contra hc
    have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)) :=
      (hτU j).2 (fun j'' h => hc ⟨j'', h⟩)
    apply hne''
    apply Set.Subset.antisymm subset_monomialHull
    rw [← hHj j hj, ← hspan (P.size j), P''.presentation_eq]
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe]
    apply Submodule.span_mono
    apply Set.subset_union_of_subset_left
    apply Set.image_mono
    rw [hinit]
    apply Set.image_mono
    intro a ha
    exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hunit, ha⟩)
  have hpre : τ ⁻¹' hullIndices P ⊆ hullIndices P'' := by
    intro j'' hj''
    show _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P''.coordinates '' P''.size j'') = monomialHull π II R''
    rw [hsize, hspan]
    exact hHj _ hj''
  intro P3
  have hcard := (hN K X π II R'' P3 P'' hS hR''X (hM R'' hR''X) hne'').1
  have h0 := hord P
  rw [← Nat.card_eq_fintype_card] at h0 ⊢
  change n ≤ Nat.card (hullIndices P) at h0
  change n ≤ Nat.card (hullIndices P3)
  rw [hcard]
  rw [Nat.card_coe_set_eq] at h0 ⊢
  calc n ≤ (hullIndices P).ncard := h0
    _ = (τ ⁻¹' hullIndices P).ncard := (Set.ncard_preimage_of_injective_subset_range hτ hrange).symm
    _ ≤ (hullIndices P'').ncard := Set.ncard_le_ncard hpre

theorem round_invariant_of_intrinsic_exponents (hN : ResidualExponentsIntrinsic k) : ResidualMeasureFinite k := by
  exact round_invariant_of_rhoGe_locus_open (rhoGe_locus_open_of_intrinsic_exponents k hN)

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
