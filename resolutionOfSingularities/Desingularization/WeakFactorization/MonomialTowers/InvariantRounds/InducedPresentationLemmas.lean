import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.MinimalGenerators
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.InducedPresentations
import Desingularization.WeakFactorization.MonomialTowers.UnitTimesMonomial
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih h

private theorem prod_pow_eq_unit_mul_of_unit_off_range {R'' : Subalgebra k K} {r r'' : ℕ}
    (e : Fin r → Kˣ) (e'' : Fin r'' → Kˣ) (σ : Fin r'' → Fin r) (hσ : Function.Injective σ)
    (hσe : ∀ i, ((e'' i : Kˣ) : K) = ((e (σ i) : Kˣ) : K))
    (hU : ∀ j, j ∉ Set.range σ → _root_.Desingularization.LogRegularModels.IsUnitIn R'' ((e j : Kˣ) : K))
    (a : Fin r → ℕ) :
    ∃ w, _root_.Desingularization.LogRegularModels.IsUnitIn R'' w ∧
      ∏ i, ((e i : Kˣ) : K) ^ a i = w * ∏ i, ((e'' i : Kˣ) : K) ^ (a ∘ σ) i := by
  classical
  refine ⟨∏ i ∈ (Finset.univ.image σ)ᶜ, ((e i : Kˣ) : K) ^ a i, ?_, ?_⟩
  · apply Finset.prod_induction _ (fun x => _root_.Desingularization.LogRegularModels.IsUnitIn R'' x)
    · intro x y hx hy
      exact isUnitIn_mul hx hy
    · exact isUnitIn_one
    · intro i hi
      apply isUnitIn_pow
      apply hU
      rintro ⟨i'', rfl⟩
      simp at hi
  · rw [← Finset.prod_mul_prod_compl (Finset.univ.image σ), Finset.prod_image (fun x _ y _ h => hσ h), mul_comm]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => by simp [hσe])

theorem exists_induced_presentation {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K} (P : LogMonomialPresentation π II R)
    (C'' : _root_.Desingularization.LogRegularModels.LogCoordinates R'' (π R'')) (hC'' : SncCoordinates C'') (σ : Fin C''.r → Fin P.coordinates.r) (hσ : Function.Injective σ)
    (hσe : ∀ i, ((C''.e i : Kˣ) : K) = ((P.coordinates.e (σ i) : Kˣ) : K))
    (hσU : ∀ j, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R'' ((P.coordinates.e j : Kˣ) : K) ↔ ∃ i, σ i = j)
    (β : Fin P.coordinates.c → Option (Fin C''.c))
    (hβ1 : ∀ t, P.coordinates.y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R'' → ∃ t', β t = some t' ∧ C''.y t' = P.coordinates.y t)
    (hβ3 : ∀ t s, β t = β s → β t ≠ none → t = s)
    (hyR : ∀ t, P.coordinates.y t ∈ R'')
    (hII : II R'' = _root_.Desingularization.LogRegularModels.spanIn R'' (presentationGenerators P)) :
    ∃ P'' : LogMonomialPresentation π II R'', IsInducedPresentation P P'' := by
  classical
  have hne : ∀ x, _root_.Desingularization.LogRegularModels.IsUnitIn R'' x → x ≠ 0 := fun x h => by
    rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at h
    exact h.2.1
  
  obtain ⟨n, τ, hτ, hτS⟩ : ∃ (n : ℕ) (τ : Fin n → Fin P.coefficient'), Function.Injective τ ∧
      ∀ j, (¬ _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)) ↔ ∃ j'', τ j'' = j) := by
    let S := Finset.univ.filter (fun j => ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)))
    refine ⟨S.card, S.orderEmbOfFin rfl, (S.orderEmbOfFin rfl).injective, fun j => ?_⟩
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]
    simp [S]
  have hmem : ∀ j'', P.coordinates.y (P.unit (τ j'')) ∈ _root_.Desingularization.LogRegularModels.nonUnits R'' := by
    intro j''
    rw [_root_.Desingularization.LogRegularModels.nonUnits.eq_1, Set.mem_ofPred_eq]
    exact ⟨hyR _, (hτS _).2 ⟨j'', rfl⟩⟩
  choose u hu1 hu2 using fun j'' => hβ1 _ (hmem j'')
  have hu_inj : Function.Injective u := by
    intro a b hab
    have h1 := hu1 a
    have h2 := hu1 b
    rw [hab] at h1
    have h3 : P.unit (τ a) = P.unit (τ b) :=
      hβ3 _ _ (h1.trans h2.symm) (by rw [h1]; exact Option.some_ne_none _)
    exact hτ (P.unit_injective h3)
  have hU : ∀ j, j ∉ Set.range σ → _root_.Desingularization.LogRegularModels.IsUnitIn R'' ((P.coordinates.e j : Kˣ) : K) := by
    intro j hj
    by_contra hn
    exact hj ((hσU j).1 hn)
  have hkey : ∀ a : Fin P.coordinates.r → ℕ, ∃ w, _root_.Desingularization.LogRegularModels.IsUnitIn R'' w ∧
      monomial P.coordinates a = w * monomial C'' (a ∘ σ) := by
    intro a
    obtain ⟨w, hw, h⟩ := prod_pow_eq_unit_mul_of_unit_off_range (R'' := R'') P.coordinates.e C''.e σ hσ hσe hU a
    refine ⟨w, hw, ?_⟩
    rw [monomial.eq_1, monomial.eq_1]
    exact h
  have hkey' : ∀ a : Fin P.coordinates.r → ℕ, ∃ w, _root_.Desingularization.LogRegularModels.IsUnitIn R'' w ∧
      monomial C'' (a ∘ σ) = w * monomial P.coordinates a := by
    intro a
    obtain ⟨w, hw, h⟩ := hkey a
    refine ⟨w⁻¹, isUnitIn_inv hw, ?_⟩
    rw [h, ← mul_assoc, inv_mul_cancel₀ (hne w hw), one_mul]
  let init'' : Set (Fin C''.r → ℕ) := (fun a => a ∘ σ) '' (P.initialSize ∪
    ⋃ j, ⋃ (_ : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))), P.size j)
  let size'' : Fin n → Set (Fin C''.r → ℕ) := fun j'' => (fun a => a ∘ σ) '' P.size (τ j'')
  have hinit : ∀ a ∈ P.initialSize, a ∘ σ ∈ init'' := fun a ha =>
    Set.mem_image_of_mem (fun a => a ∘ σ) (Set.mem_union_left _ ha)
  have hinitU : ∀ j, _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j)) →
      ∀ a ∈ P.size j, a ∘ σ ∈ init'' := fun j hj a ha =>
    Set.mem_image_of_mem (fun a => a ∘ σ)
      (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, ha⟩⟩))
  have hsize : ∀ j'', ∀ a ∈ P.size (τ j''), a ∘ σ ∈ size'' j'' := fun j'' a ha =>
    Set.mem_image_of_mem (fun a => a ∘ σ) ha
  refine ⟨⟨C'', hC'', n, u, hu_inj, init'', size'', ?_, ?_⟩, ?_⟩
  · rw [hII, presentationGenerators.eq_1]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_unit_mul
      rintro x (⟨a, ha, rfl⟩ | hx)
      · obtain ⟨w, hw, h⟩ := hkey a
        exact ⟨w, _, hw, Set.mem_union_left _ (Set.mem_image_of_mem _ (hinit a ha)), h⟩
      · obtain ⟨j, a, ha, rfl⟩ := Set.mem_iUnion.1 hx
        obtain ⟨w, hw, h⟩ := hkey a
        dsimp only
        by_cases hj : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))
        · refine ⟨w * P.coordinates.y (P.unit j), monomial C'' (a ∘ σ), isUnitIn_mul hw hj,
            Set.mem_union_left _ (Set.mem_image_of_mem _ (hinitU j hj a ha)), ?_⟩
          rw [h]
          ring
        · obtain ⟨j'', rfl⟩ := (hτS j).1 hj
          refine ⟨w, monomial C'' (a ∘ σ) * C''.y (u j''), hw,
            Set.mem_union_right _ (Set.mem_iUnion.2 ⟨j'', a ∘ σ, hsize j'' a ha, rfl⟩), ?_⟩
          rw [h, hu2, mul_assoc]
    · apply spanIn_subset_of_unit_mul
      rintro x (⟨b, hb, rfl⟩ | hx)
      · obtain ⟨a, ha, rfl⟩ := hb
        obtain ⟨w, hw, h⟩ := hkey' a
        rcases ha with ha | ha
        · exact ⟨w, _, hw, Set.mem_union_left _ (Set.mem_image_of_mem _ ha), h⟩
        · obtain ⟨j, hj, ha⟩ := by simpa only [Set.mem_iUnion] using ha
          refine ⟨w * (P.coordinates.y (P.unit j))⁻¹, monomial P.coordinates a * P.coordinates.y (P.unit j),
            isUnitIn_mul hw (isUnitIn_inv hj),
            Set.mem_union_right _ (Set.mem_iUnion.2 ⟨j, a, ha, rfl⟩), ?_⟩
          dsimp only
          rw [h, mul_assoc w, mul_left_comm _ (monomial P.coordinates a), inv_mul_cancel₀ (hne _ hj), mul_one]
      · obtain ⟨j'', b, hb, rfl⟩ := Set.mem_iUnion.1 hx
        obtain ⟨a, ha, rfl⟩ := hb
        obtain ⟨w, hw, h⟩ := hkey' a
        refine ⟨w, monomial P.coordinates a * P.coordinates.y (P.unit (τ j'')), hw,
          Set.mem_union_right _ (Set.mem_iUnion.2 ⟨τ j'', a, ha, rfl⟩), ?_⟩
        dsimp only
        rw [h, hu2, mul_assoc]
  · obtain ⟨a, ha⟩ := P.nondegenerate
    rcases ha with ha | ha
    · exact ⟨a ∘ σ, Set.mem_union_left _ (hinit a ha)⟩
    · obtain ⟨j, ha⟩ := Set.mem_iUnion.1 ha
      by_cases hj : _root_.Desingularization.LogRegularModels.IsUnitIn R'' (P.coordinates.y (P.unit j))
      · exact ⟨a ∘ σ, Set.mem_union_left _ (hinitU j hj a ha)⟩
      · obtain ⟨j'', rfl⟩ := (hτS j).1 hj
        exact ⟨a ∘ σ, Set.mem_union_right _ (Set.mem_iUnion.2 ⟨j'', hsize j'' a ha⟩)⟩
  · rw [IsInducedPresentation.eq_1]
    refine ⟨σ, τ, hσ, hτ, hσe, fun i => ?_, hu2, fun j => ?_, fun j'' => rfl, rfl⟩
    · constructor
      · intro hi i'' h
        exact (hσU i).2 ⟨i'', h⟩ hi
      · intro h
        by_contra hn
        obtain ⟨i'', hi''⟩ := (hσU i).1 hn
        exact h i'' hi''
    · constructor
      · intro hj j'' h
        exact (hτS j).2 ⟨j'', h⟩ hj
      · intro h
        by_contra hn
        obtain ⟨j'', hj''⟩ := (hτS j).1 hn
        exact h j'' hj''

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
