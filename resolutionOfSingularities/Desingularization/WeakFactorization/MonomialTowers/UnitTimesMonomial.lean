import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsUnitTimesMonomial {R' : Subalgebra k K} {πR : Set K} (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates R' πR) (x : K) : Prop :=
  ∃ (b : Fin Cd'.r → ℕ) (w : K), _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ x = w * monomial Cd' b

theorem isUnitIn_one {R' : Subalgebra k K} : _root_.Desingularization.LogRegularModels.IsUnitIn R' 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_mul {R' : Subalgebra k K} {w w' : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R' w) (h' : _root_.Desingularization.LogRegularModels.IsUnitIn R' w') :
    _root_.Desingularization.LogRegularModels.IsUnitIn R' (w * w') :=
  ⟨mul_mem h.1 h'.1, mul_ne_zero h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem isUnitIn_inv {R' : Subalgebra k K} {w : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R' w) : _root_.Desingularization.LogRegularModels.IsUnitIn R' w⁻¹ :=
  ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩

variable {R' : Subalgebra k K} {πR : Set K} (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates R' πR)

theorem logMonomial_zero : monomial Cd' 0 = 1 := by simp [monomial]

theorem logMonomial_add (b b' : Fin Cd'.r → ℕ) : monomial Cd' (b + b') = monomial Cd' b * monomial Cd' b' := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

theorem logMonomial_single (i : Fin Cd'.r) : monomial Cd' (Pi.single i 1) = ((Cd'.e i : Kˣ) : K) := by
  unfold monomial
  rw [Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_apply, hj])]
  simp

theorem IsUnitTimesMonomial.of_isUnitIn {w : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn R' w) : IsUnitTimesMonomial Cd' w := ⟨0, w, h, by rw [logMonomial_zero, mul_one]⟩

theorem IsUnitTimesMonomial.one : IsUnitTimesMonomial Cd' 1 := IsUnitTimesMonomial.of_isUnitIn Cd' isUnitIn_one

theorem IsUnitTimesMonomial.coord (i : Fin Cd'.r) : IsUnitTimesMonomial Cd' ((Cd'.e i : Kˣ) : K) :=
  ⟨Pi.single i 1, 1, isUnitIn_one, by rw [logMonomial_single, one_mul]⟩

theorem IsUnitTimesMonomial.mul {x y : K} (hx : IsUnitTimesMonomial Cd' x) (hy : IsUnitTimesMonomial Cd' y) : IsUnitTimesMonomial Cd' (x * y) := by
  obtain ⟨b, w, hw, rfl⟩ := hx
  obtain ⟨b', w', hw', rfl⟩ := hy
  exact ⟨b + b', w * w', isUnitIn_mul hw hw', by rw [logMonomial_add]; ring⟩

theorem IsUnitTimesMonomial.pow {x : K} (hx : IsUnitTimesMonomial Cd' x) (n : ℕ) : IsUnitTimesMonomial Cd' (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IsUnitTimesMonomial.one Cd'
  | succ n ih => rw [pow_succ]; exact IsUnitTimesMonomial.mul Cd' ih hx

theorem IsUnitTimesMonomial.prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitTimesMonomial Cd' (f i)) :
    IsUnitTimesMonomial Cd' (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitTimesMonomial Cd') (fun _ _ => IsUnitTimesMonomial.mul Cd') (IsUnitTimesMonomial.one Cd') h

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_of_unit_mul {R' : Subalgebra k K} {A B : Set K}
    (h : ∀ x ∈ A, ∃ w y, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ y ∈ B ∧ x = w * y) :
    _root_.Desingularization.LogRegularModels.spanIn R' A ⊆ _root_.Desingularization.LogRegularModels.spanIn R' B :=
  Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.spanIn_subset_spanIn_of_subset (fun x hx => by
    obtain ⟨w, y, hw, hy, rfl⟩ := h x hx
    exact Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.mul_mem_spanIn hw.1 (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.subset_spanIn _ _ hy))

def _root_.Desingularization.WeakFactorization.MonomialTowers.logCoordinatesOfRadicalEq {R : Subalgebra k K} {A B : Set K} (C0 : _root_.Desingularization.LogRegularModels.LogCoordinates R A) (h : _root_.Desingularization.LogRegularModels.radical R A = _root_.Desingularization.LogRegularModels.radical R B) :
    _root_.Desingularization.LogRegularModels.LogCoordinates R B :=
  { C0 with bdry := (by obtain ⟨a₀, h1, h2, h3⟩ := C0.bdry; exact ⟨a₀, h1, h2, h.symm.trans h3⟩) }

theorem logMonomialPresentation_of_dominating {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (P : LogMonomialPresentation π II R) (D' II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates R' (D' R')) (hsnc : SncCoordinates Cd') (he : ∀ i, IsUnitTimesMonomial Cd' ((P.coordinates.e i : Kˣ) : K))
    (fy : Fin P.coordinates.c → Option (Fin Cd'.c))
    (hy : ∀ t, (fy t = none → IsUnitTimesMonomial Cd' (P.coordinates.y t)) ∧
      ∀ t', fy t = some t' → ∃ x, IsUnitTimesMonomial Cd' x ∧ P.coordinates.y t = x * Cd'.y t')
    (hinj : ∀ t s t', fy t = some t' → fy s = some t' → t = s)
    (heq : II' R' = _root_.Desingularization.LogRegularModels.spanIn R' (monomial P.coordinates '' P.initialSize ∪ ⋃ j, (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j)) :
    Nonempty (LogMonomialPresentation D' II' R') := by
  classical
  have amMono : ∀ a, IsUnitTimesMonomial Cd' (monomial P.coordinates a) := fun a =>
    IsUnitTimesMonomial.prod Cd' _ _ (fun i _ => IsUnitTimesMonomial.pow Cd' (he i) (a i))
  let ι := {j : Fin P.coefficient' // (fy (P.unit j)).isSome}
  let eqv := Fintype.equivFin ι
  let tj : ι → Fin Cd'.c := fun j => (fy (P.unit j.1)).get j.2
  have htj : ∀ j : ι, fy (P.unit j.1) = some (tj j) := fun j => (Option.some_get j.2).symm
  let u' : Fin (Fintype.card ι) → Fin Cd'.c := fun m => tj (eqv.symm m)
  let n0' : Set (Fin Cd'.r → ℕ) := {b | ∃ w, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ ((∃ a ∈ P.initialSize, monomial P.coordinates a = w * monomial Cd' b) ∨
    ∃ j, fy (P.unit j) = none ∧ ∃ a ∈ P.size j, monomial P.coordinates a * P.coordinates.y (P.unit j) = w * monomial Cd' b)}
  let n' : Fin (Fintype.card ι) → Set (Fin Cd'.r → ℕ) := fun m => {b | ∃ w, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧
    ∃ a ∈ P.size (eqv.symm m).1, monomial P.coordinates a * P.coordinates.y (P.unit (eqv.symm m).1) = w * monomial Cd' b * Cd'.y (u' m)}
  have old_j : ∀ j a, a ∈ P.size j → (fy (P.unit j) = none ∧ ∃ b w, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ b ∈ n0' ∧
      monomial P.coordinates a * P.coordinates.y (P.unit j) = w * monomial Cd' b) ∨
      ∃ m b w, _root_.Desingularization.LogRegularModels.IsUnitIn R' w ∧ b ∈ n' m ∧ monomial P.coordinates a * P.coordinates.y (P.unit j) = w * (monomial Cd' b * Cd'.y (u' m)) := by
    intro j a ha
    rcases hf : fy (P.unit j) with _ | t'
    · obtain ⟨b, w, hw, hx⟩ := IsUnitTimesMonomial.mul Cd' (amMono a) ((hy (P.unit j)).1 hf)
      exact Or.inl ⟨rfl, b, w, hw, ⟨w, hw, Or.inr ⟨j, hf, a, ha, hx⟩⟩, hx⟩
    · obtain ⟨x, hx, hyx⟩ := (hy (P.unit j)).2 t' hf
      obtain ⟨b, w, hw, hb⟩ := IsUnitTimesMonomial.mul Cd' (amMono a) hx
      have hjs : (fy (P.unit j)).isSome := by rw [hf]; rfl
      let jj : ι := ⟨j, hjs⟩
      have hu : u' (eqv jj) = t' := by
        show tj (eqv.symm (eqv jj)) = t'
        rw [Equiv.symm_apply_apply]
        have := htj jj
        rw [hf] at this
        exact (Option.some_injective _ this).symm
      have hprod : monomial P.coordinates a * P.coordinates.y (P.unit j) = w * monomial Cd' b * Cd'.y (u' (eqv jj)) := by
        rw [hu, hyx, ← mul_assoc, hb]
      refine Or.inr ⟨eqv jj, b, w, hw, ⟨w, hw, a, ?_, ?_⟩, by rw [hprod]; ring⟩
      · rw [Equiv.symm_apply_apply]; exact ha
      · rw [Equiv.symm_apply_apply]; exact hprod
  refine ⟨⟨Cd', hsnc, Fintype.card ι, u', ?_, n0', n', ?_, ?_⟩⟩
  · intro m m' hmm
    have h1 := htj (eqv.symm m)
    have h2 := htj (eqv.symm m')
    have h3 : tj (eqv.symm m) = tj (eqv.symm m') := hmm
    rw [h3] at h1
    have := P.unit_injective (hinj _ _ _ h1 h2)
    exact eqv.symm.injective (Subtype.ext this)
  · rw [heq]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_unit_mul
      rintro x (⟨a, ha, rfl⟩ | hx)
      · obtain ⟨b, w, hw, hb⟩ := amMono a
        exact ⟨w, monomial Cd' b, hw, Or.inl ⟨b, ⟨w, hw, Or.inl ⟨a, ha, hb⟩⟩, rfl⟩, hb⟩
      · obtain ⟨j, a, ha, rfl⟩ := Set.mem_iUnion.1 hx
        rcases old_j j a ha with ⟨-, b, w, hw, hb, he'⟩ | ⟨m, b, w, hw, hb, he'⟩
        · exact ⟨w, monomial Cd' b, hw, Or.inl ⟨b, hb, rfl⟩, he'⟩
        · exact ⟨w, _, hw, Or.inr (Set.mem_iUnion.2 ⟨m, b, hb, rfl⟩), he'⟩
    · apply spanIn_subset_of_unit_mul
      rintro x (⟨b, ⟨w, hw, hb⟩, rfl⟩ | hx)
      · rcases hb with ⟨a, ha, he'⟩ | ⟨j, -, a, ha, he'⟩
        · exact ⟨w⁻¹, monomial P.coordinates a, isUnitIn_inv hw, Or.inl ⟨a, ha, rfl⟩,
            by rw [he', ← mul_assoc, inv_mul_cancel₀ hw.2.1, one_mul]⟩
        · exact ⟨w⁻¹, monomial P.coordinates a * P.coordinates.y (P.unit j), isUnitIn_inv hw,
            Or.inr (Set.mem_iUnion.2 ⟨j, a, ha, rfl⟩),
            by rw [he', ← mul_assoc, inv_mul_cancel₀ hw.2.1, one_mul]⟩
      · obtain ⟨m, b, ⟨w, hw, a, ha, he'⟩, rfl⟩ := Set.mem_iUnion.1 hx
        refine ⟨w⁻¹, _, isUnitIn_inv hw, Or.inr (Set.mem_iUnion.2 ⟨(eqv.symm m).1, a, ha, rfl⟩), ?_⟩
        show monomial Cd' b * Cd'.y (u' m) = w⁻¹ * (monomial P.coordinates a * P.coordinates.y (P.unit (eqv.symm m).1))
        rw [he', mul_assoc, ← mul_assoc w⁻¹, inv_mul_cancel₀ hw.2.1, one_mul]
  · obtain ⟨a, ha | ha⟩ := P.nondegenerate
    · obtain ⟨b, w, hw, hb⟩ := amMono a
      exact ⟨b, Or.inl ⟨w, hw, Or.inl ⟨a, ha, hb⟩⟩⟩
    · obtain ⟨j, ha⟩ := Set.mem_iUnion.1 ha
      rcases old_j j a ha with ⟨-, b, -, -, hb, -⟩ | ⟨m, b, -, -, hb, -⟩
      · exact ⟨b, Or.inl hb⟩
      · exact ⟨b, Or.inr (Set.mem_iUnion.2 ⟨m, hb⟩)⟩

end

end Desingularization.WeakFactorization.MonomialTowers
