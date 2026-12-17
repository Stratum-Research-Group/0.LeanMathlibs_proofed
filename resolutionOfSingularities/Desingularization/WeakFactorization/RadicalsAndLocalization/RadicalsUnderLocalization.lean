import Desingularization.WeakFactorization.WallAndWeightConditions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.RadicalsAndLocalization
open Desingularization.SemistableReduction.BallPresentations

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ _root_.Desingularization.LogRegularModels.localizationAt A q := by
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt (A : Subalgebra k K) (q : Ideal A) (c : A) (hc : c ∉ q) : (c : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A q := by
  exact Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩)

theorem exists_mul_mem_of_mem_localizationAt {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A q) :
    ∃ c : A, c ∉ q ∧ (c : K) * x ∈ A := by
  have h1 : (1 : A) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨b, hb, rfl⟩
    · exact ⟨1, h1, by simpa using hy⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]
        exact q.zero_mem
      rw [mul_inv_cancel₀ hb0]
      exact A.one_mem
  | algebraMap r => exact ⟨1, h1, by simpa using A.algebraMap_mem r⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨c, hc, hcy⟩ := ihy
    obtain ⟨d, hd, hdz⟩ := ihz
    refine ⟨c * d, fun h => (hq.mem_or_mem h).elim hc hd, ?_⟩
    have e : ((c * d : A) : K) * (y + z) = (d : K) * ((c : K) * y) + (c : K) * ((d : K) * z) := by
      push_cast; ring
    rw [e]
    exact A.add_mem (A.mul_mem d.2 hcy) (A.mul_mem c.2 hdz)
  | mul y z _ _ ihy ihz =>
    obtain ⟨c, hc, hcy⟩ := ihy
    obtain ⟨d, hd, hdz⟩ := ihz
    refine ⟨c * d, fun h => (hq.mem_or_mem h).elim hc hd, ?_⟩
    have e : ((c * d : A) : K) * (y * z) = ((c : K) * y) * ((d : K) * z) := by
      push_cast; ring
    rw [e]
    exact A.mul_mem hcy hdz

def idealOf (R : Subalgebra k K) (T : Set K) : Ideal R :=
  (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_radical_iff {R : Subalgebra k K} {T : Set K} (x : R) :
    (x : K) ∈ _root_.Desingularization.LogRegularModels.radical R T ↔ x ∈ (idealOf R T).radical := by
  have key : ∀ n : ℕ, (x ^ n ∈ idealOf R T ↔ ((x : K) ^ n ∈ Submodule.span R T)) := by
    intro n
    simp [idealOf, Submodule.mem_comap]
  constructor
  · rintro ⟨-, n, hn⟩
    exact Ideal.mem_radical_iff.2 ⟨n, (key n).2 hn⟩
  · intro hx
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 hx
    exact ⟨x.2, n, (key n).1 hn⟩

theorem spanIn_subset_radical {R : Subalgebra k K} {S T : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.radical R T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.radical R T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero =>
    refine ⟨R.zero_mem, 1, ?_⟩
    simp only [pow_one]
    exact (Submodule.span R T).zero_mem
  | add y z _ _ ihy ihz =>
    have hy := (mem_radical_iff (x := ⟨y, ihy.1⟩)).1 ihy
    have hz := (mem_radical_iff (x := ⟨z, ihz.1⟩)).1 ihz
    exact (mem_radical_iff (x := ⟨y, ihy.1⟩ + ⟨z, ihz.1⟩)).2 (Ideal.add_mem _ hy hz)
  | smul a y _ ihy =>
    have hy := (mem_radical_iff (x := ⟨y, ihy.1⟩)).1 ihy
    exact (mem_radical_iff (x := a * ⟨y, ihy.1⟩)).2 (Ideal.mul_mem_left _ a hy)

theorem radical_subset_radical {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ _root_.Desingularization.LogRegularModels.radical R Y) : _root_.Desingularization.LogRegularModels.radical R X ⊆ _root_.Desingularization.LogRegularModels.radical R Y := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨-, m, hm⟩ := spanIn_subset_radical h hn
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

theorem radical_eq_of_subset {R : Subalgebra k K} {X Y : Set K} (h1 : X ⊆ _root_.Desingularization.LogRegularModels.radical R Y) (h2 : Y ⊆ _root_.Desingularization.LogRegularModels.radical R X) :
    _root_.Desingularization.LogRegularModels.radical R X = _root_.Desingularization.LogRegularModels.radical R Y := by
  exact Set.Subset.antisymm (radical_subset_radical h1) (radical_subset_radical h2)

end Desingularization.WeakFactorization.RadicalsAndLocalization
