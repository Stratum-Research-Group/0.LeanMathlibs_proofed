import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanOfSet
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitFace
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_generator_not_mem_sub_mem_of_not_mem {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Sg : Finset (Fin r → ℤ)}
    (hSg : AddSubmonoid.closure (Sg : Set (Fin r → ℤ)) = Q) (F : AddSubmonoid (Fin r → ℤ)) :
    ∀ q ∈ Q, q ∉ F → ∃ g ∈ Sg, g ∉ F ∧ q - g ∈ Q := by
  intro q hq hqF
  have key : ∀ x ∈ AddSubmonoid.closure (Sg : Set (Fin r → ℤ)), x ∈ F ∨ ∃ g ∈ Sg, g ∉ F ∧ x - g ∈ Q := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      by_cases h : x ∈ F
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, h, by rw [sub_self]; exact Q.zero_mem⟩
    | zero => exact Or.inl F.zero_mem
    | add x y hx hy ihx ihy =>
      rw [hSg] at hx hy
      rcases ihx with h1 | ⟨g, hg, hgF, hxg⟩
      · rcases ihy with h2 | ⟨g, hg, hgF, hyg⟩
        · exact Or.inl (F.add_mem h1 h2)
        · exact Or.inr ⟨g, hg, hgF, by rw [show x + y - g = x + (y - g) by abel]; exact Q.add_mem hx hyg⟩
      · exact Or.inr ⟨g, hg, hgF, by rw [show x + y - g = (x - g) + y by abel]; exact Q.add_mem hxg hy⟩
  rw [← hSg] at hq
  rcases key q hq with h | h
  · exact absurd h hqF
  · exact h

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {a y : K} (ha : a ∈ R) (hy : y ∈ spanIn R S) :
    a * y ∈ spanIn R S := by
  have h := (Submodule.span R S).smul_mem (⟨a, ha⟩ : R) hy
  rwa [Subalgebra.smul_def] at h

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) :
    x + y ∈ spanIn R S := (Submodule.span R S).add_mem hx hy

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) : x ∈ spanIn R S := Submodule.subset_span hx

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem spanIn_subset_spanIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : spanIn R S ⊆ spanIn ξ S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact mem_spanIn_of_mem hy
  | zero => exact (Submodule.span ξ S).zero_mem
  | add y y' _ _ hy hy' => exact add_mem_spanIn hy hy'
  | smul a y _ hy => rw [Subalgebra.smul_def]; exact mul_mem_spanIn (h a.2) hy

theorem spanIn_subset_of_subset_subalgebra {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y y' _ _ hy hy' => exact R.add_mem hy hy'
  | smul a y _ hy => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hy

theorem mem_ideal_span_iff_mem_spanIn {R : Subalgebra k K} {S : Set R} (x : R) :
    x ∈ Ideal.span S ↔ (x : K) ∈ spanIn R (Subtype.val '' S) := by
  have hmap : (Submodule.span R (Subtype.val '' S) : Submodule R K) =
      Submodule.map (Algebra.linearMap R K) (Submodule.span R S) := by
    rw [Submodule.map_span]; rfl
  show x ∈ Submodule.span R S ↔ _
  unfold spanIn
  rw [SetLike.mem_coe, hmap, Submodule.mem_map]
  constructor
  · intro h; exact ⟨x, h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]

def contractSpanIdeal (B R : Subalgebra k K) (hBR : B ≤ R) (S : Set K) : Ideal B where
  carrier := {b | (b : K) ∈ spanIn R S}
  add_mem' := fun ha hb => add_mem_spanIn ha hb
  zero_mem' := (Submodule.span R S).zero_mem
  smul_mem' := fun c x h => by
    show ((c : K) * (x : K)) ∈ spanIn R S
    exact mul_mem_spanIn (hBR c.2) h

theorem isPrime_of_spanIn_isPrime {B R : Subalgebra k K} (hBR : B ≤ R) {S : Set K} (h1 : (1 : K) ∉ spanIn R S)
    (hp : ∀ f ∈ R, ∀ g ∈ R, f * g ∈ spanIn R S → f ∈ spanIn R S ∨ g ∈ spanIn R S) :
    (contractSpanIdeal B R hBR S).IsPrime := by
  refine ⟨fun htop => h1 ?_, fun {a b} hab => hp a (hBR a.2) b (hBR b.2) hab⟩
  have : (1 : B) ∈ contractSpanIdeal B R hBR S := by rw [htop]; trivial
  exact this

def unitFace (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) : AddSubmonoid (Fin r → ℤ) where
  carrier := {q | q ∈ Q ∧ IsUnitIn R (unitMonomial e q)}
  zero_mem' := ⟨Q.zero_mem, by rw [ToricChart.ConvexFaceDuality.unitMonomial_zero]; exact ToricChart.ConvexFaceDuality.isUnitIn_one R⟩
  add_mem' := fun {a b} ha hb => ⟨Q.add_mem ha.1 hb.1, by
    rw [ToricChart.ConvexFaceDuality.unitMonomial_add, ToricChart.ConvexFaceDuality.isUnitIn_mul_iff (hQR a ha.1) (hQR b hb.1)]; exact ⟨ha.2, hb.2⟩⟩

theorem mem_unitFace_of_add_mem (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ unitFace R e Q hQR → a ∈ unitFace R e Q hQR := by
  intro a ha b hb h
  have h2 := h.2
  rw [ToricChart.ConvexFaceDuality.unitMonomial_add, ToricChart.ConvexFaceDuality.isUnitIn_mul_iff (hQR a ha) (hQR b hb)] at h2
  exact ⟨ha, h2.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialHullFaces
