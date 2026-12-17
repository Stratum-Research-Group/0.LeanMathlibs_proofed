import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CoactionTwistRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GradedRingOfHomogeneous
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GradedPiece (gradedPiece gradedRingOfIsHomogeneous)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (Q : Ideal A) : A ≤ localizationAt A Q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

@[instance_reducible]
noncomputable def algebraLocalizationAt (A : Subalgebra k K) (Q : Ideal A) : Algebra A (localizationAt A Q) :=
  (Subalgebra.inclusion (le_localizationAt A Q)).toRingHom.toAlgebra

attribute [local instance] algebraLocalizationAt

theorem coe_algebraMap_localizationAt (A : Subalgebra k K) (Q : Ideal A) (a : A) :
    ((algebraMap A (localizationAt A Q) a : localizationAt A Q) : K) = a := rfl

theorem isLocalization_localizationAt (A : Subalgebra k K) (Q : Ideal A) [hQ : Q.IsPrime] :
    IsLocalization Q.primeCompl (localizationAt A Q) := by
  have ne0 : ∀ b : A, b ∉ Q → (b : K) ≠ 0 := fun b hb h =>
    hb (by rw [show b = 0 from Subtype.ext h]; exact Q.zero_mem)
  have one : (1 : A) ∉ Q := (Ideal.ne_top_iff_one Q).1 hQ.ne_top
  refine ⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩
  · have hinv : ((y : A) : K)⁻¹ ∈ localizationAt A Q := Algebra.subset_adjoin (Or.inr ⟨y, y.2, rfl⟩)
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ (ne0 _ y.2)))
  · have key : ∀ x (hx : x ∈ localizationAt A Q), ∃ a b : A, b ∉ Q ∧ x * b = a := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | ⟨b, hb, rfl⟩
        · exact ⟨⟨x, hx⟩, 1, one, by simp⟩
        · exact ⟨1, b, hb, by simp [inv_mul_cancel₀ (ne0 b hb)]⟩
      | algebraMap r => exact ⟨algebraMap k A r, 1, one, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, b, hb, e⟩ := hx
        obtain ⟨c, d, hd, e'⟩ := hy
        refine ⟨a * d + c * b, b * d, fun h => (hQ.mem_or_mem h).elim hb hd, ?_⟩
        push_cast; rw [← e, ← e']; ring
      | mul x y _ _ hx hy =>
        obtain ⟨a, b, hb, e⟩ := hx
        obtain ⟨c, d, hd, e'⟩ := hy
        refine ⟨a * c, b * d, fun h => (hQ.mem_or_mem h).elim hb hd, ?_⟩
        push_cast; rw [← e, ← e']; ring
    obtain ⟨a, b, hb, e⟩ := key z z.2
    exact ⟨(a, ⟨b, hb⟩), Subtype.ext e⟩
  · have : (a : K) = b := congrArg (fun x : localizationAt A Q => (x : K)) e
    simp [Subtype.ext this]

end

@[reducible] noncomputable def decidableEqLex (n : ℕ) : DecidableEq (Lex (Fin n → ℤ)) := LinearOrder.toDecidableEq

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ} (G : TorusGrading k K n) {B : Subalgebra k K}

theorem isHomogeneous_of_sum_mem [DecidableEq (Lex (Fin n → ℤ))] [GradedRing (gradedPiece G B)] (q0 : Ideal B)
    (hsum : ∀ (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → B), (∀ l ∈ s, (c l : K) ∈ G.pc l) →
      ∑ l ∈ s, c l ∈ q0 → ∀ l ∈ s, c l ∈ q0) : q0.IsHomogeneous (gradedPiece G B) := by
  classical
  intro l a ha
  set s := (decompose (gradedPiece G B) a).support
  have hsum' : ∑ m ∈ s.image ofLex, (decompose (gradedPiece G B) a (toLex m) : B) = a := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    exact DirectSum.sum_support_decompose (gradedPiece G B) a
  by_cases hl : l ∈ s
  · have := hsum (s.image ofLex) (fun m => (decompose (gradedPiece G B) a (toLex m) : B))
      (fun m _ => (decompose (gradedPiece G B) a (toLex m)).2) (hsum'.symm ▸ ha) (ofLex l) (Finset.mem_image_of_mem _ hl)
    simpa using this
  · rw [DFinsupp.notMem_support_iff.1 hl]; exact q0.zero_mem

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction
