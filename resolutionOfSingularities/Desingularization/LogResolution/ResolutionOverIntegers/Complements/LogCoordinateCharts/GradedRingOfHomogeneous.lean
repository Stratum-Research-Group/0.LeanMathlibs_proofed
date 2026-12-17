import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousAwaySubsetAndNormality
import Mathlib.RingTheory.GradedAlgebra.Radical
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GradedPiece
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] {n : ℕ}

def gradedPiece (G : TorusGrading k L n) (B : Subalgebra k L) (l : Lex (Fin n → ℤ)) : Submodule k B :=
  (G.pc (ofLex l)).comap B.val.toLinearMap

theorem mem_gradedPiece {G : TorusGrading k L n} {B : Subalgebra k L} {l : Lex (Fin n → ℤ)} {x : B} :
    x ∈ gradedPiece G B l ↔ (x : L) ∈ G.pc (ofLex l) := Iff.rfl

instance instGradedMonoidGradedPiece (G : TorusGrading k L n) (B : Subalgebra k L) : SetLike.GradedMonoid (gradedPiece G B) where
  one_mem := by
    rw [mem_gradedPiece]
    simpa using G.one
  mul_mem := fun i j x y hx hy => by
    rw [mem_gradedPiece] at hx hy ⊢
    simpa using G.mul _ _ _ _ hx hy

theorem iSupIndep_gradedPiece (G : TorusGrading k L n) (B : Subalgebra k L) : iSupIndep (gradedPiece G B) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : ⨆ (j) (_ : j ≠ i), gradedPiece G B j ≤
      (⨆ (j) (_ : j ≠ ofLex i), G.pc j).comap B.val.toLinearMap := by
    refine iSup₂_le fun j hj => Submodule.comap_mono ?_
    exact le_iSup₂ (f := fun j (_ : j ≠ ofLex i) => G.pc j) (ofLex j)
      (fun h => hj (by simpa using congrArg toLex h))
  have h2 := Submodule.disjoint_def.1 (G.indep (ofLex i)) _ hx (h1 hx')
  exact Subtype.ext (by simpa using h2)

theorem iSup_gradedPiece_eq_top (G : TorusGrading k L n) {B : Subalgebra k L} (hB : G.IsHomogeneous B) : ⨆ l, gradedPiece G B l = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (hB (show (x : L) ∈ Subalgebra.toSubmodule B from x.2))
  have hcB : ∀ l, c l ∈ B := fun l => (Submodule.mem_inf.1 (hc l)).2
  have e : x = ∑ l ∈ c.support, (⟨c l, hcB l⟩ : B) :=
    Subtype.ext (by rw [← hsum, Finsupp.sum]; simp)
  rw [e]
  exact Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem (toLex l)
    (mem_gradedPiece.2 (Submodule.mem_inf.1 (hc l)).1)

theorem isInternal_gradedPiece [DecidableEq (Lex (Fin n → ℤ))] (G : TorusGrading k L n) {B : Subalgebra k L} (hB : G.IsHomogeneous B) : DirectSum.IsInternal (gradedPiece G B) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨iSupIndep_gradedPiece G B, iSup_gradedPiece_eq_top G hB⟩

@[instance_reducible]
noncomputable def gradedRingOfIsHomogeneous [DecidableEq (Lex (Fin n → ℤ))] (G : TorusGrading k L n) {B : Subalgebra k L} (hB : G.IsHomogeneous B) : GradedRing (gradedPiece G B) :=
  { toGradedMonoid := instGradedMonoidGradedPiece G B, toDecomposition := (isInternal_gradedPiece G hB).chooseDecomposition }

theorem exists_homogeneous_prime_le (G : TorusGrading k L n) {B : Subalgebra k L} (hB : G.IsHomogeneous B) (q : Ideal B) (hq : q.IsPrime) :
    ∃ q0 : Ideal B, q0.IsPrime ∧ q0 ≤ q ∧ (∀ x : B, (∃ l, (x : L) ∈ G.pc l) → x ∈ q → x ∈ q0) ∧
      ∀ (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → B), (∀ l ∈ s, (c l : L) ∈ G.pc l) →
        ∑ l ∈ s, c l ∈ q0 → ∀ l ∈ s, c l ∈ q0 := by
  letI : DecidableEq (Lex (Fin n → ℤ)) := LinearOrder.toDecidableEq
  letI : GradedRing (gradedPiece G B) := gradedRingOfIsHomogeneous G hB
  refine ⟨(q.homogeneousCore (gradedPiece G B)).toIdeal, hq.homogeneousCore, Ideal.toIdeal_homogeneousCore_le _ _, ?_, ?_⟩
  · rintro x ⟨l, hl⟩ hx
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨toLex l, mem_gradedPiece.2 hl⟩ hx
  · intro s c hc hs l hl
    have hh := (q.homogeneousCore (gradedPiece G B)).isHomogeneous (toLex l) hs
    have e : (DirectSum.decompose (gradedPiece G B) (∑ m ∈ s, c m) (toLex l) : B) = c l := by
      rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
      rw [Finset.sum_eq_single l]
      · exact DirectSum.decompose_of_mem_same _ (mem_gradedPiece.2 (hc l hl))
      · intro m hm hml
        exact DirectSum.decompose_of_mem_ne _ (mem_gradedPiece.2 (hc m hm))
          (fun h => hml h)
      · intro h; exact absurd hl h
    rw [e] at hh
    exact hh

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GradedPiece
