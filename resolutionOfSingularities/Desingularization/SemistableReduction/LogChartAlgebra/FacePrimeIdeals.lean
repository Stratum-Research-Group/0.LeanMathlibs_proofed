import Desingularization.SemistableReduction.LogChartAlgebra.FaceProjectionOfMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}
variable {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
variable (hL : LinearIndependent k (monomialFamily e Q y W)) {F : AddSubmonoid (Fin r → ℤ)}
  (hFQ : F ≤ Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F)

noncomputable def faceProjectionRingHom : monomialSubalgebra (k := k) e Q y W →+* K where
  toFun x := faceProjection hL F x
  map_one' := by
    show faceProjection hL F 1 = 1
    rw [← monomialFamily_zero e Q y W, faceProjection_monomialFamily_of_mem hL F 0 (by simp)]
  map_mul' x z := faceProjection_mul hL hFQ hface (mem_span_monomialFamily_of_mem k e Q y W x.2) (mem_span_monomialFamily_of_mem k e Q y W z.2)
  map_zero' := faceProjection_zero hL F
  map_add' x z := faceProjection_add hL F (mem_span_monomialFamily_of_mem k e Q y W x.2) (mem_span_monomialFamily_of_mem k e Q y W z.2)

variable (k) (e) (Q) (y) (W) (F) in
def nonFaceMonomials : Set (monomialSubalgebra (k := k) e Q y W) := {x | ∃ a ∈ Q, a ∉ F ∧ (x : K) = laurentMonomial e a}

theorem sub_faceProjection_mem_map_span_nonFaceMonomials {z : K} (hz : z ∈ Submodule.span k (Set.range (monomialFamily e Q y W))) :
    z - faceProjection hL F z ∈ ((Ideal.span (nonFaceMonomials k e Q y W F)).restrictScalars k).map
      (monomialSubalgebra (k := k) e Q y W).val.toLinearMap := by
  induction hz using Submodule.span_induction with
  | mem z hm =>
    obtain ⟨t, rfl⟩ := hm
    by_cases ht : (t.1 : Fin r → ℤ) ∈ F
    · rw [faceProjection_monomialFamily_of_mem hL F t ht, sub_self]; exact zero_mem _
    · rw [faceProjection_monomialFamily_of_not_mem hL F t ht, sub_zero]
      refine Submodule.mem_map.2 ⟨⟨laurentMonomial e t.1, laurentMonomial_mem_monomialSubalgebra k e Q y W t.1.2⟩ * ⟨_, prod_pow_coord_mem_monomialSubalgebra k e Q y W t.2⟩,
        ?_, rfl⟩
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨t.1, t.1.2, ht, rfl⟩)
  | zero => rw [faceProjection_zero, sub_zero]; exact zero_mem _
  | add z w hz hw ihz ihw =>
    rw [faceProjection_add hL F hz hw]
    convert add_mem ihz ihw using 1; ring
  | smul a z hz ih =>
    rw [faceProjection_smul hL F a hz, ← smul_sub]; exact Submodule.smul_mem _ a ih

include hL hFQ hface in
theorem exists_isPrime_laurentMonomial_mem_iff_not_mem_face : ∃ pF : Ideal (monomialSubalgebra (k := k) e Q y W), pF.IsPrime ∧
    (∀ a (ha : a ∈ Q), (⟨laurentMonomial e a, laurentMonomial_mem_monomialSubalgebra k e Q y W ha⟩ : monomialSubalgebra (k := k) e Q y W) ∈ pF ↔ a ∉ F) ∧
    pF ≤ Ideal.span (nonFaceMonomials k e Q y W F) := by
  refine ⟨RingHom.ker (faceProjectionRingHom hL hFQ hface), RingHom.ker_isPrime _, fun a ha => ?_, fun x hx => ?_⟩
  · rw [RingHom.mem_ker]
    have h := faceProjection_monomialFamily_eq_or hL F (⟨a, ha⟩, 0)
    have h1 : monomialFamily e Q y W (⟨a, ha⟩, 0) = laurentMonomial e a := by simp [monomialFamily]
    rw [h1] at h
    show faceProjection hL F (laurentMonomial e a) = 0 ↔ a ∉ F
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h3]; exact ⟨fun h => absurd h (laurentMonomial_ne_zero e a), fun h => absurd h2 h⟩
    · rw [h3]; exact ⟨fun _ => h2, fun _ => rfl⟩
  · have h0 : faceProjection hL F (x : K) = 0 := hx
    have h := sub_faceProjection_mem_map_span_nonFaceMonomials hL (F := F) (mem_span_monomialFamily_of_mem k e Q y W x.2)
    rw [h0, sub_zero] at h
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 h
    have : z = x := Subtype.ext hzx
    subst this; exact hz
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection
