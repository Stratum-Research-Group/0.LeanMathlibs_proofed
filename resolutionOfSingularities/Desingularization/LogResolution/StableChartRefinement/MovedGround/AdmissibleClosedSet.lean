import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
open MvPolynomial Filter Topology
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall.PushedHenselization.ClosedSubsets

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]

theorem apply_mem_of_isClosed_of_isAdmissible {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A} {f : (A →+* Ω) → Ω}
    {a₀ : A} (hf : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.IsPresentedFunctionWithResidue κ I f a₀) (E : Subfield Ω) (hE : IsClosed (E : Set Ω)) (π : A →+* Ω)
    (hπ : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsAdmissible I π) (hπE : ∀ z, π z ∈ E) : f π ∈ E := by
  haveI : CompleteSpace E := hE.completeSpace_coe
  haveI : IsUltrametricDist E := ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : Ω) y z⟩
  obtain ⟨P, z, -, hfz⟩ := hf
  let π' : A →+* E := π.codRestrict E hπE
  have hcoe : ∀ a, ((π' a : E) : Ω) = π a := fun _ => rfl
  have hπ' : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsAdmissible I π' :=
    ⟨fun a => by simpa [hcoe] using hπ.1 a, fun a ha => by simpa [hcoe] using hπ.2 a ha⟩
  obtain ⟨y', hy', -⟩ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π' hπ'
  have hnear : ∀ a, ‖(y' a : Ω) - π (P.y₀ a)‖ < 1 := fun a => by
    have h := hy'.2 a
    rw [← hcoe]
    exact h
  have hyarg : ∀ l i, ‖(y' (P.arg l i) : Ω)‖₊ < 1 := fun l i => by
    have h1 := hnear (P.arg l i)
    have h2 : ‖π (P.y₀ (P.arg l i))‖ < 1 := hπ.2 _ (P.harg l i)
    have h3 := IsUltrametricDist.norm_add_le_max ((y' (P.arg l i) : Ω) - π (P.y₀ (P.arg l i)))
      (π (P.y₀ (P.arg l i)))
    rw [sub_add_cancel] at h3
    have : ‖(y' (P.arg l i) : Ω)‖ < 1 := lt_of_le_of_lt h3 (max_lt h1 h2)
    exact_mod_cast this
  have hphi : ∀ l, P.seriesValue π (fun a => (y' a : Ω)) l = ((P.seriesValue π' y' l : E) : Ω) := by
    intro l
    let θn : ℝ≥0 := Finset.univ.sup fun i => ‖(y' (P.arg l i) : Ω)‖₊
    have hθ1 : θn < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hyarg l i
    have hθi : ∀ i, ‖y' (P.arg l i)‖ ≤ (θn : ℝ) := fun i => by
      have : ‖(y' (P.arg l i) : Ω)‖₊ ≤ θn :=
        Finset.le_sup (f := fun i => ‖(y' (P.arg l i) : Ω)‖₊) (Finset.mem_univ i)
      show ‖(y' (P.arg l i) : Ω)‖ ≤ (θn : ℝ)
      exact_mod_cast this
    have hs : Summable fun d : Fin (P.n l) →₀ ℕ =>
        π' (algebraMap κ A (P.φ l d)) * ∏ i, y' (P.arg l i) ^ d i :=
      Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds.summable_mul_prod_pow_of_norm_le θn.2 (by exact_mod_cast hθ1) _ (fun d => hπ'.1 _) _ hθi
    have key := (hs.hasSum.map E.subtype continuous_subtype_val).tsum_eq
    unfold Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ImplicitPresentation.seriesValue
    refine Eq.trans ?_ key
    congr 1
    funext d
    simp only [Function.comp_apply, map_mul, map_prod, map_pow]
    rfl
  have hv : Sum.elim (fun a => (y' a : Ω)) (P.seriesValue π fun a => (y' a : Ω)) =
      E.subtype ∘ Sum.elim y' (P.seriesValue π' y') := by
    funext v
    cases v with
    | inl a => rfl
    | inr l => exact hphi l
  have hπc : (E.subtype : E →+* Ω).comp π' = π := by ext; rfl
  have hsol : P.IsSolutionAt π (fun a => (y' a : Ω)) := by
    refine ⟨fun j => ?_, hnear⟩
    rw [hv, ← hπc, ← eval₂_comp_left, hy'.1 j, map_zero]
  rw [hfz π hπ _ hsol, hv, ← hπc, ← eval₂_comp_left]
  exact (eval₂ π' (Sum.elim y' (P.seriesValue π' y')) z).2

end Desingularization.LogResolution.PushedBall.PushedHenselization.ClosedSubsets
