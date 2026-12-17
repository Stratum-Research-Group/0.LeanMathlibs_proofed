import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SimpleAdjunctionBound
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem coeff_basis_le [DecidableEq Ω] (s : Finset Ω) (i : Ω) (hs1 : ∀ a ∈ s, w a ≤ 1)
    (hd : ∀ a ∈ s, a ≠ i → w (i - a) = 1) (j : ℕ) : w ((Lagrange.basis s id i).coeff j) ≤ 1 := by
  have hmem : Lagrange.basis s id i ∈ Polynomial.lifts w.integer.subtype := by
    unfold Lagrange.basis
    refine Subsemiring.prod_mem _ fun a ha => ?_
    obtain ⟨hne, has⟩ := Finset.mem_erase.1 ha
    unfold Lagrange.basisDivisor
    have e : C (id i - id a)⁻¹ * (X - C (id a)) = C (i - a)⁻¹ * X + C (-((i - a)⁻¹ * a)) := by
      simp only [id, C_neg, C_mul]; ring
    rw [e]
    have h1 : w (i - a)⁻¹ ≤ 1 := by rw [map_inv₀, hd a has hne, inv_one]
    have h2 : w (-((i - a)⁻¹ * a)) ≤ 1 := by
      rw [Valuation.map_neg, map_mul]; exact mul_le_one' h1 (hs1 a has)
    exact add_mem (mul_mem (C'_mem_lifts ⟨⟨_, h1⟩, rfl⟩) (X_mem_lifts _)) (C'_mem_lifts ⟨⟨_, h2⟩, rfl⟩)
  obtain ⟨q, hq⟩ := (lifts_iff_coeff_lifts _).1 hmem j
  rw [← hq]; exact q.2

theorem lagrange_interpolate_eq [IsAlgClosed Ω] (E : IntermediateField k Ω) (hE : HasIsomorphicValueGroup w E) (g : Ω)
    (hg : IsSeparable E g) (h1 : w g ≤ 1)
    (hd : ∀ a b : Ω, aeval a (minpoly E g) = 0 → aeval b (minpoly E g) = 0 → a ≠ b → w (a - b) = 1) :
    ∀ P : Polynomial E, P.natDegree < (minpoly E g).natDegree →
      ∀ j, w (P.coeff j : Ω) ≤ w (aeval g P) := by
  classical
  intro P hP j
  have hint : IsIntegral E g := hg.isIntegral
  set d := (minpoly E g).natDegree
  set f := (minpoly E g).map (algebraMap E Ω) with hf
  set s := f.roots.toFinset
  have hsepf : f.Separable := Polynomial.Separable.map hg
  have hnodup : f.roots.Nodup := nodup_roots hsepf
  have hcard : s.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hf,
      natDegree_map]
  have hroot : ∀ i ∈ s, aeval i (minpoly E g) = 0 := fun i hi => by
    have := (Multiset.mem_toFinset.1 hi)
    rw [mem_roots (Polynomial.map_monic_ne_zero (minpoly.monic hint)), IsRoot, eval_map] at this
    rwa [aeval_def]
  rcases lt_or_ge j d with hj | hj
  · set P' := P.map (algebraMap E Ω)
    have hdeg : P'.degree < s.card := by
      rw [hcard]
      refine lt_of_le_of_lt (degree_map_le) ?_
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast hP)
    have hI := Lagrange.eq_interpolate (v := id) (s := s) (f := P') (Set.injOn_id _) hdeg
    have hc : (P.coeff j : Ω) = P'.coeff j := by simp [P', coeff_map]
    rw [hc, hI, Lagrange.interpolate_apply, finsetSum_coeff]
    apply Valuation.map_sum_le
    intro i hi
    rw [coeff_C_mul, map_mul]
    have hev : P'.eval (id i) = aeval i P := by simp [P', eval_map, aeval_def]
    rw [hev, valuation_conj_eq E hE hint P (hroot i hi)]
    exact mul_le_of_le_one_right zero_le (coeff_basis_le s i
      (fun a ha => by rw [hE g a hint (hroot a ha)]; exact h1)
      (fun a ha hne => hd i a (hroot i hi) (hroot a ha) hne.symm) j)
  · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_le hj)]; simp

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
