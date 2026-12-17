import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.AffineSubstitution
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {k K Kb : Type u} [Field k] [Field K] [Algebra k K] [Field Kb] [Algebra k Kb] {N : ℕ}

def IsFractionWithUnitDenom (PA L : Subalgebra k K) (x : K) : Prop := ∃ u ∈ PA, u ≠ 0 ∧ u⁻¹ ∈ L ∧ u * x ∈ PA

theorem isFractionWithUnitDenom_of_mem {PA L : Subalgebra k K} {x : K} (hx : x ∈ PA) : IsFractionWithUnitDenom PA L x :=
  ⟨1, PA.one_mem, one_ne_zero, by rw [inv_one]; exact L.one_mem, by rw [one_mul]; exact hx⟩

theorem isFractionWithUnitDenom_add {PA L : Subalgebra k K} {x y : K} (hx : IsFractionWithUnitDenom PA L x) (hy : IsFractionWithUnitDenom PA L y) :
    IsFractionWithUnitDenom PA L (x + y) := by
  obtain ⟨u, hu, hu0, hui, hux⟩ := hx
  obtain ⟨w, hw, hw0, hwi, hwy⟩ := hy
  refine ⟨u * w, PA.mul_mem hu hw, mul_ne_zero hu0 hw0, by rw [mul_inv]; exact L.mul_mem hui hwi, ?_⟩
  have e : u * w * (x + y) = w * (u * x) + u * (w * y) := by ring
  rw [e]
  exact PA.add_mem (PA.mul_mem hw hux) (PA.mul_mem hu hwy)

theorem isFractionWithUnitDenom_mul {PA L : Subalgebra k K} {x y : K} (hx : IsFractionWithUnitDenom PA L x) (hy : IsFractionWithUnitDenom PA L y) :
    IsFractionWithUnitDenom PA L (x * y) := by
  obtain ⟨u, hu, hu0, hui, hux⟩ := hx
  obtain ⟨w, hw, hw0, hwi, hwy⟩ := hy
  refine ⟨u * w, PA.mul_mem hu hw, mul_ne_zero hu0 hw0, by rw [mul_inv]; exact L.mul_mem hui hwi, ?_⟩
  have e : u * w * (x * y) = (u * x) * (w * y) := by ring
  rw [e]
  exact PA.mul_mem hux hwy

theorem isFractionWithUnitDenom_of_mem_localizationAt (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (h : K)
    (hh : h ∈ Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β)) (P : Ideal (productChart ι β A h)) :
    ∀ x ∈ localizationAt (productChart ι β A h) P,
      IsFractionWithUnitDenom (Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β)) (localizationAt (productChart ι β A h) P) x := by
  have hBL : ∀ x ∈ productChart ι β A h, x ∈ localizationAt (productChart ι β A h) P :=
    fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hB : ∀ x ∈ productChart ι β A h,
      IsFractionWithUnitDenom (Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β)) (localizationAt (productChart ι β A h) P) x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact isFractionWithUnitDenom_of_mem (Algebra.subset_adjoin hx)
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        by_cases h0 : h = 0
        · have e0 : h⁻¹ = 0 := by rw [h0, inv_zero]
          rw [e0]
          exact isFractionWithUnitDenom_of_mem (Subalgebra.zero_mem _)
        · refine ⟨h, hh, h0, ?_, by rw [mul_inv_cancel₀ h0]; exact Subalgebra.one_mem _⟩
          exact hBL _ (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _)))
    | algebraMap r => exact isFractionWithUnitDenom_of_mem (Subalgebra.algebraMap_mem _ r)
    | add x y _ _ hx hy => exact isFractionWithUnitDenom_add hx hy
    | mul x y _ _ hx hy => exact isFractionWithUnitDenom_mul hx hy
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact hB x hx
    · obtain ⟨u, hu, hu0, hui, hub⟩ := hB b b.2
      have hb0 : (b : K) ≠ 0 := fun h0 => hb (by
        have : b = 0 := Subtype.ext h0
        rw [this]
        exact P.zero_mem)
      refine ⟨u * b, hub, mul_ne_zero hu0 hb0, ?_, ?_⟩
      · rw [mul_inv]
        exact Subalgebra.mul_mem _ hui (Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, hb, rfl⟩))
      · rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
        exact hu
  | algebraMap r => exact isFractionWithUnitDenom_of_mem (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => exact isFractionWithUnitDenom_add hx hy
  | mul x y _ _ hx hy => exact isFractionWithUnitDenom_mul hx hy

theorem exists_evalAt_eq_of_mem_adjoin (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) :
    ∀ y ∈ Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β), ∃ Q, evalAt ι β Q = y := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, _, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨MvPolynomial.C a, by simp [evalAt]⟩
    · exact ⟨MvPolynomial.X b, by simp [evalAt]⟩
  | algebraMap r => exact ⟨MvPolynomial.C (algebraMap k Kb r), by simp [evalAt]⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q1, h1⟩ := hx
    obtain ⟨Q2, h2⟩ := hy
    exact ⟨Q1 + Q2, by rw [map_add, h1, h2]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Q1, h1⟩ := hx
    obtain ⟨Q2, h2⟩ := hy
    exact ⟨Q1 * Q2, by rw [map_mul, h1, h2]⟩

theorem mul_inv_eq_one_and_inv_mem (R : Subalgebra k K) (G : Matrix (Fin N) (Fin N) K) (hG : ∀ b l, G b l ∈ R)
    (hd : IsUnitIn R G.det) :
    G * G⁻¹ = 1 ∧ ∀ l b, G⁻¹ l b ∈ R := by
  refine ⟨Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hd.2.1), fun l b => ?_⟩
  let G' : Matrix (Fin N) (Fin N) R := Matrix.of fun b l => ⟨G b l, hG b l⟩
  have e1 : (R.val.toRingHom).mapMatrix G' = G := by
    ext i j
    rfl
  have e2 := congrArg (fun M => M l b) (RingHom.map_adjugate R.val.toRingHom G')
  rw [e1] at e2
  have had : G.adjugate l b ∈ R := by
    rw [← e2]
    exact (G'.adjugate l b).2
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact R.mul_mem hd.2.2 had

theorem evalAt_mem_spanIn (R : Subalgebra k K) (ι : Kb →ₐ[k] K) (β : Fin N → K) (hβ : ∀ b, β b ∈ R) (S : Set K)
    (Q : MvPolynomial (Fin N) Kb) (hQ : ∀ d, ι (Q.coeff d) ∈ S) :
    evalAt ι β Q ∈ spanIn R (ι '' {x : Kb | ι x ∈ S}) := by
  unfold evalAt spanIn
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hm : (∏ i ∈ d.support, β i ^ d i) ∈ R :=
    Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hβ i) _
  have := Submodule.smul_mem (Submodule.span R (ι '' {x : Kb | ι x ∈ S})) (⟨_, hm⟩ : R)
    (Submodule.subset_span ⟨Q.coeff d, hQ d, rfl⟩)
  rw [mul_comm]
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction
