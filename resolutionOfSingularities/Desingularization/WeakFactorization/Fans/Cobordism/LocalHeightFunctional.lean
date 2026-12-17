import Desingularization.WeakFactorization.Fans.Cobordism.LexHeight
import Desingularization.WeakFactorization.Fans.Cobordism.Vertices
import Desingularization.WeakFactorization.Fans.Cobordism.LinearIndependence
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

noncomputable def projectionAbove (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (B : Module.Basis (Fin m) ℚ (Fin m → ℚ))
    (σ₀ : Finset (Fin m → ℤ)) (p : Fin m → ℤ) : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
  ∑ i ∈ Finset.univ.filter (fun i => b i ∈ lexAbove σ₀ p), (B.coord i).smulRight (B i)

theorem projectionAbove_apply (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (B : Module.Basis (Fin m) ℚ (Fin m → ℚ))
    (σ₀ : Finset (Fin m → ℤ)) (p : Fin m → ℤ) (x : Fin m → ℚ) :
    projectionAbove b B σ₀ p x = ∑ i ∈ Finset.univ.filter (fun i => b i ∈ lexAbove σ₀ p), B.repr x i • B i := by
  simp only [projectionAbove, LinearMap.sum_apply, LinearMap.smulRight_apply,
    Module.Basis.coord_apply]

theorem projectionAbove_basis (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (B : Module.Basis (Fin m) ℚ (Fin m → ℚ))
    (hB : ∀ i, B i = toRatVec (b i)) (hB' : ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ))
    (σ₀ : Finset (Fin m → ℤ)) (p : Fin m → ℤ) (j : Fin m) :
    projectionAbove b B σ₀ p (toRatVec (b j)) = if b j ∈ lexAbove σ₀ p then toRatVec (b j) else 0 := by
  rw [← hB j, projectionAbove_apply]
  simp only [Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def indicesBelow (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (σ₀ : Finset (Fin m → ℤ)) (p : Fin m → ℤ) :
    Finset (Fin m) := Finset.univ.filter (fun i => b i ∈ σ₀ ∧ toLex (b i) < toLex p)

private theorem repr_cone (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (B : Module.Basis (Fin m) ℚ (Fin m → ℚ))
    (hB' : ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ)) {σ₀ : Finset (Fin m → ℤ)} {c : (Fin m → ℤ) → ℚ}
    {x : Fin m → ℚ} (hxeq : x = ∑ v ∈ σ₀, c v • fun i => ((v i : ℤ) : ℚ)) (k : Fin m) :
    B.repr x k = ∑ v ∈ σ₀, c v * (b.repr v k : ℚ) := by
  subst hxeq
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  exact hB' v k

theorem repr_eq_zero_of_not_mem_lexAbove (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (B : Module.Basis (Fin m) ℚ (Fin m → ℚ))
    (hB : ∀ i, B i = toRatVec (b i)) (hB' : ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ))
    {σ₀ : Finset (Fin m → ℤ)} (hb : (σ₀ : Set (Fin m → ℤ)) ⊆ Set.range b) {p : Fin m → ℤ}
    {x : Fin m → ℚ} (hx : x ∈ rationalCone σ₀) (hz : ∀ i ∈ indicesBelow b σ₀ p, B.repr x i = 0) (i : Fin m)
    (hi : b i ∉ lexAbove σ₀ p) : B.repr x i = 0 := by
  obtain ⟨c, hc, hxeq⟩ := hx
  by_cases hmem : b i ∈ σ₀
  · apply hz
    simp only [indicesBelow, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hmem, ?_⟩
    have : ¬ toLex p ≤ toLex (b i) := by
      intro h; exact hi (by simp only [lexAbove, Finset.mem_filter]; exact ⟨hmem, h⟩)
    exact lt_of_not_ge this
  · rw [repr_cone b B hB' hxeq i]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨k, rfl⟩ := hb hv
    have hki : k ≠ i := by rintro rfl; exact hmem hv
    simp [Module.Basis.repr_self, hki]

theorem projectionAbove_eq_self_of_repr_eq_zero (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (B : Module.Basis (Fin m) ℚ (Fin m → ℚ))
    (hB : ∀ i, B i = toRatVec (b i)) (hB' : ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ))
    {σ₀ : Finset (Fin m → ℤ)} (hb : (σ₀ : Set (Fin m → ℤ)) ⊆ Set.range b) {p : Fin m → ℤ}
    {x : Fin m → ℚ} (hx : x ∈ rationalCone σ₀) (hz : ∀ i ∈ indicesBelow b σ₀ p, B.repr x i = 0) :
    projectionAbove b B σ₀ p x = x ∧ x ∈ rationalCone (lexAbove σ₀ p) := by
  refine ⟨?_, ?_⟩
  · rw [projectionAbove_apply]
    conv_rhs => rw [← B.sum_repr x]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rfl
    · rw [repr_eq_zero_of_not_mem_lexAbove b B hB hB' hb hx hz i h, zero_smul]
  · obtain ⟨c, hc, hxeq⟩ := hx
    refine ⟨c, hc, ?_⟩
    rw [hxeq]
    show _ = ∑ v ∈ σ₀.filter (fun v => toLex p ≤ toLex v), c v • fun i => ((v i : ℤ) : ℚ)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    split_ifs with h
    · rfl
    · obtain ⟨k, rfl⟩ := hb hv
      have hk : k ∈ indicesBelow b σ₀ p := by
        simp only [indicesBelow, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hv, lt_of_not_ge h⟩
      have h0 := hz k hk
      rw [repr_cone b B hB' hxeq k, Finset.sum_eq_single_of_mem (b k) hv] at h0
      · simp only [Module.Basis.repr_self, Finsupp.single_eq_same, Int.cast_one, mul_one] at h0
        rw [h0, zero_smul]
      · intro w hw hwk
        obtain ⟨j, rfl⟩ := hb hw
        have hjk : j ≠ k := by rintro rfl; exact hwk rfl
        simp [Module.Basis.repr_self, hjk]

noncomputable def localHeightFunctional (Δ₀ : RegularFan m) (D : ℚ) (b : Module.Basis (Fin m) ℤ (Fin m → ℤ))
    (B : Module.Basis (Fin m) ℚ (Fin m → ℚ)) (σ₀ : Finset (Fin m → ℤ)) (p : Fin m → ℤ)
    (G : (Fin m → ℚ) →ₗ[ℚ] ℚ) : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ :=
  (∑ i ∈ indicesBelow b σ₀ p, lexHeight Δ₀ D (lowerVertex (b i)) • ((B.coord i).comp projRatLinearMap)) +
    (lexHeight Δ₀ D (lowerVertex p) / G (toRatVec p)) • (G.comp ((projectionAbove b B σ₀ p).comp projRatLinearMap) - heightCoordLinearMap)

theorem localHeightFunctional_apply (Δ₀ : RegularFan m) (D : ℚ) (b : Module.Basis (Fin m) ℤ (Fin m → ℤ))
    (B : Module.Basis (Fin m) ℚ (Fin m → ℚ)) (σ₀ : Finset (Fin m → ℤ)) (p : Fin m → ℤ)
    (G : (Fin m → ℚ) →ₗ[ℚ] ℚ) (x : Fin (m + 1) → ℚ) :
    localHeightFunctional Δ₀ D b B σ₀ p G x = ∑ i ∈ indicesBelow b σ₀ p, lexHeight Δ₀ D (lowerVertex (b i)) * B.repr (projRat x) i +
      (lexHeight Δ₀ D (lowerVertex p) / G (toRatVec p)) * (G (projectionAbove b B σ₀ p (projRat x)) - heightCoord x) := by
  have h1 : ∀ y : Fin (m + 1) → ℚ, projRatLinearMap y = projRat y := fun _ => rfl
  have h2 : ∀ y : Fin (m + 1) → ℚ, heightCoordLinearMap y = heightCoord y := fun _ => rfl
  simp only [localHeightFunctional, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, Module.Basis.coord_apply,
    smul_eq_mul, h1, h2]

end Desingularization.WeakFactorization.Fans.Cobordism
