import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PrimitiveFacetWeight
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

variable {r : ℕ} {ι : Type} [Fintype ι]

noncomputable def intWeightAddHom (φ : ι → ((Fin r → ℤ) →+ ℤ)) (w : ι → ℚ)
    (hZ : ∀ a, ∃ z : ℤ, ∑ i, w i * (φ i a : ℚ) = z) : (Fin r → ℤ) →+ ℤ where
  toFun a := Classical.choose (hZ a)
  map_zero' := by
    show Classical.choose (hZ 0) = 0
    have h := Classical.choose_spec (hZ 0)
    have h0 : ∑ i, w i * (φ i 0 : ℚ) = 0 := by simp
    have h1 : ((Classical.choose (hZ 0) : ℤ) : ℚ) = 0 := h.symm.trans h0
    exact_mod_cast h1
  map_add' a b := by
    have h1 := Classical.choose_spec (hZ (a + b))
    have h2 := Classical.choose_spec (hZ a)
    have h3 := Classical.choose_spec (hZ b)
    have : ((Classical.choose (hZ (a + b)) : ℤ) : ℚ) = Classical.choose (hZ a) + Classical.choose (hZ b) := by
      rw [← h1, ← h2, ← h3]; simp [mul_add, Finset.sum_add_distrib]
    exact_mod_cast this

lemma intCast_intWeightAddHom_apply (φ : ι → ((Fin r → ℤ) →+ ℤ)) (w : ι → ℚ)
    (hZ : ∀ a, ∃ z : ℤ, ∑ i, w i * (φ i a : ℚ) = z) (a : Fin r → ℤ) :
    ((intWeightAddHom φ w hZ a : ℤ) : ℚ) = ∑ i, w i * (φ i a : ℚ) := (Classical.choose_spec (hZ a)).symm

lemma exists_primitive_divisor_of_pos (W : (Fin r → ℤ) →+ ℤ) (x : Fin r → ℤ) (hx : 0 < W x) :
    ∃ c : ℕ, 0 < c ∧ ∃ ψ₀ : (Fin r → ℤ) →+ ℤ, (∀ a, (c : ℤ) * ψ₀ a = W a) ∧ ∃ x₀, ψ₀ x₀ = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ y, W y = n := ⟨(W x).toNat, by omega, x, by omega⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨hc, y₀, hy₀⟩ := hcdef ▸ Nat.find_spec hex
  have hdvd : ∀ a, (c : ℤ) ∣ W a := by
    intro a
    have hmod := Int.emod_nonneg (W a) (by omega : (c : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (W a) (by omega : (0 : ℤ) < c)
    have hval : W (a - (W a / c) • y₀) = W a % c := by
      rw [map_sub, map_zsmul, hy₀, smul_eq_mul, Int.emod_def]; ring
    by_contra hnd
    have hpos : 0 < W a % c := lt_of_le_of_ne hmod (fun h => hnd (Int.dvd_of_emod_eq_zero h.symm))
    have hmin := Nat.find_min hex (m := (W a % c).toNat) (by rw [← hcdef]; omega)
    exact hmin ⟨by omega, _, by rw [hval]; omega⟩
  refine ⟨c, hc, AddMonoidHom.mk' (fun a => W a / c)
    (fun a b => by simp only [map_add]; exact Int.add_ediv_of_dvd_left (hdvd a)),
    fun a => Int.mul_ediv_cancel' (hdvd a), y₀, ?_⟩
  show W y₀ / c = 1
  rw [hy₀]; exact Int.ediv_self (by omega)

def truncationVertices (Q : AddSubmonoid (Fin r → ℤ)) (G : Finset (Fin r → ℤ)) (W : (Fin r → ℤ) →+ ℤ) (N : ℕ) :
    Set (Fin r → ℤ) :=
  ((fun l => ((N : ℤ) / W l) • l) '' {l | l ∈ G ∧ 0 < W l}) ∪
    {g | g ∈ Q ∧ (N : ℤ) ≤ W g ∧ ∃ f : (Fin r → ℤ) → ℕ, (∀ x, f x ≤ N) ∧ g = ∑ a ∈ G, f a • a}

lemma truncationVertices_finite (Q : AddSubmonoid (Fin r → ℤ)) (G : Finset (Fin r → ℤ)) (W : (Fin r → ℤ) →+ ℤ) (N : ℕ) :
    (truncationVertices Q G W N).Finite := by
  refine Set.Finite.union (Set.Finite.image _ (G.finite_toSet.subset fun l hl => hl.1)) ?_
  refine (Set.finite_range (fun h : G → Fin (N + 1) => ∑ a : G, ((h a : ℕ)) • (a : Fin r → ℤ))).subset ?_
  rintro g ⟨-, -, f, hf, rfl⟩
  refine ⟨fun a => ⟨f a, Nat.lt_succ_of_le (hf a)⟩, ?_⟩
  exact Finset.sum_coe_sort G (fun a => f a • a)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation
