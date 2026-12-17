import Mathlib

open Polynomial

namespace Foliation.Curves.GaloisCharts

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem algEquiv_commute_of_map_primitiveRoot_eq [FiniteDimensional K L] (m : ℕ) (G : K) (g ζ : L) (hm : 0 < m) (hG : G ≠ 0)
    (hg : g ^ m = algebraMap K L G) (hζ : IsPrimitiveRoot ζ m)
    (hadj : IntermediateField.adjoin K {g, ζ} = ⊤)
    (σ τ : L ≃ₐ[K] L) (hσ : σ ζ = ζ) (hτ : τ ζ = ζ) : σ * τ = τ * σ := by
  have : NeZero m := ⟨hm.ne'⟩
  have hg0 : g ≠ 0 := by
    intro h; apply hG
    rw [h, zero_pow hm.ne'] at hg
    exact (algebraMap K L).injective (by rw [← hg, _root_.map_zero])
  have root : ∀ ρ : L ≃ₐ[K] L, ∃ i : ℕ, ρ g = ζ ^ i * g := by
    intro ρ
    have h1 : (ρ g / g) ^ m = 1 := by
      rw [div_pow, ← _root_.map_pow, hg, AlgEquiv.commutes, ← hg, div_self (pow_ne_zero _ hg0)]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, by rw [hi, div_mul_cancel₀ _ hg0]⟩
  obtain ⟨i, hi⟩ := root σ
  obtain ⟨j, hj⟩ := root τ
  have hadj' : Algebra.adjoin K ({g, ζ} : Set L) = ⊤ := by
    have := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (F := K) (S := ({g, ζ} : Set L))
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
    rw [← this, hadj, IntermediateField.top_toSubalgebra]
  apply AlgEquiv.coe_toAlgHom_injective
  refine AlgHom.ext_of_adjoin_eq_top hadj' ?_
  intro x hx
  rcases hx with rfl | hx
  · simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, hi, hj, _root_.map_mul, _root_.map_pow, hσ, hτ]; ring
  · rw [Set.mem_singleton_iff] at hx; subst hx
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, hσ, hτ]

theorem exists_expansion_in_primitiveRoot_powers (k : Type*) [Field k] [CharZero k] [Algebra k K] [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] [IsGalois K L] (m : ℕ) (ζ : L) (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    (B : Subalgebra k L) (hζB : ζ ∈ B) (hB : ∀ σ : L ≃ₐ[K] L, ∀ b ∈ B, σ b ∈ B)
    (s : L) (hs : s ∈ B) (hfix : ∀ τ : L ≃ₐ[K] L, τ ζ = ζ → τ s = s) :
    ∃ t : ℕ → K, (∀ j, algebraMap K L (t j) ∈ B) ∧
      s = ∑ j ∈ Finset.range m, algebraMap K L (t j) * ζ ^ j := by
  classical
  letI := Fintype.ofFinite (L ≃ₐ[K] L)
  set z := ζ ^ (m - 1) with hzdef
  have hzζ : z * ζ = 1 := by rw [hzdef, ← pow_succ, Nat.sub_add_cancel hm, hζ.pow_eq_one]
  have hzm : z ^ m = 1 := by rw [hzdef, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  let T : ℕ → L := fun j => ∑ τ : L ≃ₐ[K] L, τ (s * z ^ j)
  have hTB : ∀ j, T j ∈ B := fun j =>
    Subalgebra.sum_mem _ (fun τ _ => hB τ _ (B.mul_mem hs (B.pow_mem (B.pow_mem hζB _) _)))
  have hTfix : ∀ j, ∀ σ : L ≃ₐ[K] L, σ (T j) = T j := by
    intro j σ
    simp only [T, _root_.map_sum, ← AlgEquiv.mul_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
  have hTK : ∀ j, ∃ a : K, algebraMap K L a = T j := fun j =>
    (IsGalois.mem_range_algebraMap_iff_fixed (T j)).mpr (hTfix j)
  choose a ha using hTK
  set N := (Finset.univ.filter (fun τ : L ≃ₐ[K] L => τ ζ = ζ)).card with hN
  have step : ∀ τ : L ≃ₐ[K] L, ∑ j ∈ Finset.range m, τ (s * z ^ j) * ζ ^ j =
      if τ ζ = ζ then (m : L) * s else 0 := by
    intro τ
    have e1 : ∀ j, τ (s * z ^ j) * ζ ^ j = τ s * (τ z * ζ) ^ j := by
      intro j; rw [_root_.map_mul, _root_.map_pow, mul_pow, mul_assoc]
    simp_rw [e1, ← Finset.mul_sum]
    split_ifs with h
    · have hz : τ z = z := by rw [hzdef, _root_.map_pow, h]
      rw [hz, hzζ, hfix τ h]; simp [mul_comm]
    · have hω : τ z * ζ ≠ 1 := by
        intro h1; apply h
        have h2 : τ ζ * τ z = 1 := by rw [← _root_.map_mul, mul_comm, hzζ, _root_.map_one]
        calc τ ζ = τ ζ * (τ z * ζ) := by rw [h1, mul_one]
          _ = (τ ζ * τ z) * ζ := by ring
          _ = ζ := by rw [h2, one_mul]
      have hωm : (τ z * ζ) ^ m = 1 := by
        rw [mul_pow, ← _root_.map_pow, hzm, _root_.map_one, hζ.pow_eq_one, one_mul]
      rw [geom_sum_eq hω, hωm, sub_self, zero_div, mul_zero]
  have hsum : ∑ j ∈ Finset.range m, T j * ζ ^ j = ((N * m : ℕ) : L) * s := by
    calc ∑ j ∈ Finset.range m, T j * ζ ^ j
        = ∑ τ : L ≃ₐ[K] L, ∑ j ∈ Finset.range m, τ (s * z ^ j) * ζ ^ j := by
          simp only [T, Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ τ : L ≃ₐ[K] L, if τ ζ = ζ then (m : L) * s else 0 :=
          Finset.sum_congr rfl (fun τ _ => step τ)
      _ = ((N * m : ℕ) : L) * s := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          push_cast; ring
  have hN0 : ((N * m : ℕ) : k) ≠ 0 := by
    have : 0 < N := Finset.card_pos.mpr ⟨1, by simp⟩
    exact_mod_cast (Nat.mul_pos this hm).ne'
  refine ⟨fun j => algebraMap k K (((N * m : ℕ) : k)⁻¹) * a j, ?_, ?_⟩
  · intro j
    rw [_root_.map_mul, ← IsScalarTower.algebraMap_apply, ha]
    exact B.mul_mem (B.algebraMap_mem _) (hTB j)
  · simp only [_root_.map_mul, ← IsScalarTower.algebraMap_apply, ha, mul_assoc, ← Finset.mul_sum, hsum]
    rw [← mul_assoc, show ((N * m : ℕ) : L) = algebraMap k L ((N * m : ℕ) : k) by simp, ← _root_.map_mul,
      inv_mul_cancel₀ hN0, _root_.map_one, one_mul]

theorem minpoly_primitiveRoot_coeff_mem (k : Type*) [Field k] [Algebra k K] [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] [IsGalois K L] (m : ℕ) (ζ : L) (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    (B : Subalgebra k L) (hζB : ζ ∈ B) (n : ℕ) :
    algebraMap K L ((minpoly K ζ).coeff n) ∈ B := by
  have : NeZero m := ⟨hm.ne'⟩
  have hint : IsIntegral K ζ := Algebra.IsIntegral.isIntegral ζ
  have hspl := (IsGalois.to_normal (F := K) (E := L)).splits ζ
  have hmon : ((minpoly K ζ).map (algebraMap K L)).Monic := (minpoly.monic hint).map _
  have heq := hspl.eq_prod_roots_of_monic hmon
  have hroots : ∀ r ∈ ((minpoly K ζ).map (algebraMap K L)).roots, r ∈ B := by
    intro r hr
    have hr0 : aeval r (minpoly K ζ) = 0 := by
      rw [mem_roots hmon.ne_zero, IsRoot, eval_map_algebraMap] at hr; exact hr
    obtain ⟨q, hq⟩ : minpoly K ζ ∣ X ^ m - 1 := minpoly.dvd K ζ (by simp [hζ.pow_eq_one])
    have hrm : r ^ m = 1 := by
      have := congrArg (aeval r) hq
      simp only [_root_.map_sub, _root_.map_pow, aeval_X, _root_.map_one, _root_.map_mul, hr0, zero_mul] at this
      exact sub_eq_zero.mp this
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hrm
    rw [← hi]; exact B.pow_mem hζB i
  have hlift : (minpoly K ζ).map (algebraMap K L) ∈ Polynomial.liftsRing (algebraMap B L) := by
    rw [heq]
    refine Subring.multiset_prod_mem _ _ ?_
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
    refine Subring.sub_mem _ ?_ ?_
    · rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
    · rw [← lifts_iff_liftsRing]; exact C'_mem_lifts ⟨⟨r, hroots r hr⟩, rfl⟩
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at hlift
  obtain ⟨b, hb⟩ := hlift n
  rw [← coeff_map, ← hb]
  exact b.2

end Foliation.Curves.GaloisCharts
