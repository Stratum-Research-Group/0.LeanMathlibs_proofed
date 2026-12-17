import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.UniformizerPowValuation
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.LatticePointsOfCone

open scoped BigOperators

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

section
variable {k : Type u} [Field k] {r m : ℕ}

def unitMonomial (t : Fin m → Fin r → kˣ) (s : Fin m) (a : Fin r → ℤ) : kˣ := ∏ i, t s i ^ a i

theorem unitMonomial_add (t : Fin m → Fin r → kˣ) (s : Fin m) (a b : Fin r → ℤ) : unitMonomial t s (a + b) = unitMonomial t s a * unitMonomial t s b := by
  simp only [unitMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_zero (t : Fin m → Fin r → kˣ) (s : Fin m) : unitMonomial t s 0 = 1 := by simp [unitMonomial]

theorem unitMonomial_nsmul (t : Fin m → Fin r → kˣ) (s : Fin m) (n : ℕ) (a : Fin r → ℤ) : unitMonomial t s (n • a) = unitMonomial t s a ^ n := by
  induction n with
  | zero => simp [unitMonomial_zero]
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem unitMonomial_sum_nsmul (t : Fin m → Fin r → kˣ) (s : Fin m) (G : Finset (Fin r → ℤ)) (n : (Fin r → ℤ) → ℕ) :
    unitMonomial t s (∑ g ∈ G, n g • g) = ∏ g ∈ G, unitMonomial t s g ^ n g := by
  classical
  induction G using Finset.induction_on with
  | empty => simp [unitMonomial_zero]
  | insert g G hg ih => rw [Finset.sum_insert hg, Finset.prod_insert hg, unitMonomial_add, unitMonomial_nsmul, ih]

theorem zpow_sum_of_ne_zero {ι : Type*} (x : NNReal) (hx : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]
end

theorem polytopeMonoidFinitelyGenerated : PolytopeMonoidFinitelyGenerated.{u} := by
  intro k _ vk _ r m t hm
  classical
  set ϖ := DiscretelyValuedBaseSubfield.ϖ₀ vk
  have hϖ0 : vk ϖ ≠ 0 := (Valuation.ne_zero_iff vk).mpr (DiscretelyValuedBaseSubfield.ne (vk := vk))
  have hϖ1 : vk ϖ < 1 := DiscretelyValuedBaseSubfield.lt (vk := vk)
  obtain ⟨N, hN, p, hp⟩ := exists_common_pow_valuation_eq_uniformizer_zpow (vk := vk) (fun x : Fin m × Fin r => t x.1 x.2)
  have hV : ∀ s a, vk ((unitMonomial t s a : kˣ) : k) ^ N = vk ϖ ^ (∑ i, p (s, i) * a i) := by
    intro s a
    have e1 : ((unitMonomial t s a : kˣ) : k) = ∏ i, ((t s i : kˣ) : k) ^ a i := by
      simp only [unitMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    rw [e1, map_prod, ← Finset.prod_pow, zpow_sum_of_ne_zero _ hϖ0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hp (s, i), ← zpow_mul]
  have hcmp : ∀ s s' a, vk ((unitMonomial t s' a : kˣ) : k) ≤ vk ((unitMonomial t s a : kˣ) : k) ↔
      0 ≤ ∑ i, (p (s', i) - p (s, i)) * a i := by
    intro s s' a
    rw [← pow_le_pow_iff_left₀ zero_le zero_le hN.ne', hV, hV,
      zpow_le_zpow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr hϖ0) hϖ1]
    simp only [sub_mul, Finset.sum_sub_distrib, sub_nonneg]
  choose G hGc hGa using fun s : Fin m => gordan_cone_lattice_points_fg (fun s' i => p (s', i) - p (s, i))
  let img : Fin m → Finset (k × (Fin r → ℤ)) := fun s => (G s).image fun g => ((((unitMonomial t s g)⁻¹ : kˣ) : k), g)
  refine ⟨Finset.univ.biUnion img, fun x hx => ?_, fun q hq => ?_⟩
  · obtain ⟨s, -, hxs⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hxs
    refine ⟨fun s' => ?_, (unitMonomial t s g)⁻¹.ne_zero⟩
    have h := (hcmp s s' g).2 (hGc s g hg s')
    show vk ((((unitMonomial t s g)⁻¹ : kˣ) : k) * ((unitMonomial t s' g : kˣ) : k)) ≤ 1
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_mul_le_one_of_le₀ h zero_le
  · obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ (fun s => vk ((unitMonomial t s q.2 : kˣ) : k))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨n, hn⟩ := hGa s q.2 fun s' => (hcmp s s' q.2).1 (hs s' (Finset.mem_univ _))
    let nS : k × (Fin r → ℤ) → ℕ := fun x => if x ∈ img s then n x.2 else 0
    have hsub : img s ⊆ Finset.univ.biUnion img := Finset.subset_biUnion_of_mem img (Finset.mem_univ s)
    have hinj : Set.InjOn (fun g => ((((unitMonomial t s g)⁻¹ : kˣ) : k), g)) (G s : Set (Fin r → ℤ)) :=
      fun g _ g' _ h => (Prod.ext_iff.1 h).2
    have hsum : ∑ x ∈ Finset.univ.biUnion img, nS x • x.2 = q.2 := by
      rw [← Finset.sum_subset hsub (fun x _ hx => by simp [nS, hx]), Finset.sum_image hinj, ← hn]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hmem : ((((unitMonomial t s g)⁻¹ : kˣ) : k), g) ∈ img s := Finset.mem_image_of_mem _ hg
      show (if ((((unitMonomial t s g)⁻¹ : kˣ) : k), g) ∈ img s then n g else 0) • g = n g • g
      rw [if_pos hmem]
    have hprod : ∏ x ∈ Finset.univ.biUnion img, x.1 ^ nS x = (((unitMonomial t s q.2)⁻¹ : kˣ) : k) := by
      rw [← Finset.prod_subset hsub (fun x _ hx => by simp [nS, hx]), Finset.prod_image hinj, ← hn, unitMonomial_sum_nsmul,
        ← Finset.prod_inv_distrib, Units.coe_prod]
      refine Finset.prod_congr rfl fun g hg => ?_
      have hmem : ((((unitMonomial t s g)⁻¹ : kˣ) : k), g) ∈ img s := Finset.mem_image_of_mem _ hg
      show (((unitMonomial t s g)⁻¹ : kˣ) : k) ^ (if ((((unitMonomial t s g)⁻¹ : kˣ) : k), g) ∈ img s then n g else 0) = _
      rw [if_pos hmem, ← inv_pow, Units.val_pow_eq_pow_val]
    refine ⟨nS, q.1 * ((unitMonomial t s q.2 : kˣ) : k), hq s, ?_, hsum.symm⟩
    rw [hprod, mul_assoc, Units.mul_inv, mul_one]

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
