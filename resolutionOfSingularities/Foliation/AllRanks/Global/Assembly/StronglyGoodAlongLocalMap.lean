import Mathlib
import Foliation.Statement.RationalCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

open IsLocalRing Statement.RationalCharts

section Coord
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem mem_smul_iff_coord (N : Submodule R M) (I : Ideal R) {ι : Type*} [Fintype ι] (b : ι → M)
    (hb : ∀ l, b l ∈ N) (hspan : ∀ x ∈ N, ∃ c : ι → R, x = ∑ l, c l • b l) (x : M) :
    x ∈ I • N ↔ ∃ c : ι → R, (∀ l, c l ∈ I) ∧ x = ∑ l, c l • b l := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on (p := fun x => ∃ c : ι → R, (∀ l, c l ∈ I) ∧ x = ∑ l, c l • b l) hx
      (fun a ha y hy => ?_) (fun x y hx hy => ?_)
    · obtain ⟨c, rfl⟩ := hspan y hy
      exact ⟨fun l => a * c l, fun l => I.mul_mem_right _ ha, by simp [Finset.smul_sum, smul_smul]⟩
    · obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      exact ⟨c + d, fun l => I.add_mem (hc l) (hd l), by simp [add_smul, Finset.sum_add_distrib]⟩
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem_smul (hc l) (hb l)

theorem coord_eq_of_linearIndependent {ι : Type*} [Fintype ι] (b : ι → M) (hun : ∀ c : ι → R, ∑ l, c l • b l = 0 → ∀ l, c l = 0)
    (c d : ι → R) (h : ∑ l, c l • b l = ∑ l, d l • b l) : c = d := by
  funext l
  have := hun (c - d) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact sub_eq_zero.1 (this l)

end Coord

section Der
variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem derivation_mem_maximalIdeal_of_mem_sq (Y : Derivation k O O) (z : O) (hz : z ∈ maximalIdeal O ^ 2) : Y z ∈ maximalIdeal O := by
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
  · rw [map_add]; exact add_mem hx hy

theorem derivation_finsetSum_smul_apply {ι : Type*} (s : Finset ι) (c : ι → O) (D : ι → Derivation k O O) (x : O) :
    (∑ l ∈ s, c l • D l) x = ∑ l ∈ s, c l * D l x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]; rfl

end Der

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [IsLocalRing O] [IsLocalRing O'] [Algebra O O'] [IsScalarTower k O O'] [IsLocalHom (algebraMap O O')]

theorem algebraMap_mem_maximalIdeal_iff (x : O) : algebraMap O O' x ∈ maximalIdeal O' ↔ x ∈ maximalIdeal O := by
  constructor
  · intro h
    by_contra hx
    have hu : IsUnit x := by
      by_contra hu; exact hx ((mem_maximalIdeal x).2 hu)
    exact (mem_maximalIdeal _).1 h (hu.map _)
  · intro h
    exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal x).1 h (isUnit_of_map_unit _ _ hu)

theorem algebraMap_mem_maximalIdeal_sq {x : O} (hx : x ∈ maximalIdeal O ^ 2) : algebraMap O O' x ∈ maximalIdeal O' ^ 2 := by
  have h1 : algebraMap O O' x ∈ (maximalIdeal O ^ 2).map (algebraMap O O') := Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_pow] at h1
  refine Ideal.pow_right_mono ?_ 2 h1
  rw [Ideal.map_le_iff_le_comap]
  intro y hy
  exact (algebraMap_mem_maximalIdeal_iff (O' := O') y).2 hy

theorem derivation_maps_maximalIdeal_of_base (hres : ∀ y : O', ∃ x : O, y - algebraMap O O' x ∈ maximalIdeal O')
    (hm : ∀ y ∈ maximalIdeal O', y ∈ (maximalIdeal O).map (algebraMap O O'))
    (Y : Derivation k O' O') (hY : ∀ a : O, Y (algebraMap O O' a) ∈ maximalIdeal O') :
    ∀ y, Y y ∈ maximalIdeal O' := by
  have hJ : ∀ z ∈ (maximalIdeal O).map (algebraMap O O'), Y z ∈ maximalIdeal O' ∧ z ∈ maximalIdeal O' := by
    intro z hz
    rw [Ideal.map] at hz
    refine Submodule.span_induction (p := fun z _ => Y z ∈ maximalIdeal O' ∧ z ∈ maximalIdeal O')
      (fun w hw => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) hz
    · obtain ⟨μ, hμ, rfl⟩ := hw
      exact ⟨hY μ, (algebraMap_mem_maximalIdeal_iff μ).2 hμ⟩
    · simp
    · rw [map_add]; exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
    · rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨add_mem (Ideal.mul_mem_left _ _ hx.1) (Ideal.mul_mem_right _ _ hx.2), Ideal.mul_mem_left _ _ hx.2⟩
  intro y
  obtain ⟨x, hx⟩ := hres y
  have e : y = algebraMap O O' x + (y - algebraMap O O' x) := by ring
  rw [e, map_add]
  exact add_mem (hY x) (hJ _ (hm _ hx)).1

theorem exists_approx_mod_maximalIdeal_sq (hres : ∀ y : O', ∃ x : O, y - algebraMap O O' x ∈ maximalIdeal O')
    (hm : ∀ y ∈ maximalIdeal O', y ∈ (maximalIdeal O).map (algebraMap O O')) (z : O')
    (hz : z ∈ maximalIdeal O') : ∃ x ∈ maximalIdeal O, z - algebraMap O O' x ∈ maximalIdeal O' ^ 2 := by
  have hz' := hm z hz
  rw [Ideal.map] at hz'
  refine Submodule.span_induction
    (p := fun z _ => z ∈ maximalIdeal O' ∧ ∃ x ∈ maximalIdeal O, z - algebraMap O O' x ∈ maximalIdeal O' ^ 2)
    (fun w hw => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) hz' |>.2
  · obtain ⟨μ, hμ, rfl⟩ := hw
    exact ⟨(algebraMap_mem_maximalIdeal_iff μ).2 hμ, μ, hμ, by simp⟩
  · exact ⟨zero_mem _, 0, zero_mem _, by simp⟩
  · obtain ⟨hx1, a, ha, hxa⟩ := hx
    obtain ⟨hy1, b, hb, hyb⟩ := hy
    refine ⟨add_mem hx1 hy1, a + b, add_mem ha hb, ?_⟩
    have e : x + y - algebraMap O O' (a + b) = (x - algebraMap O O' a) + (y - algebraMap O O' b) := by
      rw [map_add]; ring
    rw [e]; exact add_mem hxa hyb
  · obtain ⟨hx1, a, ha, hxa⟩ := hx
    obtain ⟨ρ, hρ⟩ := hres r
    refine ⟨Ideal.mul_mem_left _ _ hx1, ρ * a, Ideal.mul_mem_left _ _ ha, ?_⟩
    have e : r • x - algebraMap O O' (ρ * a) =
        algebraMap O O' ρ * (x - algebraMap O O' a) + (r - algebraMap O O' ρ) * x := by
      rw [smul_eq_mul, map_mul]; ring
    rw [e]
    refine add_mem (Ideal.mul_mem_left _ _ hxa) ?_
    rw [pow_two]; exact Ideal.mul_mem_mul hρ hx1

end Foliation.AllRanks.Global.Assembly
