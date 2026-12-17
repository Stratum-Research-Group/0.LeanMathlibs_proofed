import Desingularization.CommutativeAlgebra.DoubleDescriptionSpan
open scoped BigOperators

namespace Desingularization.CommutativeAlgebraAndCones.RationalCones.DoubleDescription

theorem exists_finset_doubleDescription (r : ℕ) : ∀ L : List (RatFunctional r), ∃ G : Finset (RatVec r),
    (∀ g ∈ G, ∀ ψ ∈ L, 0 ≤ ψ g) ∧
    (∀ x, (∀ ψ ∈ L, 0 ≤ ψ x) → x ∈ Submodule.span NonnegRat (G : Set (RatVec r))) ∧
    (∀ w : RatFunctional r, (∀ g ∈ G, 0 ≤ w g) → w ∈ Submodule.span NonnegRat {ψ | ψ ∈ L}) := by
  intro L
  induction L with
  | nil =>
    refine ⟨signedBasis r, fun g _ ψ hψ => absurd hψ (List.not_mem_nil), fun x _ => mem_span_signedBasis r x,
      fun w hw => ?_⟩
    rw [eq_zero_of_nonneg_signedBasis r w hw]; exact Submodule.zero_mem _
  | cons φ L ih =>
    obtain ⟨G, ha, hb, hc⟩ := ih
    refine ⟨doubleDescriptionStep φ G, nonneg_of_mem_doubleDescriptionStep φ L G ha, fun x hx => ?_, mem_span_cons_of_nonneg_doubleDescriptionStep φ L G hc⟩
    exact mem_span_doubleDescriptionStep φ G x (hb x fun ψ hψ => hx ψ (List.mem_cons_of_mem _ hψ))
      (hx φ (List.mem_cons_self ..))

def intCast {r : ℕ} (s : Fin r → ℤ) : RatVec r := fun l => (s l : ℚ)

theorem intCast_injective {r : ℕ} : Function.Injective (intCast (r := r)) := fun a b h =>
  funext fun l => by
    have := congrFun h l; simp only [intCast] at this; exact_mod_cast this

theorem exists_pos_smul_eq_intCast {r : ℕ} (g : RatVec r) : ∃ d : ℚ, 0 < d ∧ ∃ z : Fin r → ℤ, intCast z = d • g := by
  classical
  refine ⟨∏ l, ((g l).den : ℚ), Finset.prod_pos fun l _ => by exact_mod_cast (g l).den_pos,
    fun l => (g l).num * ∏ l' ∈ Finset.univ.erase l, ((g l').den : ℤ), ?_⟩
  funext l
  simp only [intCast, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ (fun l' => ((g l').den : ℚ)) (Finset.mem_univ l)]
  push_cast
  rw [mul_comm ((g l).den : ℚ), mul_assoc, mul_comm, Rat.den_mul_eq_num]

end DoubleDescription

open Desingularization.CommutativeAlgebraAndCones.RationalCones.DoubleDescription in
theorem farkasLemma : FarkasLemma := by
  intro r m φ u hu
  obtain ⟨G, ha, -, hc⟩ := exists_finset_doubleDescription r (List.ofFn φ)
  have hG : ∀ g ∈ G, 0 ≤ u g := fun g hg =>
    hu g fun i => ha g hg (φ i) ((List.mem_ofFn' φ _).mpr ⟨i, rfl⟩)
  have hmem := hc u hG
  have hset : {ψ | ψ ∈ List.ofFn φ} = Set.range φ := Set.ext fun ψ => List.mem_ofFn' φ ψ
  rw [hset, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hcu⟩ := hmem
  exact ⟨fun i => (c i : ℚ), fun i => (c i).2, by rw [← hcu]; rfl⟩

open Desingularization.CommutativeAlgebraAndCones.RationalCones.DoubleDescription in
theorem weylTheorem : WeylTheorem := by
  classical
  intro r m φ
  obtain ⟨G, ha, hb, -⟩ := exists_finset_doubleDescription r (List.ofFn φ)
  have hsc : ∀ g : RatVec r, ∃ d : ℚ, 0 < d ∧ ∃ z : Fin r → ℤ, intCast z = d • g := exists_pos_smul_eq_intCast
  choose d hd z hz using hsc
  have hGi : ∀ g ∈ G, ∀ i, 0 ≤ φ i g := fun g hg i =>
    ha g hg (φ i) ((List.mem_ofFn' φ _).mpr ⟨i, rfl⟩)
  refine ⟨G.image z, ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · intro s hs i
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
    change 0 ≤ φ i (intCast (z g))
    rw [hz, map_smul, smul_eq_mul]
    exact mul_nonneg (hd g).le (hGi g hg i)
  · have hxG := hb x fun ψ hψ => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' φ _).mp hψ; exact hx i
    have hle : Submodule.span NonnegRat (G : Set (RatVec r)) ≤
        Submodule.span NonnegRat (((G.image z).image intCast : Finset (RatVec r)) : Set (RatVec r)) := by
      refine Submodule.span_le.mpr fun g hg => ?_
      have hg' : intCast (z g) ∈ (((G.image z).image intCast : Finset (RatVec r)) : Set (RatVec r)) := by
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨z g, ⟨g, hg, rfl⟩, rfl⟩
      have := smul_mem_span_nonnegRat hg' (inv_nonneg.mpr (hd g).le)
      rwa [hz, smul_smul, inv_mul_cancel₀ (hd g).ne', one_smul] at this
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp (hle hxG)
    refine ⟨fun s => (f (intCast s) : ℚ), fun s => (f (intCast s)).2, ?_⟩
    rw [← hf, Finset.sum_image fun a _ b _ h => intCast_injective h]
    rfl
  · rintro ⟨c, hc0, rfl⟩ i
    rw [map_sum]
    refine Finset.sum_nonneg fun s hs => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (hc0 _) ?_
    change 0 ≤ φ i (intCast (z g))
    rw [hz, map_smul, smul_eq_mul]
    exact mul_nonneg (hd g).le (hGi g hg i)

end Desingularization.CommutativeAlgebraAndCones.RationalCones
