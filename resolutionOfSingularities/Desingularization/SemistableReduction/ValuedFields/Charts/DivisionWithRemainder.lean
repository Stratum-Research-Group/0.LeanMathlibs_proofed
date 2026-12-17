import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChartDefs
import Desingularization.SemistableReduction.ValuedFields.Charts.ResidueFieldExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts.AlgebraicExtension
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_mem {R R' : Subalgebra (valuationRing k w) Ω} (hRR : R ≤ R') {z : Ω} (hz : z ∈ R') {H : Polynomial Ω}
    (hH : ∀ i, H.coeff i ∈ R) : H.eval z ∈ R' := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hRR (hH i)) (pow_mem hz _)

theorem exists_decomposition {R R' : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι] {u : ι → Ω} {z : Ω} {s : Set Ω}
    (hRR : R ≤ R') (hz : z ∈ R') (hu : ∀ i, u i ∈ R') (hs : ∀ a ∈ s, initialIdealCenter R' u a)
    {g : Ω} (hg : g ∈ R ⊔ Algebra.adjoin (valuationRing k w) (insert z s)) :
    ∃ H : Polynomial Ω, (∀ i, H.coeff i ∈ R) ∧ initialIdealCenter R' u (g - H.eval z) := by
  rw [← Algebra.adjoin_eq R, ← Algebra.adjoin_union] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | rfl | hx
    · exact ⟨C x, fun n => by rw [coeff_C]; split_ifs; exacts [hx, zero_mem _], by simpa using initialIdealCenter.zero⟩
    · exact ⟨X, fun n => by rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _], by simpa using initialIdealCenter.zero⟩
    · exact ⟨0, fun n => by simp, by simpa using hs x hx⟩
  | algebraMap c =>
    exact ⟨C (algebraMap (valuationRing k w) Ω c), fun n => by
      rw [coeff_C]; split_ifs; exacts [R.algebraMap_mem c, zero_mem _], by simpa using initialIdealCenter.zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨H1, h1, i1⟩ := hx
    obtain ⟨H2, h2, i2⟩ := hy
    refine ⟨H1 + H2, fun n => by rw [coeff_add]; exact add_mem (h1 n) (h2 n), ?_⟩
    have := i1.add i2
    rw [eval_add]
    convert this using 1
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨H1, h1, i1⟩ := hx
    obtain ⟨H2, h2, i2⟩ := hy
    refine ⟨H1 * H2, fun n => by rw [coeff_mul]; exact sum_mem fun p _ => mul_mem (h1 _) (h2 _), ?_⟩
    have e : x * y - (H1 * H2).eval z = (x - H1.eval z) * (y - H2.eval z) + H2.eval z * (x - H1.eval z)
        + H1.eval z * (y - H2.eval z) := by rw [eval_mul]; ring
    rw [e]
    exact ((i2.mul_left (i1.mem hu)).add (i1.mul_left (eval_mem hRR hz h2))).add
      (i2.mul_left (eval_mem hRR hz h1))

theorem isMaximal {R R' : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι] {u : ι → Ω} {z : Ω} {s : Set Ω}
    (hR' : R' = center w (R ⊔ Algebra.adjoin (valuationRing k w) (insert z s)))
    (hB1 : ∀ f ∈ R ⊔ Algebra.adjoin (valuationRing k w) (insert z s), w f ≤ 1)
    (hu : ∀ i, u i ∈ R' ∧ w (u i) < 1) (hs : ∀ a ∈ s, initialIdealCenter R' u a)
    (hP : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ R) → w (H.eval z) < 1 → initialIdealCenter R' u (H.eval z)) :
    ∀ f ∈ R', w f < 1 → initialIdealCenter R' u f := by
  have hRR : R ≤ R' := hR' ▸ (le_sup_left.trans (le_center _))
  have hz : z ∈ R' := hR' ▸ le_center _ ((le_sup_right : Algebra.adjoin (valuationRing k w) (insert z s) ≤ _)
    (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hle : ∀ f ∈ R', w f ≤ 1 := hR' ▸ center_le_one hB1
  intro f hf hf1
  have hf' := hf
  rw [hR'] at hf'
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  obtain ⟨H, hH, hi⟩ := exists_decomposition hRR hz (fun i => (hu i).1) hs hg
  have hwi : w (g - H.eval z) < 1 := hi.lt_one hle (fun i => (hu i).2)
  have hwg : w g < 1 := by rw [map_div₀, h1, div_one] at hf1; exact hf1
  have hwH : w (H.eval z) < 1 := by
    have : H.eval z = g - (g - H.eval z) := by ring
    rw [this]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hwg hwi)
  have hg' : initialIdealCenter R' u g := by
    have := (hP H hH hwH).add hi
    simpa using this
  have hinv : h⁻¹ ∈ R' := by
    rw [hR']
    exact inv_mem_center (le_center _ hh) h1
  rw [div_eq_inv_mul]
  exact hg'.mul_left hinv

theorem valuation_coeff_lt {R R' : Subalgebra (valuationRing k w) Ω} {ι κ : Type} [Fintype ι] [Fintype κ] {u : ι → Ω}
    {v' : κ → Ω} {z : Ω} (hRR : R ≤ R') (hz : z ∈ R') (hv : ∀ j, initialIdealCenter R' u (v' j))
    (hR : ∀ f ∈ R, w f < 1 → initialIdealCenter R v' f) {H : Polynomial Ω} (hH : ∀ i, H.coeff i ∈ R)
    (h1 : ∀ i, w (H.coeff i) < 1) : initialIdealCenter R' u (H.eval z) := by
  rw [eval_eq_sum_range]
  refine initialIdealCenter.sum _ fun i _ => ?_
  rw [mul_comm]
  exact (initialIdealCenter.trans hRR hv (hR _ (hH i) (h1 i))).mul_left (pow_mem hz _)

theorem exists_div_remainder {R R' : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι] {u : ι → Ω} {z : Ω}
    (hRR : R ≤ R') (hz : z ∈ R') (hu : ∀ i, u i ∈ R' ∧ w (u i) < 1) (hle : ∀ f ∈ R', w f ≤ 1)
    {h : Polynomial Ω} (hm : IsMinimalOverResidueField w R z h) (hhz : initialIdealCenter R' u (h.eval z))
    (hsmall : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ R) → (∀ i, w (H.coeff i) < 1) → initialIdealCenter R' u (H.eval z))
    {H : Polynomial Ω} (hH : ∀ i, H.coeff i ∈ R) (h1 : w (H.eval z) < 1) : initialIdealCenter R' u (H.eval z) := by
  obtain ⟨hmo, hhR, -, hmin⟩ := hm
  have hinj : Function.Injective (algebraMap R Ω) := fun a b hab => Subtype.ext hab
  have hl : ∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ R) → P ∈ lifts (algebraMap R Ω) := fun P hP =>
    (lifts_iff_coeff_lifts P).2 fun n => ⟨⟨_, hP n⟩, rfl⟩
  obtain ⟨hL, hLmap, -, hLmon⟩ := lifts_and_degree_eq_and_monic (hl h hhR) hmo
  obtain ⟨HL, HLmap, -⟩ := exists_degree_eq_of_mem_lifts (hl H hH)
  have hcoef : ∀ p : Polynomial R, ∀ i, (p.map (algebraMap R Ω)).coeff i ∈ R := fun p i => by
    rw [coeff_map]
    exact (p.coeff i).2
  have hsplit : H = (HL %ₘ hL).map (algebraMap R Ω) + h * (HL /ₘ hL).map (algebraMap R Ω) := by
    rw [← HLmap, ← hLmap, ← Polynomial.map_mul, ← Polynomial.map_add, modByMonic_add_div HL hL]
  have hdeg : ((HL %ₘ hL).map (algebraMap R Ω)).degree < h.degree := by
    rw [← hLmap, degree_map_eq_of_injective hinj, degree_map_eq_of_injective hinj]
    exact degree_modByMonic_lt _ hLmon
  have hq : initialIdealCenter R' u (h.eval z * ((HL /ₘ hL).map (algebraMap R Ω)).eval z) := by
    rw [mul_comm]
    exact hhz.mul_left (eval_mem hRR hz (hcoef _))
  have hrem1 : w (((HL %ₘ hL).map (algebraMap R Ω)).eval z) < 1 := by
    have e : ((HL %ₘ hL).map (algebraMap R Ω)).eval z =
        H.eval z - h.eval z * ((HL /ₘ hL).map (algebraMap R Ω)).eval z := by
      conv_rhs => rw [hsplit]
      rw [eval_add, eval_mul]
      ring
    rw [e]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt h1 (hq.lt_one hle fun i => (hu i).2))
  have hr := hsmall _ (hcoef _) (hmin _ (hcoef _) hdeg hrem1)
  rw [hsplit, eval_add, eval_mul]
  exact hr.add hq

end Desingularization.SemistableReduction.RegularModels.ValuationCharts.AlgebraicExtension
