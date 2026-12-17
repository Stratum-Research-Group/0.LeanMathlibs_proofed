import Desingularization.SemistableReduction.AbhyankarInequality.ValuationExtensionProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselKrasner
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_eval_le_one (P : Polynomial Ω) (x : Ω) (hP : ∀ i, w (P.coeff i) ≤ 1) (hx : w x ≤ 1) :
    w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hP i) (pow_le_one' hx _)

theorem valuation_taylor_coeff_le_one (G : Polynomial Ω) (r : Ω) (hG : ∀ i, w (G.coeff i) ≤ 1)
    (hr : w r ≤ 1) (n : ℕ) : w ((taylor r G).coeff n) ≤ 1 := by
  rw [taylor_coeff]
  refine valuation_eval_le_one _ _ (fun i => ?_) hr
  rw [hasseDeriv_coeff, map_mul]
  exact mul_le_one' (valuation_natCast_le_one _) (hG _)

theorem map_minpoly_dvd (E : IntermediateField k Ω) (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ E)
    {x : Ω} (hx : G.eval x = 0) : (minpoly E x).map (algebraMap E Ω) ∣ G := by
  have hl : G ∈ lifts (algebraMap E Ω) :=
    (lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hG n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hl
  replace hq : q.map (algebraMap E Ω) = G := hq
  rw [← hq]
  refine Polynomial.map_dvd _ (minpoly.dvd E x ?_)
  rw [aeval_def, eval₂_eq_eval_map, hq, hx]

theorem isIntegral_of_monic_of_eval_eq_zero (E : IntermediateField k Ω) (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ E)
    (hm : G.Monic) {x : Ω} (hx : G.eval x = 0) : IsIntegral E x := by
  have hl : G ∈ lifts (algebraMap E Ω) :=
    (lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hG n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  exact ⟨q, hqm, by rw [eval₂_eq_eval_map, hq, hx]⟩

theorem valuation_sub_eq_of_isConjugateIsometric {L : IntermediateField k Ω} (hL : IsConjugateIsometric w L) {a b a' : Ω} (ha : IsIntegral L a)
    (hb : b ∈ L) (ha' : aeval a' (minpoly L a) = 0) : w (a' - b) = w (a - b) := by
  set bL : L := ⟨b, hb⟩
  have e : a - b = a - algebraMap L Ω bL := rfl
  have hi : IsIntegral L (a - algebraMap L Ω bL) := ha.sub isIntegral_algebraMap
  rw [e]
  refine hL _ _ hi ?_
  rw [minpoly.sub_algebraMap, aeval_comp]
  simpa [bL] using ha'

theorem krasnerLemma [IsAlgClosed Ω] : KrasnerLemma k Ω w := by
  intro F L a b hFL hL ha hb hcl
  have haF : IsIntegral F a := ha.isIntegral
  set f := (minpoly F a).map (algebraMap F Ω) with hf
  have hfc : ∀ i, f.coeff i ∈ L := fun i => by
    rw [hf, coeff_map]; exact hFL (SetLike.coe_mem _)
  have hfm : f.Monic := (minpoly.monic haF).map _
  have hfa : f.eval a = 0 := by rw [hf, eval_map, ← aeval_def, minpoly.aeval]
  have haL : IsIntegral L a := isIntegral_of_monic_of_eval_eq_zero L f hfc hfm hfa
  have hd := map_minpoly_dvd L f hfc hfa
  set g := (minpoly L a).map (algebraMap L Ω) with hg
  have hsep : g.Separable := ((show (minpoly F a).Separable from ha).map).of_dvd hd
  have hg0 : g ≠ 0 := ((minpoly.monic haL).map _).ne_zero
  have hroots : ∀ a' ∈ g.roots, a' = a := by
    intro a' h'
    have hga' : g.eval a' = 0 := ((mem_roots hg0).1 h').eq_zero
    by_contra hne
    have hfa' : aeval a' (minpoly F a) = 0 := by
      obtain ⟨q, hq⟩ := hd
      rw [aeval_def, eval₂_eq_eval_map, ← hf, hq, eval_mul, hga', zero_mul]
    have h1 := hcl a' hfa' hne
    have h2 : w (a' - b) = w (a - b) :=
      valuation_sub_eq_of_isConjugateIsometric hL haL hb (by rw [aeval_def, eval₂_eq_eval_map]; exact hga')
    have h3 : w (a - a') ≤ w (a - b) := by
      have : a - a' = (a - b) - (a' - b) := by ring
      rw [this]; exact (w.map_sub _ _).trans (max_le le_rfl h2.le)
    exact absurd h1 (not_lt.2 h3)
  have hcard : g.roots.card ≤ 1 := by
    classical
    rw [← Multiset.toFinset_card_of_nodup (nodup_roots hsep)]
    exact Finset.card_le_one.2 fun x hx y hy => by
      rw [hroots x (Multiset.mem_toFinset.1 hx), hroots y (Multiset.mem_toFinset.1 hy)]
  rw [IsAlgClosed.card_roots_eq_natDegree, hg, natDegree_map] at hcard
  have h1 : (minpoly L a).natDegree = 1 := le_antisymm hcard (minpoly.natDegree_pos haL)
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff).1 h1
  rw [← hc]; exact c.2

end Desingularization.SemistableReduction.ImmediateExtensions.HenselKrasner
