import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CharpolyNormBounds
open Polynomial IntermediateField

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

theorem exists_root_norm_sub_pow_le_norm_eval : ∀ (n : ℕ) (P : Polynomial Ω), P.Monic → P.natDegree = n + 1 → ∀ z : Ω,
    ∃ r, P.eval r = 0 ∧ ‖z - r‖ ^ (n + 1) ≤ ‖P.eval z‖ := by
  intro n
  induction n with
  | zero =>
    intro P hP hn z
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero, hn]; exact one_ne_zero)
    have hfac : (X - C r) * (P /ₘ (X - C r)) = P := (mul_divByMonic_eq_iff_isRoot).2 hr
    have hQm : (P /ₘ (X - C r)).Monic :=
      Monic.of_mul_monic_left (monic_X_sub_C r) (by rw [hfac]; exact hP)
    have hQn : (P /ₘ (X - C r)).natDegree = 0 := by
      rw [natDegree_divByMonic P (monic_X_sub_C r), hn, natDegree_X_sub_C]
    rw [eq_one_of_monic_natDegree_zero hQm hQn, mul_one] at hfac
    refine ⟨r, hr, ?_⟩
    rw [← hfac, eval_sub, eval_X, eval_C, pow_one]
  | succ n ih =>
    intro P hP hn z
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero (n + 1))
    have hfac : (X - C r) * (P /ₘ (X - C r)) = P := (mul_divByMonic_eq_iff_isRoot).2 hr
    set Q := P /ₘ (X - C r)
    have hQm : Q.Monic := Monic.of_mul_monic_left (monic_X_sub_C r) (by rw [hfac]; exact hP)
    have hQn : Q.natDegree = n + 1 := by
      rw [natDegree_divByMonic P (monic_X_sub_C r), hn, natDegree_X_sub_C]; rfl
    obtain ⟨r', hr', hle⟩ := ih Q hQm hQn z
    have hPz : ‖P.eval z‖ = ‖z - r‖ * ‖Q.eval z‖ := by
      rw [← hfac, eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    have hr'P : P.eval r' = 0 := by rw [← hfac, eval_mul, hr', mul_zero]
    rcases le_total ‖z - r‖ ‖z - r'‖ with h | h
    · refine ⟨r, hr, ?_⟩
      rw [hPz, pow_succ']
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) h _).trans hle) (norm_nonneg _)
    · refine ⟨r', hr'P, ?_⟩
      rw [hPz, pow_succ']
      exact mul_le_mul h hle (by positivity) (norm_nonneg _)

end

theorem exists_pos_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    ∃ δ > 0, ∀ a ∈ s, δ ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert b s hb ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun a ha => hf a (Finset.mem_insert_of_mem ha)
    refine ⟨min δ (f b), lt_min hδ (hf b (Finset.mem_insert_self _ _)), fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h a ha)

section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {Ω : Type u} [NormedField Ω] [NormedAlgebra K Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

theorem norm_eval_le_mul_max_one_pow {θ : Ω} {n : ℕ} (P : Polynomial Ω) (hP : P.natDegree ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i, ‖P.coeff i‖ ≤ δ) : ‖P.eval θ‖ ≤ δ * (max 1 ‖θ‖) ^ n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [norm_mul, norm_pow]
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine mul_le_mul (hc i) ?_ (by positivity) hδ
  calc ‖θ‖ ^ i ≤ (max 1 ‖θ‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    _ ≤ (max 1 ‖θ‖) ^ n := pow_le_pow_right₀ (le_max_left _ _) hi'

end

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields

namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

section
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {Ω : Type u} [NormedField Ω] [NormedAlgebra K Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

theorem krasner_exists_root_of_coeff_close {θ : Ω} (hsep : IsSeparable K θ) : ∃ δ > 0, ∀ g' : K[X], g'.Monic →
    g'.natDegree = (minpoly K θ).natDegree → (∀ i, ‖g'.coeff i - (minpoly K θ).coeff i‖ ≤ δ) →
    ∃ θ' : Ω, aeval θ' g' = 0 ∧ θ ∈ K⟮θ'⟯ := by
  classical
  set g := minpoly K θ with hg
  have hint : IsIntegral K θ := hsep.isIntegral
  set n := g.natDegree with hn
  have hn0 : 0 < n := minpoly.natDegree_pos hint
  set S := (g.map (algebraMap K Ω)).roots.toFinset.erase θ with hSdef
  obtain ⟨δ₀, hδ₀, hS⟩ := exists_pos_forall_le S (fun r => ‖θ - r‖) (fun r hr =>
    norm_pos_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hr).symm))
  set B := max 1 ‖θ‖
  have hB : 0 < B ^ n := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  refine ⟨δ₀ ^ n / (2 * B ^ n), by positivity, fun g' hm hdeg hcoef => ?_⟩
  set P := g'.map (algebraMap K Ω)
  have hPm : P.Monic := hm.map _
  have hPn : P.natDegree = n := by rw [hm.natDegree_map, hdeg]
  have hgθ : (g.map (algebraMap K Ω)).eval θ = 0 := by
    rw [eval_map_algebraMap]; exact minpoly.aeval K θ
  have hev : ‖P.eval θ‖ ≤ δ₀ ^ n / (2 * B ^ n) * B ^ n := by
    have : P.eval θ = (P - g.map (algebraMap K Ω)).eval θ := by rw [eval_sub, hgθ, sub_zero]
    rw [this]
    refine norm_eval_le_mul_max_one_pow _ ((natDegree_sub_le _ _).trans (by
      rw [hPn, (minpoly.monic hint).natDegree_map]; exact max_le le_rfl le_rfl))
      (by positivity) fun i => ?_
    rw [coeff_sub, coeff_map, coeff_map, ← map_sub, norm_algebraMap']
    exact hcoef i
  have hlt : ‖P.eval θ‖ < δ₀ ^ n := by
    refine lt_of_le_of_lt hev ?_
    rw [div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_assoc, div_self hB.ne', mul_one]
    linarith [pow_pos hδ₀ n]
  obtain ⟨θ', hθ', hclose⟩ := exists_root_norm_sub_pow_le_norm_eval (n - 1) P hPm (by omega) θ
  rw [Nat.sub_add_cancel hn0] at hclose
  have hd : ‖θ - θ'‖ < δ₀ := lt_of_pow_lt_pow_left₀ n hδ₀.le (hclose.trans_lt hlt)
  have hθ'g : aeval θ' g' = 0 := by rw [← eval_map_algebraMap]; exact hθ'
  refine ⟨θ', hθ'g, ?_⟩
  have hθ'int : IsIntegral K θ' := ⟨g', hm, by rw [← aeval_def]; exact hθ'g⟩
  set L := algebraicClosure K Ω
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have hθL : θ ∈ L := mem_algebraicClosure_iff'.2 hint
  have hθ'L : θ' ∈ L := mem_algebraicClosure_iff'.2 hθ'int
  have mθ : minpoly K (⟨θ, hθL⟩ : L) = g :=
    (minpoly.algHom_eq L.val Subtype.val_injective _).symm
  have key : (⟨θ, hθL⟩ : L) ∈ K⟮(⟨θ', hθ'L⟩ : L)⟯ := by
    refine IsKrasner.krasner (by rw [mθ]; exact hsep) (IsAlgClosed.splits _)
      ((isIntegral_algHom_iff L.val Subtype.val_injective).1 hθ'int) ?_
    intro x' hc hne
    have hroot : aeval (x' : Ω) g = 0 := by
      have h1 : minpoly K x' = g :=
        (show minpoly K (⟨θ, hθL⟩ : L) = minpoly K x' from hc).symm.trans mθ
      have h2 : minpoly K x' = minpoly K (x' : Ω) :=
        minpoly.algHom_eq L.val Subtype.val_injective _ |>.symm
      rw [← h1, h2]; exact minpoly.aeval K _
    have hxS : (x' : Ω) ∈ S := by
      rw [hSdef, Finset.mem_erase, Multiset.mem_toFinset,
        mem_roots (map_monic_ne_zero (minpoly.monic hint)), IsRoot, eval_map_algebraMap]
      exact ⟨fun h => hne (Subtype.ext h.symm), hroot⟩
    have := hS _ hxS
    change ‖θ - θ'‖ < ‖θ - (x' : Ω)‖
    linarith
  have hm2 : L.val ⟨θ, hθL⟩ ∈ (K⟮(⟨θ', hθ'L⟩ : L)⟯).map L.val :=
    (IntermediateField.mem_map _).2 ⟨_, key, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm2
  exact hm2

theorem adjoin_eq_and_natDegree_minpoly_eq_of_mem {θ t : Ω} (hθ : IsIntegral K θ) (P : K[X]) (hP : P.Monic)
    (hdeg : P.natDegree ≤ (minpoly K θ).natDegree) (ht : aeval t P = 0) (hmem : θ ∈ K⟮t⟯) :
    K⟮t⟯ = K⟮θ⟯ ∧ (minpoly K t).natDegree = (minpoly K θ).natDegree := by
  have hti : IsIntegral K t := ⟨P, hP, by rw [← aeval_def]; exact ht⟩
  haveI := IntermediateField.adjoin.finiteDimensional hti
  have hle : K⟮θ⟯ ≤ K⟮t⟯ := IntermediateField.adjoin_simple_le_iff.2 hmem
  have hmt : (minpoly K t).natDegree ≤ P.natDegree :=
    natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K t hP.ne_zero ht)
  have hfin : Module.finrank K K⟮t⟯ ≤ Module.finrank K K⟮θ⟯ := by
    rw [IntermediateField.adjoin.finrank hti, IntermediateField.adjoin.finrank hθ]; omega
  have heq := IntermediateField.eq_of_le_of_finrank_le hle hfin
  refine ⟨heq.symm, ?_⟩
  rw [← IntermediateField.adjoin.finrank hti, ← IntermediateField.adjoin.finrank hθ, heq]

end

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields
