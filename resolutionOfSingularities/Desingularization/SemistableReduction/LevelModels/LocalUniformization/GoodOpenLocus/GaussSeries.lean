import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTuple
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.GaussSeriesNorm
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = (a - b) + b := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

theorem norm_coeff_mul_le_norm_eval_of_mem_closure {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr : ∀ i, 0 < r i) (q : MvPolynomial (Fin m) Ω)
    (hq : ∀ d, q.coeff d ∈ closure (L : Set Ω)) (d : Fin m →₀ ℕ) :
    ‖q.coeff d‖ * ‖∏ i, b i ^ d i‖ ≤ ‖eval b q‖ := by
  classical
  have hbn := (norm_le_norm_eval₂_of_isGaussTuple hG).1
  have hpos : ∀ e : Fin m →₀ ℕ, 0 < ‖∏ i, b i ^ e i‖ := fun e => by
    rw [norm_prod]
    exact Finset.prod_pos fun i _ => by rw [norm_pow, hbn]; exact pow_pos (by exact_mod_cast hr i) _
  by_cases h0 : q.coeff d = 0
  · rw [h0, norm_zero, zero_mul]; exact norm_nonneg _
  have hd : d ∈ q.support := mem_support_iff.2 h0
  set M := ‖q.coeff d‖ * ‖∏ i, b i ^ d i‖ with hMdef
  have hM : 0 < M := mul_pos (norm_pos_iff.2 h0) (hpos d)
  have hc : ∀ e, ∃ c ∈ L, ‖q.coeff e - c‖ * ‖∏ i, b i ^ e i‖ < M := fun e => by
    obtain ⟨c, hcL, hlt⟩ := Metric.mem_closure_iff.1 (hq e) (M / ‖∏ i, b i ^ e i‖) (div_pos hM (hpos e))
    refine ⟨c, hcL, ?_⟩
    rw [dist_eq_norm] at hlt
    rwa [lt_div_iff₀ (hpos e)] at hlt
  choose c hcL hclt using hc
  let q' : MvPolynomial (Fin m) L := ∑ e ∈ q.support, monomial e (⟨c e, hcL e⟩ : L)
  have hq'd : ((q'.coeff d : L) : Ω) = c d := by
    simp only [q', coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' q.support d, if_pos hd]
  have hev' : eval₂ (L.val : L →+* Ω) b q' = ∑ e ∈ q.support, c e * ∏ i, b i ^ e i := by
    simp only [q', eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
    rfl
  have hev : eval b q = eval₂ (L.val : L →+* Ω) b q' + ∑ e ∈ q.support, (q.coeff e - c e) * ∏ i, b i ^ e i := by
    rw [hev', ← Finset.sum_add_distrib, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hsmall : ‖∑ e ∈ q.support, (q.coeff e - c e) * ∏ i, b i ^ e i‖ < M := by
    obtain ⟨i, hi, hle⟩ :=
      IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨d, hd⟩ (fun e => (q.coeff e - c e) * ∏ i, b i ^ e i)
    exact hle.trans_lt (by rw [norm_mul]; exact hclt i)
  have hcd : ‖c d‖ = ‖q.coeff d‖ := by
    have h1 : ‖q.coeff d - c d‖ < ‖q.coeff d‖ := by
      have := hclt d
      rw [hMdef] at this
      exact lt_of_mul_lt_mul_right this (norm_nonneg _)
    exact norm_eq_of_norm_sub_lt (by rwa [norm_sub_rev])
  have hG' := (norm_le_norm_eval₂_of_isGaussTuple hG).2 q' d
  have hbig : M ≤ ‖eval₂ (L.val : L →+* Ω) b q'‖ := by
    rw [hMdef, ← hcd, ← hq'd]; exact hG'
  rw [hev, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)]
  exact le_max_of_le_left hbig

noncomputable def laurentMonomial {M : ℕ} (x : Fin M → Ω) (e : Fin M → ℤ) : Ω := ∏ l, x l ^ e l

theorem laurentMonomial_ne_zero {M : ℕ} {x : Fin M → Ω} (hx : ∀ l, x l ≠ 0) (e : Fin M → ℤ) : laurentMonomial x e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hx l)

theorem laurentMonomial_add {M : ℕ} {x : Fin M → Ω} (hx : ∀ l, x l ≠ 0) (e e' : Fin M → ℤ) :
    laurentMonomial x (e + e') = laurentMonomial x e * laurentMonomial x e' := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

theorem laurentMonomial_natCast {M : ℕ} (x : Fin M → Ω) (d : Fin M → ℕ) : laurentMonomial x (fun l => (d l : ℤ)) = ∏ l, x l ^ d l := by
  simp only [laurentMonomial, zpow_natCast]

theorem norm_term_le_norm_sum_of_hasSum {L : IntermediateField k Ω} {M : ℕ} {x : Fin M → Ω} {r : Fin M → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val x r) (hr : ∀ i, 0 < r i) {α G : Type*} [Fintype α]
    (c : α → G → Ω) (e : α → G → Fin M → ℤ) (hc : ∀ a g, c a g ∈ closure (L : Set Ω))
    (ht : ∀ a, Tendsto (fun g => c a g * laurentMonomial x (e a g)) cofinite (𝓝 0))
    (s : α → Ω) (hs : ∀ a, HasSum (fun g => c a g * laurentMonomial x (e a g)) (s a)) (a₀ : α) (g₀ : G)
    (hu : ∀ a g, e a g = e a₀ g₀ → (a, g) ≠ (a₀, g₀) → c a g = 0) :
    ‖c a₀ g₀ * laurentMonomial x (e a₀ g₀)‖ ≤ ‖∑ a, s a‖ := by
  classical
  have hbn := (norm_le_norm_eval₂_of_isGaussTuple hG).1
  have hx : ∀ l, x l ≠ 0 := fun l h => by
    have := hbn l; rw [h, norm_zero] at this; exact (ne_of_lt (show (0 : ℝ) < r l by exact_mod_cast hr l)) this
  set T : α → G → Ω := fun a g => c a g * laurentMonomial x (e a g) with hT
  set Mv := ‖T a₀ g₀‖ with hMv
  rcases (norm_nonneg (T a₀ g₀)).eq_or_lt with h0 | hMpos
  · rw [hMv, ← h0]; exact norm_nonneg _
  have hfin : ∀ a, Set.Finite {g | ¬ ‖T a g‖ < Mv / 2} := fun a => by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 (ht a)).eventually (gt_mem_nhds (half_pos hMpos))
    exact Filter.eventually_cofinite.1 this
  let F : α → Finset G := fun a => (hfin a).toFinset
  have hF : ∀ a g, g ∈ F a ↔ ¬ ‖T a g‖ < Mv / 2 := fun a g => by simp [F]
  have hg₀ : g₀ ∈ F a₀ := (hF a₀ g₀).2 (by rw [← hMv]; linarith)
  have htail : ∀ a, ‖s a - ∑ g ∈ F a, T a g‖ ≤ Mv / 2 := fun a => by
    have h1 : HasSum (fun g => if g ∈ F a then T a g else 0) (∑ g ∈ F a, T a g) := by
      convert hasSum_sum_of_ne_finset_zero (s := F a) (f := fun g => if g ∈ F a then T a g else 0)
        (fun g hg => if_neg hg) using 1 <;>
        first | exact (Finset.sum_congr rfl fun g hg => if_pos hg).symm | infer_instance
    have h2 := (hs a).sub h1
    have hle : ∀ g, ‖T a g - (if g ∈ F a then T a g else 0)‖ ≤ Mv / 2 := fun g => by
      by_cases hg : g ∈ F a
      · rw [if_pos hg, sub_self, norm_zero]; linarith
      · rw [if_neg hg, sub_zero]; exact (not_not.1 (fun h => hg ((hF a g).2 h))).le
    have := Metric.isClosed_closedBall.mem_of_tendsto h2 (Eventually.of_forall fun S =>
      mem_closedBall_zero_iff.2 (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith)
        fun g _ => hle g))
    exact mem_closedBall_zero_iff.1 this
  set P := ∑ a, ∑ g ∈ F a, T a g with hP
  have hsplit : ∑ a, s a = P + ∑ a, (s a - ∑ g ∈ F a, T a g) := by
    rw [hP, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have htails : ‖∑ a, (s a - ∑ g ∈ F a, T a g)‖ ≤ Mv / 2 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith) fun a _ => htail a
  let D : Fin M → ℕ := fun l => ∑ a, ∑ g ∈ F a, (-(e a g l)).toNat
  have hD : ∀ a, ∀ g ∈ F a, ∀ l, 0 ≤ e a g l + D l := fun a g hg l => by
    have h1 : (-(e a g l)).toNat ≤ D l := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ g ∈ F a, (-(e a g l)).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
      exact Finset.single_le_sum (f := fun g => (-(e a g l)).toNat) (fun _ _ => Nat.zero_le _) hg
    have h2 : -(e a g l) ≤ ((-(e a g l)).toNat : ℤ) := Int.self_le_toNat _
    have h3 : (((-(e a g l)).toNat : ℕ) : ℤ) ≤ (D l : ℤ) := by exact_mod_cast h1
    linarith
  let ex : α → G → (Fin M →₀ ℕ) := fun a g => Finsupp.equivFunOnFinite.symm fun l => (e a g l + D l).toNat
  have hex : ∀ a, ∀ g ∈ F a, ∏ l, x l ^ (ex a g) l = laurentMonomial x (fun l => (D l : ℤ)) * laurentMonomial x (e a g) := by
    intro a g hg
    rw [← laurentMonomial_add hx, ← laurentMonomial_natCast]
    congr 1
    funext l
    simp only [ex, Finsupp.equivFunOnFinite_symm_apply_apply, Pi.add_apply]
    rw [Int.toNat_of_nonneg (hD a g hg l)]; ring
  have hexinj : ∀ a, ∀ g ∈ F a, ∀ a', ∀ g' ∈ F a', ex a g = ex a' g' → e a g = e a' g' := by
    intro a g hg a' g' hg' h
    funext l
    have := congrArg (fun d : Fin M →₀ ℕ => d l) h
    simp only [ex, Finsupp.equivFunOnFinite_symm_apply_apply] at this
    have h1 := Int.toNat_of_nonneg (hD a g hg l)
    have h2 := Int.toNat_of_nonneg (hD a' g' hg' l)
    rw [this] at h1
    linarith
  let q : MvPolynomial (Fin M) Ω := ∑ a, ∑ g ∈ F a, monomial (ex a g) (c a g)
  have hqe : eval x q = laurentMonomial x (fun l => (D l : ℤ)) * P := by
    simp only [q, map_sum, eval_monomial, Finsupp.prod_pow, hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g hg => ?_
    rw [hex a g hg]; simp only [hT]; ring
  let Sc : Subfield Ω := L.toSubfield.topologicalClosure
  have hqc : ∀ d, q.coeff d ∈ closure (L : Set Ω) := fun d => by
    show q.coeff d ∈ Sc
    simp only [q, coeff_sum, coeff_monomial]
    exact Subfield.sum_mem _ fun a _ => Subfield.sum_mem _ fun g _ => by
      split_ifs
      · exact hc a g
      · exact Subfield.zero_mem _
  have hq0 : q.coeff (ex a₀ g₀) = c a₀ g₀ := by
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single g₀ _ (fun h => absurd hg₀ h), if_pos rfl]
      intro g hg hne
      split_ifs with h
      · exact hu a₀ g (hexinj a₀ g hg a₀ g₀ hg₀ h) (fun h' => hne (Prod.ext_iff.1 h').2)
      · rfl
    · intro a _ hne
      refine Finset.sum_eq_zero fun g hg => ?_
      split_ifs with h
      · exact hu a g (hexinj a g hg a₀ g₀ hg₀ h) (fun h' => hne (Prod.ext_iff.1 h').1)
      · rfl
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hgauss := norm_coeff_mul_le_norm_eval_of_mem_closure hG hr q hqc (ex a₀ g₀)
  rw [hq0, hex a₀ g₀ hg₀, hqe] at hgauss
  simp only [norm_mul] at hgauss
  have hDpos : 0 < ‖laurentMonomial x (fun l => (D l : ℤ))‖ := norm_pos_iff.2 (laurentMonomial_ne_zero hx _)
  have hPM : Mv ≤ ‖P‖ := by
    have : ‖laurentMonomial x (fun l => (D l : ℤ))‖ * Mv ≤ ‖laurentMonomial x (fun l => (D l : ℤ))‖ * ‖P‖ := by
      rw [hMv, hT]; simp only [norm_mul]; linarith
    exact le_of_mul_le_mul_left this hDpos
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)]
  exact le_max_of_le_left hPM

end Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.GaussSeriesNorm
