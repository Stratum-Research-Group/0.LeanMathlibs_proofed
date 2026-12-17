import Desingularization.CompleteValuedFields.LinearPartSeminorm

open scoped NNReal
universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

section
variable {P : Type u} [Field P] {n : ℕ}

noncomputable def monomialSpan (S : Finset (Fin n →₀ ℕ)) : Submodule P (MvPowerSeries (Fin n) P) :=
  Submodule.span P (Set.range fun j : Fin S.card => (monomial (S.equivFin.symm j) 1 : MvPowerSeries (Fin n) P))

lemma coeff_eq_zero_of_mem_monomialSpan {S : Finset (Fin n →₀ ℕ)} {f : MvPowerSeries (Fin n) P} (hf : f ∈ monomialSpan S)
    (J : Fin n →₀ ℕ) (hJ : J ∉ S) : coeff J f = 0 := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [coeff_monomial, if_neg]
    intro h; apply hJ; rw [h]; exact (S.equivFin.symm j).2
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [coeff_smul, hx, mul_zero]

lemma mem_monomialSpan_of_coeff_eq_zero {S : Finset (Fin n →₀ ℕ)} {f : MvPowerSeries (Fin n) P}
    (hf : ∀ J, J ∉ S → coeff J f = 0) : f ∈ monomialSpan S := by
  classical
  have : f = ∑ I ∈ S, coeff I f • (monomial I 1 : MvPowerSeries (Fin n) P) := by
    ext J
    simp only [map_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hf J h
  rw [this]
  refine Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (Submodule.subset_span ⟨S.equivFin ⟨I, hI⟩, ?_⟩)
  simp

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {v : Valuation K ℝ≥0} {n : ℕ} {Θ : K →ₐ[k] MvPowerSeries (Fin n) P} {p : ℕ}

variable (hX : HasUnitCostCoordinatePresentation v Θ) (hp : 2 ≤ p) (hP : Desingularization.AbsorbingWords.SphericallyComplete P)
include hX hp hP

lemma exists_best_approx_monomialSpan (N : ℕ) (S : Finset (Fin n →₀ ℕ)) (x0 : MvPowerSeries (Fin n) P) :
    ∃ s₀ ∈ monomialSpan S, ∀ s ∈ monomialSpan S, truncTensorSeminorm v Θ p N (x0 - s₀) ≤ truncTensorSeminorm v Θ p N (x0 - s) :=
  exists_mem_forall_le_of_isSphericallyCompleteOn (isUltrametricSeminorm_truncTensorSeminorm hX N) _ (isSphericallyCompleteOn_span hP (isUltrametricSeminorm_truncTensorSeminorm hX N) _ _) x0

omit hX hp hP in
lemma apply_le_degree (J : Fin n →₀ ℕ) (i : Fin n) : J i ≤ J.degree := by
  classical
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

omit hX hp hP in
lemma coeff_sum_smul_X (x : Fin n → P) (J : Fin n →₀ ℕ) :
    coeff J (∑ l, x l • X l : MvPowerSeries (Fin n) P) =
      ∑ l, if J = Finsupp.single l 1 then x l else 0 := by
  classical
  simp only [map_sum, coeff_smul, coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero]

omit hX hp hP in
lemma coeff_single_sum_smul_X (x : Fin n → P) (l : Fin n) :
    coeff (Finsupp.single l 1) (∑ l, x l • X l : MvPowerSeries (Fin n) P) = x l := by
  classical
  rw [coeff_sum_smul_X, Finset.sum_eq_single l]
  · simp
  · intro b _ hb; rw [if_neg]
    intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

omit hX hp hP in
lemma coeff_sum_smul_X_of_ne_single (x : Fin n → P) (J : Fin n →₀ ℕ) (hJ : ∀ l, J ≠ Finsupp.single l 1) :
    coeff J (∑ l, x l • X l : MvPowerSeries (Fin n) P) = 0 := by
  rw [coeff_sum_smul_X]; exact Finset.sum_eq_zero fun l _ => if_neg (hJ l)

lemma exists_lift_level_one_of_linearPartSeminorm_le_one (x : Fin n → P) (hx : linearPartSeminorm v Θ p x ≤ 1) :
    ∃ g : MvPowerSeries (Fin n) P, constantCoeff g = 0 ∧ (∀ l, coeff (Finsupp.single l 1) g = x l) ∧
      (∀ J, ¬ IsInBox p 1 J → coeff J g = 0) ∧ truncTensorSeminorm v Θ p 1 g ≤ 1 := by
  classical
  set S := (boxExponents p 1 n).filter (fun I => 2 ≤ I.degree)
  set x0 : MvPowerSeries (Fin n) P := ∑ l, x l • X l
  have hnotS : ∀ J, J ∉ S → ¬ IsInBox p 1 J ∨ J.degree < 2 := by
    intro J hJ
    simp only [S, Finset.mem_filter, mem_boxExponents, not_and_or, not_le] at hJ
    exact hJ
  obtain ⟨s₀, hs₀, hmin⟩ := exists_best_approx_monomialSpan hX hp hP 1 S x0
  have h0S : (0 : Fin n →₀ ℕ) ∉ S := by simp [S]
  have hlS : ∀ l, Finsupp.single l 1 ∉ S := fun l => by simp [S, Finsupp.degree_single]
  refine ⟨truncBox p 1 (x0 - s₀), ?_, fun l => ?_, fun J hJ => ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_truncBox, if_pos (isInBox_zero (by omega) 1), map_sub,
      coeff_eq_zero_of_mem_monomialSpan hs₀ 0 h0S, sub_zero,
      coeff_sum_smul_X_of_ne_single x 0 (fun l h => by have := congrArg Finsupp.degree h; simp at this)]
  · rw [coeff_truncBox, if_pos (isInBox_one_single hp l), map_sub, coeff_eq_zero_of_mem_monomialSpan hs₀ _ (hlS l), sub_zero,
      coeff_single_sum_smul_X]
  · rw [coeff_truncBox, if_neg hJ]
  · rw [truncTensorSeminorm_congr hX (coeffEqOnBox_truncBox p 1 _)]
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨hc0, f, hf, hf0, hf1⟩ := mem_linearPartCosts_of_linearPartSeminorm_lt hX hp (lt_of_le_of_lt hx hc)
    have hs : x0 - truncBox p 1 f ∈ monomialSpan S := by
      refine mem_monomialSpan_of_coeff_eq_zero fun J hJ => ?_
      rw [map_sub, coeff_truncBox]
      rcases hnotS J hJ with hb | hd
      · rw [if_neg hb, sub_zero]
        exact coeff_sum_smul_X_of_ne_single x J (fun l h => hb (h ▸ isInBox_one_single hp l))
      · have hbx : IsInBox p 1 J := fun i => by
          have := apply_le_degree J i
          rw [pow_one]; omega
        rw [if_pos hbx]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h0 | h1
        · have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
          subst this
          rw [coeff_sum_smul_X_of_ne_single x 0 (fun l h => by have := congrArg Finsupp.degree h; simp at this),
            coeff_zero_eq_constantCoeff_apply, hf0, sub_zero]
        · obtain ⟨l, rfl⟩ := eq_single_of_degree_eq_one J h1
          rw [coeff_single_sum_smul_X, hf1, sub_self]
    calc truncTensorSeminorm v Θ p 1 (x0 - s₀) ≤ truncTensorSeminorm v Θ p 1 (x0 - (x0 - truncBox p 1 f)) := hmin _ hs
      _ = truncTensorSeminorm v Θ p 1 f := by rw [sub_sub_cancel]; exact truncTensorSeminorm_congr hX (coeffEqOnBox_truncBox p 1 f)
      _ ≤ c := truncTensorSeminorm_le hc0 hf

lemma exists_succ_level_extension_of_truncTensorSeminorm_le (N : ℕ) (g : MvPowerSeries (Fin n) P) (hsupp : ∀ J, ¬ IsInBox p N J → coeff J g = 0)
    (hnu : truncTensorSeminorm v Θ p N g ≤ 1) :
    ∃ g' : MvPowerSeries (Fin n) P, CoeffEqOnBox p N g' g ∧ (∀ J, ¬ IsInBox p (N + 1) J → coeff J g' = 0) ∧
      truncTensorSeminorm v Θ p (N + 1) g' ≤ 1 := by
  classical
  set S := (boxExponents p (N + 1) n).filter (fun I => ¬ IsInBox p N I)
  obtain ⟨s₀, hs₀, hmin⟩ := exists_best_approx_monomialSpan hX hp hP (N + 1) S g
  have hmono : ∀ J : Fin n →₀ ℕ, IsInBox p N J → IsInBox p (N + 1) J := fun J hJ i =>
    lt_of_lt_of_le (hJ i) (Nat.pow_le_pow_right (by omega : p > 0) (Nat.le_succ N))
  refine ⟨truncBox p (N + 1) (g - s₀), fun J hJ => ?_, fun J hJ => ?_, ?_⟩
  · rw [coeff_truncBox, if_pos (hmono J hJ), map_sub, coeff_eq_zero_of_mem_monomialSpan hs₀ J (by simp [S, hJ]), sub_zero]
  · rw [coeff_truncBox, if_neg hJ]
  · rw [truncTensorSeminorm_congr hX (coeffEqOnBox_truncBox p (N + 1) _)]
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have hc0 : 0 ≤ c := by linarith
    obtain ⟨r, h, a, hcost, he⟩ := hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (lt_of_le_of_lt hnu hc)
    set F := ∑ s, a s • Θ (h s)
    have hs : g - truncBox p (N + 1) F ∈ monomialSpan S := by
      refine mem_monomialSpan_of_coeff_eq_zero fun J hJ => ?_
      rw [map_sub, coeff_truncBox]
      by_cases hb : IsInBox p N J
      · rw [if_pos (hmono J hb), he J hb, sub_self]
      · have hb' : ¬ IsInBox p (N + 1) J := fun h' => hJ (by simp [S, mem_boxExponents, h', hb])
        rw [if_neg hb', hsupp J hb, sub_zero]
    calc truncTensorSeminorm v Θ p (N + 1) (g - s₀) ≤ truncTensorSeminorm v Θ p (N + 1) (g - (g - truncBox p (N + 1) F)) := hmin _ hs
      _ = truncTensorSeminorm v Θ p (N + 1) F := by rw [sub_sub_cancel]; exact truncTensorSeminorm_congr hX (coeffEqOnBox_truncBox _ _ F)
      _ ≤ c := truncTensorSeminorm_le hc0 ⟨r, h, a, hcost, CoeffEqOnBox.refl _ _ _⟩

theorem exists_lift_of_linearPartSeminorm_le_one (x : Fin n → P) (hx : linearPartSeminorm v Θ p x ≤ 1) :
    ∃ E : MvPowerSeries (Fin n) P, constantCoeff E = 0 ∧
      (∀ l, coeff (Finsupp.single l 1) E = x l) ∧ ∀ N, truncTensorSeminorm v Θ p N E ≤ 1 := by
  classical
  obtain ⟨g₀, hg0c, hg0l, hg0s, hg0n⟩ := exists_lift_level_one_of_linearPartSeminorm_le_one hX hp hP x hx
  let good : ℕ → MvPowerSeries (Fin n) P → Prop := fun j g =>
    (∀ J, ¬ IsInBox p (j + 1) J → coeff J g = 0) ∧ truncTensorSeminorm v Θ p (j + 1) g ≤ 1
  have hstep : ∀ j g, good j g → ∃ g', CoeffEqOnBox p (j + 1) g' g ∧ good (j + 1) g' := fun j g hg => by
    obtain ⟨g', h1, h2, h3⟩ := exists_succ_level_extension_of_truncTensorSeminorm_le hX hp hP (j + 1) g hg.1 hg.2
    exact ⟨g', h1, h2, h3⟩
  let nxt : ℕ → MvPowerSeries (Fin n) P → MvPowerSeries (Fin n) P := fun j g =>
    if h : good j g then Classical.choose (hstep j g h) else g
  let sq' : ℕ → MvPowerSeries (Fin n) P := fun j => Nat.rec g₀ (fun j g => nxt j g) j
  have hsq0 : sq' 0 = g₀ := rfl
  have hsqS : ∀ j, sq' (j + 1) = nxt j (sq' j) := fun j => rfl
  have hinv : ∀ j, good j (sq' j) ∧ CoeffEqOnBox p (j + 1) (sq' (j + 1)) (sq' j) := by
    intro j
    induction j with
    | zero =>
      have hg : good 0 (sq' 0) := ⟨fun J hJ => hg0s J hJ, hg0n⟩
      refine ⟨hg, ?_⟩
      rw [hsqS]; simp only [nxt, dif_pos hg]; exact (Classical.choose_spec (hstep 0 _ hg)).1
    | succ j ih =>
      have hg : good (j + 1) (sq' (j + 1)) := by
        rw [hsqS]; simp only [nxt, dif_pos ih.1]; exact (Classical.choose_spec (hstep j _ ih.1)).2
      refine ⟨hg, ?_⟩
      rw [hsqS (j + 1)]; simp only [nxt, dif_pos hg]; exact (Classical.choose_spec (hstep _ _ hg)).1
  have hchain : ∀ j j', j ≤ j' → CoeffEqOnBox p (j + 1) (sq' j') (sq' j) := by
    intro j j' hjj
    induction j', hjj using Nat.le_induction with
    | base => exact CoeffEqOnBox.refl _ _ _
    | succ j' hj ih =>
      exact ((hinv j').2.mono (by omega) (by omega)).trans ih
  let E : MvPowerSeries (Fin n) P := fun I => coeff I (sq' I.degree)
  have hE : ∀ j, CoeffEqOnBox p (j + 1) E (sq' j) := by
    intro j I hI
    show coeff I (sq' I.degree) = coeff I (sq' j)
    rcases le_total I.degree j with h | h
    · exact (hchain I.degree j h I (isInBox_degree_add_one p hp I)).symm
    · exact (hchain j I.degree h I hI)
  refine ⟨E, ?_, fun l => ?_, fun N => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hE 0 0 (isInBox_zero (by omega) 1), hsq0,
      coeff_zero_eq_constantCoeff_apply, hg0c]
  · rw [hE 0 _ (isInBox_one_single hp l), hsq0, hg0l]
  · calc truncTensorSeminorm v Θ p N E ≤ truncTensorSeminorm v Θ p (N + 1) E := truncTensorSeminorm_mono hX (by omega) (Nat.le_succ N) E
      _ = truncTensorSeminorm v Θ p (N + 1) (sq' N) := truncTensorSeminorm_congr hX (hE N)
      _ ≤ 1 := (hinv N).1.2

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
