import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveRelations

open Set Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u v

namespace EuclideanComposition
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (p : ℕ) [Fact p.Prime] [CharP κ p] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def elementaryColumnMatrix (i j : ι) (q : κ[X]) : ι → ι → κ[X] :=
  fun l => Pi.single l 1 + if l = i then Pi.single j q else 0

lemma additivePolyMatrixHom_elementaryColumnMatrix_apply (i j : ι) (q : κ[X]) (z : Multiplicative (ι → κ)) :
    (additivePolyMatrixHom p (elementaryColumnMatrix i j q) z).toAdd = z.toAdd + Pi.single i (evalAdditive p q (z.toAdd j)) := by
  funext l
  by_cases h : l = i
  · subst h; simp [elementaryColumnMatrix, evalCharacter_add_left, evalCharacter_single_left]
  · simp [elementaryColumnMatrix, evalCharacter_single_left, h]

lemma evalCharacter_elementaryColumnMatrix (i j : ι) (q : κ[X]) (ψ : ι → κ[X]) (z : Multiplicative (ι → κ)) :
    evalCharacter p ψ (additivePolyMatrixHom p (elementaryColumnMatrix i j q) z).toAdd =
      evalCharacter p (ψ + Pi.single j (additivePolyComp p (ψ i) q)) z.toAdd := by
  rw [additivePolyMatrixHom_elementaryColumnMatrix_apply, evalCharacter_add_right, evalCharacter_add_left, evalCharacter_single_left, evalCharacter_single_right, evalAdditive_additivePolyComp]

lemma injective_additivePolyMatrixHom_elementaryColumnMatrix {i j : ι} (h : i ≠ j) (q : κ[X]) :
    Function.Injective (additivePolyMatrixHom p (elementaryColumnMatrix i j q) : Multiplicative (ι → κ) → _) := by
  intro x y e
  have e := congrArg Multiplicative.toAdd e
  rw [additivePolyMatrixHom_elementaryColumnMatrix_apply, additivePolyMatrixHom_elementaryColumnMatrix_apply] at e
  have ej : x.toAdd j = y.toAdd j := by simpa [h.symm] using congrFun e j
  rw [ej] at e
  exact Multiplicative.toAdd.injective (add_right_cancel e)

variable (L κ) in
def ConnectedSubgroupEqDoubleAnnihilator (s : Finset ι) : Prop :=
  ∀ C : Subgroup (Multiplicative (ι → κ)),
    IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C →
    (∀ c ∈ C, ∀ k ∉ s, c.toAdd k = 0) →
    ∀ z : Multiplicative (ι → κ),
      (∀ χ : ι → κ[X], (∀ c ∈ C, evalCharacter p χ c.toAdd = 0) → evalCharacter p χ z.toAdd = 0) → z ∈ C

lemma mem_of_forall_evalCharacter_eq_zero_of_erase (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {s : Finset ι}
    (ih : ∀ i, i ∈ s → ConnectedSubgroupEqDoubleAnnihilator L κ p (s.erase i))
    (χ : ι → κ[X]) (h0 : χ ≠ 0) (hs : ∀ k ∉ s, χ k = 0)
    (C : Subgroup (Multiplicative (ι → κ)))
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (hCs : ∀ c ∈ C, ∀ k ∉ s, c.toAdd k = 0) (hχ : ∀ c ∈ C, evalCharacter p χ c.toAdd = 0)
    (z : Multiplicative (ι → κ))
    (hz : ∀ χ : ι → κ[X], (∀ c ∈ C, evalCharacter p χ c.toAdd = 0) → evalCharacter p χ z.toAdd = 0) : z ∈ C := by
  classical
  generalize hn : ∑ k, (χ k).degree.succ = n
  induction n using Nat.strong_induction_on generalizing χ C z with
  | _ n ihn =>
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 h0
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun k => χ k ≠ 0).exists_min_image
    (fun k => (χ k).degree) ⟨i₀, by simpa using hi₀⟩
  have hi : χ i ≠ 0 := by simpa using hi
  have his : i ∈ s := by by_contra h; exact hi (hs i h)
  by_cases hj : ∃ j, j ≠ i ∧ χ j ≠ 0
  · obtain ⟨j, hji, hj⟩ := hj
    obtain ⟨q, r, -, -, e, hd⟩ := exists_additivePolyComp_divisor_left p (⊤ : Subfield κ) (fun _ _ => trivial)
      (f := χ j) (b := χ i) (fun _ => trivial) (fun _ => trivial) hi
    have hd' : r.degree < (χ j).degree := hd.trans_le (hmin j (by simpa using hj))
    have e1 : ∀ k, k ≠ j → (χ - Pi.single j (additivePolyComp p (χ i) q) : ι → κ[X]) k = χ k := fun k hk => by
      simp [hk]
    have e2 : (χ - Pi.single j (additivePolyComp p (χ i) q) : ι → κ[X]) j = r := by
      simp only [Pi.sub_apply, Pi.single_eq_same]; rw [e]; ring
    refine (Subgroup.mem_map_iff_mem (injective_additivePolyMatrixHom_elementaryColumnMatrix p hji.symm q)).1
      (ihn _ ?_ (χ - Pi.single j (additivePolyComp p (χ i) q)) ?_ ?_ _ (hC.map_additivePolyMatrixHom p hinf _) ?_ ?_ _ ?_ rfl)
    · rw [← hn]
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
      · by_cases hk : k = j
        · rw [hk, e2]; exact WithBot.succ_mono hd'.le
        · rw [e1 k hk]
      · rw [e2]; exact WithBot.succ_strictMono hd'
    · exact fun h => hi (by rw [← e1 i hji.symm, h]; rfl)
    · intro k hk
      rw [e1 k (by rintro rfl; exact hj (hs _ hk)), hs k hk]
    · rintro _ ⟨c, hc, rfl⟩ k hk
      have : k ≠ i := by rintro rfl; exact hk his
      simp only [additivePolyMatrixHom_elementaryColumnMatrix_apply, Pi.add_apply, hCs c hc k hk, Pi.single_eq_of_ne this, add_zero]
    · rintro _ ⟨c, hc, rfl⟩
      rw [evalCharacter_elementaryColumnMatrix, e1 i hji.symm, sub_add_cancel, hχ c hc]
    · intro ψ hψ
      rw [evalCharacter_elementaryColumnMatrix]
      exact hz _ fun c hc => by rw [← evalCharacter_elementaryColumnMatrix]; exact hψ _ ⟨c, hc, rfl⟩
  · push Not at hj
    have e : χ = Pi.single i (χ i) := funext fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, hj k hk]
    have h1 := hC.evalCharacter_eq_zero_of_finite p hinf (Pi.single i 1) ((finite_evalAdditive_ker p hi).subset (by
      rintro _ ⟨c, hc, rfl⟩
      have := hχ c hc
      rw [e, evalCharacter_single_left] at this
      simpa [evalCharacter_single_left] using this))
    refine ih i his C hC (fun c hc k hk => ?_) z hz
    by_cases h : k = i
    · simpa [evalCharacter_single_left, h] using h1 c hc
    · exact hCs c hc k fun h' => hk (Finset.mem_erase.2 ⟨h, h'⟩)

lemma connectedSubgroupEqDoubleAnnihilator_of_not_isRkFinite (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (s : Finset ι) :
    ConnectedSubgroupEqDoubleAnnihilator L κ p s := by
  induction s using Finset.strongInduction with
  | _ s ih =>
  intro C hC hCs z hz
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  have hF := hasBoundedSupport_pi (L := L) (κ := κ) (ι := ι)
  obtain ⟨B, hB, hzB, o⟩ := exists_isConnectedOver_superset hG hF hC (isRkFinite_range_of_finite z.toAdd)
  obtain ⟨x, hx⟩ := o.exists_isGenericOver hG hF hB
  have hK : (matroidClosureField L B : Set κ) = B := (coe_matroidClosureField B).trans hB.closure_eq
  by_cases h : AlgebraicIndependent (matroidClosureField L B) fun j : s => x.toAdd j
  · obtain ⟨σ, hσ, e⟩ := exists_mem_fixingSubgroup_apply_eq_add_of_algebraicIndependent (z := fun j : s => z.toAdd j) h
      fun j => hK.symm.subset (hzB ⟨j, rfl⟩)
    rw [hK] at hσ
    have : σ • x = x * z := multiplicative_pi_ext fun k => by
      by_cases hk : k ∈ s
      · exact e ⟨k, hk⟩
      · have := hz (Pi.single k 1) fun c hc => by simp [evalCharacter_single_left, hCs c hc k hk]
        simp only [evalCharacter_single_left, evalAdditive_one] at this
        simp [hCs x hx.1 k hk, this]
    exact (C.mul_mem_cancel_left hx.1).1 (this ▸ o.smul_mem hσ hx.1)
  · obtain ⟨χ, h0, hχ⟩ := exists_additive_relation_of_not_algebraicIndependent p hinf hB o hx (fun j : s => j) h
    refine mem_of_forall_evalCharacter_eq_zero_of_erase p hinf (fun i hi => ih _ (Finset.erase_ssubset hi))
      (fun k => if h : k ∈ s then χ ⟨k, h⟩ else 0) (fun h => h0 (funext fun j => ?_))
      (fun k hk => dif_neg hk) C hC hCs (fun c hc => ?_) z hz
    · simpa using congrFun h j
    · rw [← hχ c hc, evalCharacter, evalCharacter, ← Finset.sum_subset (Finset.subset_univ s)
        (fun k _ hk => by simp [hk]), ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ => by simp

end EuclideanComposition

theorem connectedSubgroupEqZeroLocus : ConnectedSubgroupEqZeroLocus.{u, v} := by
  intro L κ _ _ _ _ p _ _ hinf ι _ C hC z hz
  classical
  exact EuclideanComposition.connectedSubgroupEqDoubleAnnihilator_of_not_isRkFinite p hinf Finset.univ C hC (by simp) _ hz

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
