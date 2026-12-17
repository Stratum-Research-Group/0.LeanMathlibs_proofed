import Desingularization.WeakFactorization.Fans.MidpointCentreData.MidpointCentreData
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

section
variable {κ τ : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ} {a : (Fin (m + 1) → ℤ) → ℚ} {s : ℚ}

theorem MidpointCentreData.projectionMultiplicity_insert_erase_erase_lt (hR : MultiplicityReplacementFormula) (D : MidpointCentreData κ τ v a s) (hcod : IsCodefinite κ τ) (hκd : ¬ ProjectionIndependent κ)
    {u w : Fin (m + 1) → ℤ} (hu : u ∈ τ) (hw : w ∈ κ) (hwu : w ≠ u)
    (hT : ProjectionIndependent (insert v ((κ.erase u).erase w))) : projectionMultiplicity (insert v ((κ.erase u).erase w)) < maxSubsetMultiplicity κ := by
  have hτκ := D.face_subset
  have ha0 := (D.coeff_pos_lt_one u hu).1
  have ha1 := (D.coeff_pos_lt_one u hu).2
  have hpos : 0 < s * a u := mul_pos D.scale_pos ha0
  have hlt1 : s * a u < 1 := by
    nlinarith [mul_le_mul_of_nonneg_right D.scale_le_one (le_of_lt ha0)]
  by_cases hwτ : w ∈ τ
  · obtain ⟨r, hr, x₀, hx₀, hrx₀⟩ : ∃ r : (Fin (m + 1) → ℤ) → ℚ,
        ∑ x ∈ κ, r x • toRatVec (primitivePart (projInt x)) = 0 ∧ ∃ x ∈ κ, r x ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hκd (projectionIndependent_iff_forall_sum_eq_zero.mpr fun c hc x hx => hno c hc x hx)
    have hvn : v ∉ (κ.erase u).erase w := fun h =>
      D.centre_not_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hnz : r u ≠ 0 ∨ r w ≠ 0 := by
      by_contra hzz
      push Not at hzz
      have hTi := projectionIndependent_iff_forall_sum_eq_zero.mp hT
      have hc : ∑ x ∈ insert v ((κ.erase u).erase w),
          (fun x => if x = v then (0 : ℚ) else r x) x • toRatVec (primitivePart (projInt x)) = 0 := by
        rw [Finset.sum_insert hvn]
        have hcongr : ∑ x ∈ (κ.erase u).erase w,
            (fun x => if x = v then (0 : ℚ) else r x) x • toRatVec (primitivePart (projInt x))
            = ∑ x ∈ (κ.erase u).erase w, r x • toRatVec (primitivePart (projInt x)) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxv : x ≠ v := fun h : x = v => hvn (h ▸ hx)
          simp only [if_neg hxv]
        rw [hcongr, Finset.sum_erase _ (by simp [hzz.2]), Finset.sum_erase _ (by simp [hzz.1]), hr]
        simp
      have hx₀u : x₀ ≠ u := fun h => hrx₀ (h ▸ hzz.1)
      have hx₀w : x₀ ≠ w := fun h => hrx₀ (h ▸ hzz.2)
      have hx₀T : x₀ ∈ insert v ((κ.erase u).erase w) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₀w, Finset.mem_erase.mpr ⟨hx₀u, hx₀⟩⟩)
      have h0 := hTi _ hc x₀ hx₀T
      have hx₀v : x₀ ≠ v := fun h => D.centre_not_mem (h ▸ hx₀)
      simp only [if_neg hx₀v] at h0
      exact hrx₀ h0
    have hrel : IsProjectedRelation κ r := ⟨⟨x₀, hx₀, hrx₀⟩, hr⟩
    have hsg : 0 ≤ r u * r w := by
      by_contra hneg
      push Not at hneg
      apply hcod.2.2 r hrel
      rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨u, hu, h1⟩, ⟨w, hwτ, h2⟩⟩
      · exact ⟨⟨w, hwτ, h2⟩, ⟨u, hu, h1⟩⟩
    have hT'' : ProjectionIndependent (insert v ((κ.erase w).erase u)) := by
      rw [Finset.erase_right_comm]; exact hT
    have hP1 : r w ≠ 0 → (0 : ℚ) < (projectionMultiplicity (κ.erase w) : ℚ) ∧
        (projectionMultiplicity (κ.erase w) : ℚ) ≤ (maxSubsetMultiplicity κ : ℚ) := by
      intro hrw
      have hf := D.multiplicity_formula hR hr hu hwτ hwu.symm hrw hT''
      exact ⟨by exact_mod_cast projectionMultiplicity_pos hf.1,
        by exact_mod_cast projectionMultiplicity_le_maxSubsetMultiplicity (Finset.erase_subset w κ)⟩
    have hP2 : r u ≠ 0 → (0 : ℚ) < (projectionMultiplicity (κ.erase u) : ℚ) ∧
        (projectionMultiplicity (κ.erase u) : ℚ) ≤ (maxSubsetMultiplicity κ : ℚ) := by
      intro hru
      have hf := D.multiplicity_formula hR hr hwτ hu hwu hru hT
      exact ⟨by exact_mod_cast projectionMultiplicity_pos hf.1,
        by exact_mod_cast projectionMultiplicity_le_maxSubsetMultiplicity (Finset.erase_subset u κ)⟩
    have h1 : r w ≠ 0 → (projectionMultiplicity (insert v ((κ.erase u).erase w)) : ℚ) =
        s * |a u - a w * r u / r w| * (projectionMultiplicity (κ.erase w) : ℚ) := by
      intro hrw
      have hf := (D.multiplicity_formula hR hr hu hwτ hwu.symm hrw hT'').2
      rw [Finset.erase_right_comm] at hf
      exact hf
    have h2 : r u ≠ 0 → (projectionMultiplicity (insert v ((κ.erase u).erase w)) : ℚ) =
        s * |a w - a u * r w / r u| * (projectionMultiplicity (κ.erase u) : ℚ) := fun hru =>
      (D.multiplicity_formula hR hr hwτ hu hwu hru hT).2
    have hb := D.coeff_pos_lt_one w hwτ
    have hfin := codefinite_arithmetic_bound ha0 ha1 hb.1 hb.2 D.scale_pos D.scale_le_one hsg hnz hP1 hP2 h1 h2
    exact_mod_cast hfin
  · have hτw : τ ⊆ κ.erase w := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hwτ (h ▸ hx), hτκ hx⟩
    have hsum' := D.centre_eq_sum_of_subset hτw
    have huw : u ∈ κ.erase w := Finset.mem_erase.mpr ⟨hwu.symm, hτκ hu⟩
    have hvw : v ∉ κ.erase w := fun h => D.centre_not_mem (Finset.mem_of_mem_erase h)
    have hT' : ProjectionIndependent (insert v ((κ.erase w).erase u)) := by
      rw [Finset.erase_right_comm]; exact hT
    have hiw : ProjectionIndependent (κ.erase w) :=
      (projectionIndependent_insert_erase_iff huw hvw hsum' (D.coeff_ne_zero hu)).mp hT'
    have hm := hR m (κ.erase w) u v _ hiw huw hvw hT' hsum'
    rw [if_pos hu, abs_of_pos hpos, Finset.erase_right_comm] at hm
    have hP : (0 : ℚ) < (projectionMultiplicity (κ.erase w) : ℚ) := by
      exact_mod_cast projectionMultiplicity_pos hiw
    have hle : (projectionMultiplicity (κ.erase w) : ℚ) ≤ (maxSubsetMultiplicity κ : ℚ) := by
      exact_mod_cast projectionMultiplicity_le_maxSubsetMultiplicity (Finset.erase_subset w κ)
    have hq : (projectionMultiplicity (insert v ((κ.erase u).erase w)) : ℚ) < (maxSubsetMultiplicity κ : ℚ) := by
      rw [hm]
      calc s * a u * (projectionMultiplicity (κ.erase w) : ℚ)
          < 1 * (projectionMultiplicity (κ.erase w) : ℚ) := mul_lt_mul_of_pos_right hlt1 hP
        _ ≤ (maxSubsetMultiplicity κ : ℚ) := by rw [one_mul]; exact hle
    exact_mod_cast hq

theorem MidpointCentreData.not_independent_insert_erase (D : MidpointCentreData κ τ v a s) (hκd : ¬ ProjectionIndependent κ) {u : Fin (m + 1) → ℤ} (hu : u ∈ τ) :
    ¬ ProjectionIndependent (insert v (κ.erase u)) := by
  exact fun h => hκd ((projectionIndependent_insert_erase_iff (D.face_subset hu) D.centre_not_mem
    (D.centre_eq_sum_of_subset D.face_subset) (D.coeff_ne_zero hu)).mp h)

theorem MidpointCentreData.projection_ne_zero_insert_erase (D : MidpointCentreData κ τ v a s) (u : Fin (m + 1) → ℤ) :
    ∀ w ∈ insert v (κ.erase u), projInt w ≠ 0 := by
  intro w hw
  rcases Finset.mem_insert.mp hw with h | h
  · rw [h]; exact D.projection_centre_ne_zero
  · exact D.projection_ne_zero w (Finset.mem_of_mem_erase h)

theorem MidpointCentreData.projectionMultiplicity_lt (hR : MultiplicityReplacementFormula) (D : MidpointCentreData κ τ v a s) (hcod : IsCodefinite κ τ) (hκd : ¬ ProjectionIndependent κ)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ τ)
    (hζ : LinearIndependent ℚ (fun w : ((insert v (κ.erase u) : Finset (Fin (m + 1) → ℤ)) : Set (Fin (m + 1) → ℤ)) =>
      toRatVec (w : Fin (m + 1) → ℤ)))
    {γ : Finset (Fin (m + 1) → ℤ)} (hγ : γ ⊆ insert v (κ.erase u)) (hvγ : v ∈ γ) (hγi : ProjectionIndependent γ) :
    projectionMultiplicity γ < maxSubsetMultiplicity κ := by
  have hnd := D.not_independent_insert_erase hκd hu
  obtain ⟨w, hwζ, hwγ, hiw⟩ :=
    exists_erase_projectionIndependent hζ (D.projection_ne_zero_insert_erase u) hnd hγ hγi
  have hwv : w ≠ v := fun h => hwγ (h ▸ hvγ)
  have hwκ : w ∈ κ.erase u := (Finset.mem_insert.mp hwζ).resolve_left hwv
  rw [Finset.erase_insert_of_ne (Ne.symm hwv)] at hiw
  have hlt := D.projectionMultiplicity_insert_erase_erase_lt hR hcod hκd hu (Finset.mem_of_mem_erase hwκ)
    (Finset.ne_of_mem_erase hwκ) hiw
  have hsub : γ ⊆ insert v ((κ.erase u).erase w) := by
    intro x hx
    rcases Finset.mem_insert.mp (hγ hx) with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hwγ (e ▸ hx), h⟩)
  exact lt_of_le_of_lt (multiplicity_monotone _ _ _ hsub hiw) hlt

theorem MidpointCentreData.maxSubsetMultiplicity_insert_erase_le (hR : MultiplicityReplacementFormula) (D : MidpointCentreData κ τ v a s) (hcod : IsCodefinite κ τ) (hκd : ¬ ProjectionIndependent κ)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ τ)
    (hζ : LinearIndependent ℚ (fun w : ((insert v (κ.erase u) : Finset (Fin (m + 1) → ℤ)) : Set (Fin (m + 1) → ℤ)) =>
      toRatVec (w : Fin (m + 1) → ℤ))) :
    maxSubsetMultiplicity (insert v (κ.erase u)) ≤ maxSubsetMultiplicity κ ∧ (maxSubsetMultiplicity (insert v (κ.erase u)) = maxSubsetMultiplicity κ →
      maxMultiplicityCount (insert v (κ.erase u)) ≤ 1 ∧ ProjectionIndependent (κ.erase u) ∧ projectionMultiplicity (κ.erase u) = maxSubsetMultiplicity κ) := by
  have hemp : ProjectionIndependent (∅ : Finset (Fin (m + 1) → ℤ)) :=
    projectionIndependent_iff_forall_sum_eq_zero.mpr (fun c _ x hx => by simp at hx)
  have hpos0 : 0 < maxSubsetMultiplicity κ :=
    lt_of_lt_of_le (projectionMultiplicity_pos hemp)
      (projectionMultiplicity_le_maxSubsetMultiplicity (Finset.empty_subset κ))
  have key : ∀ σ ⊆ insert v (κ.erase u), v ∈ σ → projectionMultiplicity σ < maxSubsetMultiplicity κ := by
    intro σ hσ hvσ
    by_cases hσi : ProjectionIndependent σ
    · exact D.projectionMultiplicity_lt hR hcod hκd hu hζ hσ hvσ hσi
    · rw [projectionMultiplicity_eq_zero_of_not_independent hσi]
      exact hpos0
  have hsubκ : ∀ σ ⊆ insert v (κ.erase u), v ∉ σ → σ ⊆ κ.erase u := by
    intro σ hσ hvσ x hx
    rcases Finset.mem_insert.mp (hσ hx) with h | h
    · exact absurd (h ▸ hx) hvσ
    · exact h
  have hle_all : ∀ σ ⊆ insert v (κ.erase u), projectionMultiplicity σ ≤ maxSubsetMultiplicity κ := by
    intro σ hσ
    by_cases hvσ : v ∈ σ
    · exact (key σ hσ hvσ).le
    · exact projectionMultiplicity_le_maxSubsetMultiplicity ((hsubκ σ hσ hvσ).trans (Finset.erase_subset u κ))
  have hle : maxSubsetMultiplicity (insert v (κ.erase u)) ≤ maxSubsetMultiplicity κ := by
    show (insert v (κ.erase u)).powerset.sup projectionMultiplicity ≤ _
    exact Finset.sup_le (fun σ hσ => hle_all σ (Finset.mem_powerset.mp hσ))
  have heqσ : ∀ σ ⊆ insert v (κ.erase u), projectionMultiplicity σ = maxSubsetMultiplicity κ →
      v ∉ σ ∧ ProjectionIndependent σ := by
    intro σ hσ he
    refine ⟨fun hvσ => (key σ hσ hvσ).ne he, ?_⟩
    by_contra hni
    rw [projectionMultiplicity_eq_zero_of_not_independent hni] at he
    omega
  refine ⟨hle, fun heq => ?_⟩
  obtain ⟨σ, hσmem, hσeq⟩ := Finset.exists_mem_eq_sup (insert v (κ.erase u)).powerset
    ⟨∅, Finset.empty_mem_powerset _⟩ projectionMultiplicity
  have hσ : σ ⊆ insert v (κ.erase u) := Finset.mem_powerset.mp hσmem
  have hσh : projectionMultiplicity σ = maxSubsetMultiplicity κ := by
    rw [← hσeq]; exact heq
  obtain ⟨hvσ, hσi⟩ := heqσ σ hσ hσh
  have hσu : σ ⊆ κ.erase u := hsubκ σ hσ hvσ
  have hiu : ProjectionIndependent (κ.erase u) := by
    obtain ⟨w, hwζ, hwσ, hiw⟩ := exists_erase_projectionIndependent hζ
      (D.projection_ne_zero_insert_erase u) (D.not_independent_insert_erase hκd hu) hσ hσi
    by_cases hwv : w = v
    · rw [hwv, Finset.erase_insert (fun h => D.centre_not_mem (Finset.mem_of_mem_erase h))] at hiw
      exact hiw
    · exfalso
      have hwκ : w ∈ κ.erase u := (Finset.mem_insert.mp hwζ).resolve_left hwv
      rw [Finset.erase_insert_of_ne (Ne.symm hwv)] at hiw
      have hlt := D.projectionMultiplicity_insert_erase_erase_lt hR hcod hκd hu
        (Finset.mem_of_mem_erase hwκ) (Finset.ne_of_mem_erase hwκ) hiw
      have hsub : σ ⊆ insert v ((κ.erase u).erase w) := fun x hx =>
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hwσ (h ▸ hx), hσu hx⟩)
      have hmono := multiplicity_monotone _ _ _ hsub hiw
      omega
  have hmu : projectionMultiplicity (κ.erase u) = maxSubsetMultiplicity κ := by
    apply le_antisymm (projectionMultiplicity_le_maxSubsetMultiplicity (Finset.erase_subset u κ))
    rw [← hσh]
    exact multiplicity_monotone _ _ _ hσu hiu
  refine ⟨?_, hiu, hmu⟩
  have hall : ∀ γ ∈ (maximalIndependentSubsets (insert v (κ.erase u))).filter
      (fun γ => projectionMultiplicity γ = maxSubsetMultiplicity (insert v (κ.erase u))), γ = κ.erase u := by
    intro γ hγ
    rw [Finset.mem_filter] at hγ
    obtain ⟨hγmax, hγm⟩ := hγ
    unfold maximalIndependentSubsets at hγmax
    rw [Finset.mem_filter, Finset.mem_powerset] at hγmax
    obtain ⟨hγζ, -, hγmaxl⟩ := hγmax
    rw [heq] at hγm
    obtain ⟨hvγ, -⟩ := heqσ γ hγζ hγm
    have hγu := hsubκ γ hγζ hvγ
    by_contra hne
    exact hγmaxl (κ.erase u) (Finset.mem_powerset.mpr (Finset.subset_insert _ _))
      (Finset.ssubset_iff_subset_ne.mpr ⟨hγu, hne⟩) hiu
  unfold maxMultiplicityCount
  rw [Finset.card_le_one]
  intro γ₁ h₁ γ₂ h₂
  rw [hall γ₁ h₁, hall γ₂ h₂]

end

def leadingLex (h : ℕ) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ := toLex (h, toLex ((0 : ℕ), toLex ((0 : ℕ), (0 : ℕ))))

theorem toLex_triple_zero_le (x y z : ℕ) : toLex ((0 : ℕ), toLex ((0 : ℕ), (0 : ℕ))) ≤ toLex (x, toLex (y, z)) := by
  rw [Prod.Lex.toLex_le_toLex]
  rcases Nat.eq_zero_or_pos x with hx | hx
  · right
    refine ⟨hx.symm, ?_⟩
    show toLex ((0 : ℕ), (0 : ℕ)) ≤ toLex (y, z)
    rw [Prod.Lex.toLex_le_toLex]
    rcases Nat.eq_zero_or_pos y with hy | hy
    · right; exact ⟨hy.symm, Nat.zero_le z⟩
    · left; exact hy
  · left; exact hx

theorem coneInvariant_eq_leadingLex {ζ : Finset (Fin (m + 1) → ℤ)} (h : maxMultiplicityCount ζ ≤ 1) : coneInvariant ζ = leadingLex (maxSubsetMultiplicity ζ) := by
  simp [coneInvariant, leadingLex, h]

theorem leadingLex_le_coneInvariant (κ : Finset (Fin (m + 1) → ℤ)) : leadingLex (maxSubsetMultiplicity κ) ≤ coneInvariant κ := by
  rw [Prod.Lex.le_iff]
  right
  exact ⟨rfl, toLex_triple_zero_le _ _ _⟩

theorem coneInvariant_lt_of_maxSubsetMultiplicity_lt {ζ κ : Finset (Fin (m + 1) → ℤ)} (h : maxSubsetMultiplicity ζ < maxSubsetMultiplicity κ) : coneInvariant ζ < coneInvariant κ := by
  rw [Prod.Lex.lt_iff]
  left
  exact h

theorem maxMultiplicityCount_le_one_of_eq_leadingLex {κ : Finset (Fin (m + 1) → ℤ)} (h : coneInvariant κ = leadingLex (maxSubsetMultiplicity κ)) : maxMultiplicityCount κ ≤ 1 := by
  by_contra hc
  simp [coneInvariant, leadingLex, hc] at h

section
variable {κ τ : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ} {a : (Fin (m + 1) → ℤ) → ℚ} {s : ℚ}

theorem MidpointCentreData.coneInvariant_insert_erase_le (hR : MultiplicityReplacementFormula) (D : MidpointCentreData κ τ v a s) (hcod : ¬ ProjectionIndependent κ → IsCodefinite κ τ)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ τ)
    (hζ : LinearIndependent ℚ (fun w : ((insert v (κ.erase u) : Finset (Fin (m + 1) → ℤ)) : Set (Fin (m + 1) → ℤ)) =>
      toRatVec (w : Fin (m + 1) → ℤ))) :
    coneInvariant (insert v (κ.erase u)) ≤ coneInvariant κ ∧ (coneInvariant (insert v (κ.erase u)) = coneInvariant κ →
      ¬ ProjectionIndependent κ ∧ maxMultiplicityCount κ ≤ 1 ∧ κ.erase u ∈ (maximalIndependentSubsets κ).filter (fun γ => projectionMultiplicity γ = maxSubsetMultiplicity κ)) := by
  by_cases hκi : ProjectionIndependent κ
  · obtain ⟨hζi, hmul⟩ := D.insert_erase_independent hR hκi hu
    have hpos := projectionMultiplicity_pos hκi
    have ha0 := (D.coeff_pos_lt_one u hu).1
    have ha1 := (D.coeff_pos_lt_one u hu).2
    have hlt1 : s * a u < 1 := by
      nlinarith [mul_le_mul_of_nonneg_right D.scale_le_one (le_of_lt ha0)]
    have hltm : projectionMultiplicity (insert v (κ.erase u)) < projectionMultiplicity κ := by
      have hq : (projectionMultiplicity (insert v (κ.erase u)) : ℚ) < (projectionMultiplicity κ : ℚ) := by
        rw [hmul]
        have hp : (0 : ℚ) < (projectionMultiplicity κ : ℚ) := by exact_mod_cast hpos
        calc s * a u * (projectionMultiplicity κ : ℚ) < 1 * (projectionMultiplicity κ : ℚ) :=
              mul_lt_mul_of_pos_right hlt1 hp
          _ = (projectionMultiplicity κ : ℚ) := one_mul _
      exact_mod_cast hq
    have hlt : maxSubsetMultiplicity (insert v (κ.erase u)) < maxSubsetMultiplicity κ :=
      lt_of_le_of_lt (maxSubsetMultiplicity_le_projectionMultiplicity hζi)
        (lt_of_lt_of_le hltm (projectionMultiplicity_le_maxSubsetMultiplicity (Finset.Subset.refl κ)))
    have hcl := coneInvariant_lt_of_maxSubsetMultiplicity_lt hlt
    exact ⟨hcl.le, fun he => absurd he (ne_of_lt hcl)⟩
  · have hc := hcod hκi
    obtain ⟨hle, heq⟩ := D.maxSubsetMultiplicity_insert_erase_le hR hc hκi hu hζ
    rcases lt_or_eq_of_le hle with hlt | he
    · have hcl := coneInvariant_lt_of_maxSubsetMultiplicity_lt hlt
      exact ⟨hcl.le, fun h => absurd h (ne_of_lt hcl)⟩
    · obtain ⟨hcnt, hiu, hmu⟩ := heq he
      have hζl := coneInvariant_eq_leadingLex hcnt
      rw [he] at hζl
      refine ⟨by rw [hζl]; exact leadingLex_le_coneInvariant κ, fun h => ?_⟩
      have hκl : coneInvariant κ = leadingLex (maxSubsetMultiplicity κ) := by rw [← h, hζl]
      have hcκ := maxMultiplicityCount_le_one_of_eq_leadingLex hκl
      refine ⟨hκi, hcκ, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hmu⟩
      unfold maximalIndependentSubsets
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.erase_subset u κ, hiu, fun γ' hγ' hss => ?_⟩
      rw [Finset.mem_powerset] at hγ'
      have hγκ : γ' = κ := by
        apply Finset.Subset.antisymm hγ'
        intro x hx
        by_cases hxu : x = u
        · obtain ⟨y, hyγ, hyn⟩ := Finset.exists_of_ssubset hss
          have hyu : y = u := by
            by_contra hyu
            exact hyn (Finset.mem_erase.mpr ⟨hyu, hγ' hyγ⟩)
          rw [hxu, ← hyu]
          exact hyγ
        · exact hss.1 (Finset.mem_erase.mpr ⟨hxu, hx⟩)
      rw [hγκ]
      exact hκi

end

end Desingularization.WeakFactorization.Fans
