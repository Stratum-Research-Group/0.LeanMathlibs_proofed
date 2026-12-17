import Desingularization.SemistableReduction.TaylorPolydiscs.WeightFiltration
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants

open Submodule

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {Γ : Subgroup (A ≃ₐ[κ] A)}
  {F : ℕ → Submodule κ A}

theorem exists_ne_zero_invariant_of_isUnipotentFiltration (hF : IsUnipotentFiltration Γ F) (I : Submodule κ A) (hI : ∀ g ∈ Γ, ∀ x ∈ I, g x ∈ I)
    (hne : ∃ x ∈ I, x ≠ 0) : ∃ u ∈ I, u ≠ 0 ∧ ∀ g ∈ Γ, g u = u := by
  classical
  obtain ⟨h0, -, -, hexh, hlow⟩ := hF
  have hex : ∃ w, ∃ u ∈ I, u ≠ 0 ∧ u ∈ F w := by
    obtain ⟨x, hx, hx0⟩ := hne
    obtain ⟨w, hw⟩ := hexh x
    exact ⟨w, x, hx, hx0, hw⟩
  obtain ⟨u, hu, hu0, huw⟩ := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h, h0, mem_bot] at huw
    exact hu0 huw
  obtain ⟨w', hw'⟩ : ∃ w', Nat.find hex = w' + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨u, hu, hu0, fun g hg => ?_⟩
  by_contra hne'
  have hmin := Nat.find_min hex (show w' < Nat.find hex by omega)
  apply hmin
  refine ⟨g u - u, sub_mem (hI g hg u hu) hu, sub_ne_zero.2 hne', hlow g hg w' u ?_⟩
  rw [← hw']
  exact huw

theorem exists_generators_flag_of_isUnipotentFiltration [Algebra.FiniteType κ A] (hF : IsUnipotentFiltration Γ F) :
    ∃ (N : ℕ) (a : Fin N → A), Algebra.adjoin κ (Set.range a) = ⊤ ∧
      ∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ span κ (a '' {s' | s' < s}) := by
  classical
  obtain ⟨h0, hmono, hfd, hexh, hlow⟩ := hF
  obtain ⟨T, hT⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra κ A).FG)
  choose wf hwf using hexh
  set W := T.sup wf
  have hTW : ∀ t ∈ T, t ∈ F W := fun t ht => hmono (Finset.le_sup ht) (hwf t)
  let D : ℕ → ℕ := fun w => Module.finrank κ (F w)
  let bas : ∀ w, Module.Basis (Fin (D w)) κ (F w) := fun w => Module.finBasis κ (F w)
  have hspan : ∀ w, span κ (Set.range fun i => ((bas w i : F w) : A)) = F w := fun w => by
    have := congrArg (Submodule.map (F w).subtype) (bas w).span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
    exact this
  set Dm := (Finset.range (W + 1)).sup D + 1 with hDm
  have hDw : ∀ w ≤ W, D w < Dm := fun w hw => by
    have := Finset.le_sup (f := D) (Finset.mem_range.2 (by omega : w < W + 1))
    omega
  let gf : ℕ → ℕ → A := fun w i => if h : i < D w then (bas w ⟨i, h⟩ : A) else 0
  have hgf : ∀ w i, gf w i ∈ F w := fun w i => by
    by_cases h : i < D w
    · simp only [gf, dif_pos h]
      exact (bas w ⟨i, h⟩).2
    · simp only [gf, dif_neg h]
      exact zero_mem _
  have hDpos : 0 < Dm := by omega
  let a : Fin ((W + 1) * Dm) → A := fun s => gf ((s : ℕ) / Dm) ((s : ℕ) % Dm)
  have hidx : ∀ w ≤ W, ∀ i : Fin (D w), w * Dm + i < (W + 1) * Dm := fun w hw i => by
    have h1 := hDw w hw
    have h2 := i.2
    calc w * Dm + i < w * Dm + Dm := by omega
      _ = (w + 1) * Dm := by ring
      _ ≤ (W + 1) * Dm := Nat.mul_le_mul_right _ (by omega)
  have ha : ∀ w (hw : w ≤ W) (i : Fin (D w)), a ⟨w * Dm + i, hidx w hw i⟩ = (bas w i : A) := by
    intro w hw i
    have hi : (i : ℕ) < Dm := lt_of_lt_of_le i.2 (hDw w hw).le
    have h1 : (w * Dm + i) / Dm = w := by
      rw [add_comm, Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt hi, zero_add]
    have h2 : (w * Dm + i) % Dm = i := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    show gf ((w * Dm + i) / Dm) ((w * Dm + i) % Dm) = _
    rw [h1, h2]
    simp [gf]
  have hFa : ∀ w ≤ W, F w ≤ span κ (a '' {s | (s : ℕ) < (w + 1) * Dm}) := by
    intro w hw
    rw [← hspan w, span_le]
    rintro _ ⟨i, rfl⟩
    refine subset_span ⟨⟨w * Dm + i, hidx w hw i⟩, ?_, ha w hw i⟩
    simp only [Set.mem_ofPred_eq]
    have := i.2
    have := hDw w hw
    nlinarith
  refine ⟨(W + 1) * Dm, a, ?_, ?_⟩
  · rw [eq_top_iff, ← hT]
    refine Algebra.adjoin_le fun t ht => ?_
    have := hFa W le_rfl (hTW t ht)
    exact Algebra.span_le_adjoin κ _ (span_mono (Set.image_subset_range _ _) this)
  · intro g hg s
    have hsW : (s : ℕ) / Dm ≤ W := by
      exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq s.2 (Nat.mul_comm _ _)))
    rcases Nat.eq_zero_or_pos ((s : ℕ) / Dm) with hz | hp
    · have : a s = 0 := by
        have := hgf ((s : ℕ) / Dm) ((s : ℕ) % Dm)
        rw [hz, h0, mem_bot] at this
        simp only [a, hz]
        exact this
      rw [this, map_zero, sub_zero]
      exact zero_mem _
    · obtain ⟨w', hw'⟩ : ∃ w', (s : ℕ) / Dm = w' + 1 := ⟨(s : ℕ) / Dm - 1, by omega⟩
      have hl := hlow g hg w' (a s) (by
        show gf ((s : ℕ) / Dm) ((s : ℕ) % Dm) ∈ F (w' + 1)
        rw [← hw']
        exact hgf _ _)
      refine span_mono ?_ (hFa w' (by omega) hl)
      rintro _ ⟨s', hs', rfl⟩
      refine ⟨s', ?_, rfl⟩
      simp only [Set.mem_ofPred_eq] at hs' ⊢
      have : (w' + 1) * Dm ≤ s := by
        have := Nat.div_mul_le_self (s : ℕ) Dm
        rw [hw'] at this
        exact this
      exact Fin.lt_def.2 (by omega)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants
