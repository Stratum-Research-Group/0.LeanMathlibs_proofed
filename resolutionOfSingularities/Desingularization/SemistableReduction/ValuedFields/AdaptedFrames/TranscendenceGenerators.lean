import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralSeriesReduction
open Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

section
variable {κ : Type u} [Field κ]

def IsGenerator (F : Subfield κ) {m : ℕ} (u : Fin m → κ) : Prop :=
  ∀ q : MvPolynomial (Fin m) κ, (∀ I, q.coeff I ∈ F) → MvPolynomial.eval u q = 0 → q = 0

lemma IsGenerator.eq {F : Subfield κ} {m : ℕ} {u : Fin m → κ} (hu : IsGenerator F u) {q₁ q₂ : MvPolynomial (Fin m) κ}
    (h₁ : ∀ I, q₁.coeff I ∈ F) (h₂ : ∀ I, q₂.coeff I ∈ F)
    (h : MvPolynomial.eval u q₁ = MvPolynomial.eval u q₂) : q₁ = q₂ := by
  rw [← sub_eq_zero]
  refine hu _ ?_ ?_
  · intro I
    rw [MvPolynomial.coeff_sub]
    exact F.sub_mem (h₁ I) (h₂ I)
  · rw [map_sub, h, sub_self]

lemma generates_of_algebraicIndependent (F : Subfield κ) {m : ℕ} (u : Fin m → κ) (h : AlgebraicIndependent F u) : IsGenerator F u := by
  intro q hq h0
  have hmem : q ∈ Set.range (MvPolynomial.map F.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, hq I⟩, rfl⟩
  obtain ⟨q', rfl⟩ := hmem
  have hev : MvPolynomial.aeval u q' = 0 := by
    rw [MvPolynomial.aeval_def]
    rw [MvPolynomial.eval_map] at h0
    exact h0
  have hq' : q' = 0 := h (by rw [hev, map_zero])
  rw [hq', map_zero]

lemma card_adjoin_le (F : Subfield κ) {m : ℕ} (u : Fin m → κ) :
    #(Algebra.adjoin F (Set.range u)) ≤ max #F ℵ₀ := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  have h1 : #((MvPolynomial.aeval (R := F) u).range) ≤ #(MvPolynomial (Fin m) F) :=
    Cardinal.mk_le_of_surjective (f := (MvPolynomial.aeval (R := F) u).rangeRestrict)
      (AlgHom.rangeRestrict_surjective _)
  refine h1.trans ((MvPolynomial.cardinalMk_le_max_lift).trans ?_)
  rw [Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast]
  refine max_le (max_le (le_max_left _ _) ((Cardinal.natCast_lt_aleph0 (n := m)).le.trans (le_max_right _ _)))
    (le_max_right _ _)

lemma exists_transcendental (F : Subfield κ) {m : ℕ} (u : Fin m → κ) (hF : max #F ℵ₀ < #κ) :
    ∃ x : κ, Transcendental (Algebra.adjoin F (Set.range u)) x := by
  set R := Algebra.adjoin F (Set.range u)
  have hcard : #{ x : κ // IsAlgebraic R x } < #κ := by
    refine (Algebraic.cardinalMk_le_max R κ).trans_lt
      (lt_of_le_of_lt (max_le ?_ (le_max_right _ _)) hF)
    exact card_adjoin_le F u
  by_contra h
  push Not at h
  have hEq : #{ x : κ // IsAlgebraic R x } = #κ := by
    refine Cardinal.mk_congr ⟨fun x => x.1, fun x => ⟨x, ?_⟩, fun x => rfl, fun x => rfl⟩
    have hx := h x
    rwa [Transcendental, not_not] at hx
  exact absurd hEq hcard.ne

lemma exists_algebraicIndependent (F : Subfield κ) (hF : max #F ℵ₀ < #κ) :
    ∀ m : ℕ, ∃ u : Fin m → κ, AlgebraicIndependent F u := by
  intro m
  induction m with
  | zero => exact ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨x, hx⟩ := exists_transcendental F u hF
    have h1 : AlgebraicIndependent F (fun o : Option (Fin m) => o.elim x u) :=
      (hu.option_iff_transcendental x).2 hx
    refine ⟨(fun o : Option (Fin m) => o.elim x u) ∘ (finSuccEquiv m), ?_⟩
    exact (algebraicIndependent_equiv (finSuccEquiv m)).2 h1

lemma exists_generators (F : Subfield κ) (hF : max #F ℵ₀ < #κ) (m : ℕ) : ∃ u : Fin m → κ, IsGenerator F u := by
  obtain ⟨u, hu⟩ := exists_algebraicIndependent F hF m
  exact ⟨u, generates_of_algebraicIndependent F u hu⟩

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
