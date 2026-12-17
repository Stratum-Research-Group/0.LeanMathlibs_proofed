import Mathlib
import Foliation.AllRanks.Global.Stages.TwoMaximalIdealsOneValuation
import Foliation.AllRanks.Global.Stages.ValuativeDominationStatements

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_eq_div_of_mem_locE (A : Subalgebra k E) (p : Ideal A) (hp : p.IsPrime) {z : E} (hz : z ∈ locE A p) :
    ∃ a b : A, b ∉ p ∧ z = (a : E) / (b : E) := by
  let T : Subalgebra k E :=
    { carrier := {z | ∃ a b : A, b ∉ p ∧ z = (a : E) / (b : E)}
      mul_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        refine ⟨a * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
        push_cast; rw [div_mul_div_comm]
      add_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        have hb0 : (b : E) ≠ 0 := fun h => hb (by rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]; exact p.zero_mem)
        have hd0 : (d : E) ≠ 0 := fun h => hd (by rw [Subtype.ext (h.trans (ZeroMemClass.coe_zero A).symm)]; exact p.zero_mem)
        refine ⟨a * d + b * c, b * d, fun h => (hp.mem_or_mem h).elim hb hd, ?_⟩
        push_cast
        field_simp
      algebraMap_mem' := fun c => ⟨algebraMap k A c, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩ }
  have hle : locE A p ≤ T := by
    show Desingularization.LogRegularModels.localizationAt A p ≤ T
    unfold Desingularization.LogRegularModels.localizationAt
    refine Algebra.adjoin_le ?_
    rintro _ (ha | ⟨b, hb, rfl⟩)
    · exact ⟨⟨_, ha⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  exact hle hz

theorem mem_of_mem_locE_of_dominates {S : Subalgebra k E} {M : Ideal S} [M.IsPrime] {W : ValuationSubring E}
    (hSW : ∀ s : S, (s : E) ∈ W) (hMW : ∀ s : S, s ∈ M ↔ (s : E) ∈ W.nonunits) {z : E} (hz : z ∈ locE S M) : z ∈ W := by
  obtain ⟨a, t, ht, rfl⟩ := exists_eq_div_of_mem_locE S M inferInstance hz
  have ht0 : (t : E) ≠ 0 := fun h => ht (by rw [show t = 0 from Subtype.ext h]; exact M.zero_mem)
  have htu : (t : E)⁻¹ ∈ W := by
    have h1 : (t : E) ∉ W.nonunits := fun h => ht ((hMW t).2 h)
    rw [ValuationSubring.mem_nonunits_iff_or] at h1
    push Not at h1; exact h1.2
  rw [div_eq_mul_inv]; exact W.mul_mem _ _ (hSW a) htu

theorem dominates_of_locE_eq (B S : Subalgebra k E) (Q : Ideal B) [Q.IsPrime] (M : Ideal S) [M.IsPrime] (hBS : locE B Q = locE S M)
    (W : ValuationSubring E) (hSW : ∀ s : S, (s : E) ∈ W) (hMW : ∀ s : S, s ∈ M ↔ (s : E) ∈ W.nonunits) :
    (∀ b : B, (b : E) ∈ W) ∧ ∀ b : B, b ∈ Q ↔ (b : E) ∈ W.nonunits := by
  have hBloc : ∀ b : B, (b : E) ∈ locE B Q := fun b => Algebra.subset_adjoin (Or.inl b.2)
  have hinv : ∀ b : B, b ∉ Q → (b : E)⁻¹ ∈ locE B Q := fun b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hBW : ∀ b : B, (b : E) ∈ W := fun b => mem_of_mem_locE_of_dominates hSW hMW (hBS ▸ hBloc b)
  refine ⟨hBW, fun b => ⟨fun hbQ => ?_, fun hbW => ?_⟩⟩
  · by_contra h
    have h' := h
    rw [ValuationSubring.mem_nonunits_iff_or] at h'
    push Not at h'
    obtain ⟨hb0, hbi⟩ := h'
    obtain ⟨a, t, ht, hbat⟩ := exists_eq_div_of_mem_locE S M inferInstance (hBS ▸ hBloc b)
    have ht0 : (t : E) ≠ 0 := fun h0 => ht (by rw [show t = 0 from Subtype.ext h0]; exact M.zero_mem)
    have haM : a ∉ M := by
      intro haM
      apply h
      have h1 := (hMW a).1 haM
      have htu : (t : E)⁻¹ ∈ W := by
        have h2 : (t : E) ∉ W.nonunits := fun h3 => ht ((hMW t).2 h3)
        rw [ValuationSubring.mem_nonunits_iff_or] at h2; push Not at h2; exact h2.2
      obtain ⟨haW, hamax⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 h1
      rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal, hbat, div_eq_mul_inv]
      exact ⟨W.mul_mem _ _ haW htu, (IsLocalRing.maximalIdeal W).mul_mem_right (⟨_, htu⟩ : W) hamax⟩
    have ha0 : (a : E) ≠ 0 := fun h0 => haM (by rw [show a = 0 from Subtype.ext h0]; exact M.zero_mem)
    have hbinv : (b : E)⁻¹ ∈ locE B Q := by
      rw [hBS, hbat, inv_div, div_eq_mul_inv]
      exact (locE S M).mul_mem (Algebra.subset_adjoin (Or.inl t.2)) (Algebra.subset_adjoin (Or.inr ⟨a, haM, rfl⟩))
    obtain ⟨c, d, hd, hcd⟩ := exists_eq_div_of_mem_locE B Q inferInstance hbinv
    apply hd
    have hd' : (d : E) = (b : E) * (c : E) := by
      have hd0 : (d : E) ≠ 0 := fun h0 => hd (by rw [show d = 0 from Subtype.ext h0]; exact Q.zero_mem)
      field_simp at hcd
      linear_combination hcd
    rw [show d = b * c from Subtype.ext hd']
    exact Q.mul_mem_right c hbQ
  · by_contra hbQ
    rw [ValuationSubring.mem_nonunits_iff_or] at hbW
    rcases hbW with h0 | hbi
    · exact hbQ (by rw [show b = 0 from Subtype.ext h0]; exact Q.zero_mem)
    · exact hbi (mem_of_mem_locE_of_dominates hSW hMW (hBS ▸ hinv b hbQ))

end Foliation.AllRanks.Global.Stages
