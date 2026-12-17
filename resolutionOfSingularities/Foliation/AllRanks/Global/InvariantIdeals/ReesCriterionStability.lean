import Foliation.AllRanks.Global.InvariantIdeals.ReesCriterionConsequences
import Foliation.Curves.GlobalStep.DerivationStableIdeals

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Ap

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

open Statement.CompleteModels

theorem isReesValuation_nonneg (C : Subalgebra k E) (I : Set E) (hI : I ⊆ C) (μ : AddValuation (fractionFieldIn C) (WithTop ℤ))
    (hμ : IsReesValuation C I μ) (y : fractionFieldIn C) (hy : (y : E) ∈ C) : 0 ≤ μ y := by
  obtain ⟨-, a, ha, -, Q, hQ, -, -, hO⟩ := hμ
  have h1 : (y : E) ∈ normalizedBlowupChart C I a := le_normalizedBlowupChart C I hI a ha hy
  have h2 : (y : E) ∈ (Statement.RationalCharts.localizationAt (normalizedBlowupChart C I a) Q : Set E) := by
    rw [localizationAt_ideal_eq_localizationAt hQ]; exact self_le_localizationAt _ Q h1
  rw [← hO] at h2
  obtain ⟨h, hv⟩ := h2
  exact hv

theorem valuation_le_of_mem_valuationLogDerivations [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K' : IntermediateField k E)
    (μ : AddValuation K' (WithTop ℤ)) (hdiv : IsDivisorial k μ) (θ : Derivation k E E) (hθ : θ ∈ valuationLogDerivations K' μ)
    (x : E) (hx : x ∈ K') (hθx : θ x ∈ K') : μ ⟨x, hx⟩ ≤ μ ⟨θ x, hθx⟩ := by
  by_cases hx0 : x = 0
  · have : (⟨θ x, hθx⟩ : K') = 0 := Subtype.ext (by simp [hx0])
    rw [this, AddValuation.map_zero]; exact le_top
  have hdl := (mem_valuationLogDerivations_iff_dlog k E K' μ hdiv θ hθ.1).1 hθ x hx hx0
  obtain ⟨h, hv⟩ := hdl
  have hx0' : (⟨x, hx⟩ : K') ≠ 0 := fun h' => hx0 (congrArg Subtype.val h')
  have e : (⟨θ x, hθx⟩ : K') = ⟨θ x / x, h⟩ * ⟨x, hx⟩ := Subtype.ext (by
    show θ x = θ x / x * x
    rw [div_mul_cancel₀ _ hx0])
  rw [e, AddValuation.map_mul]
  calc μ ⟨x, hx⟩ = 0 + μ ⟨x, hx⟩ := (zero_add _).symm
    _ ≤ μ ⟨θ x / x, h⟩ + μ ⟨x, hx⟩ := add_le_add hv le_rfl

theorem isIntegralClosureStable_of_subset_valuationLogDerivations [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (hcrit : ReesValuativeCriterion.{u})
    (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (hfg : C.FG)
    (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) (P I : Set E) (hI : I ⊆ C) (hI0 : ∃ g ∈ I, g ≠ 0)
    (hlam : ∀ μ : AddValuation (fractionFieldIn C) (WithTop ℤ), IsReesValuation C I μ → foliationLogDerivationExtensions K F C P ⊆ valuationLogDerivations (fractionFieldIn C) μ) :
    IsIntegralClosureStable K F C P I := by
  classical
  intro θ hθ x hxC hxi
  have hθC := ((mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ).2.1
  refine hcrit k E C hfg hnorm I hI hI0 (θ x) (hθC x hxC) (fun μ hμ => ?_)
  have hdiv : IsDivisorial k μ := hμ.1
  have hθlam := hlam μ hμ hθ
  have hnn : ∀ g ∈ I, ∀ hg : g ∈ fractionFieldIn C, 0 ≤ μ ⟨g, hg⟩ := fun g hg hgF =>
    isReesValuation_nonneg C I hI μ hμ ⟨g, hgF⟩ (hI hg)

  have hex : ∃ n : ℕ, ∃ g ∈ I, ∃ hg : g ∈ fractionFieldIn C, μ ⟨g, hg⟩ = ((n : ℤ) : WithTop ℤ) := by
    obtain ⟨g, hgI, hg0⟩ := hI0
    have hgF := mem_fractionFieldIn_of_mem C (hI hgI)
    have hgK0 : (⟨g, hgF⟩ : fractionFieldIn C) ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := exists_val_eq_coe μ hgK0
    have hm0 : (0 : ℤ) ≤ m := by have := hnn g hgI hgF; rw [hm] at this; exact_mod_cast this
    refine ⟨m.toNat, g, hgI, hgF, ?_⟩
    rw [hm, Int.toNat_of_nonneg hm0]
  set n₀ := Nat.find hex with hn₀
  obtain ⟨g₀, hg₀I, hg₀F, hg₀v⟩ := Nat.find_spec hex
  have hmin : ∀ g ∈ I, ∀ hg : g ∈ fractionFieldIn C, μ ⟨g₀, hg₀F⟩ ≤ μ ⟨g, hg⟩ := by
    intro g hgI hgF
    by_cases hg0 : g = 0
    · have : (⟨g, hgF⟩ : fractionFieldIn C) = 0 := Subtype.ext hg0
      rw [this, AddValuation.map_zero]; exact le_top
    have hgK0 : (⟨g, hgF⟩ : fractionFieldIn C) ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
    obtain ⟨m, hm⟩ := exists_val_eq_coe μ hgK0
    have hm0 : (0 : ℤ) ≤ m := by have := hnn g hgI hgF; rw [hm] at this; exact_mod_cast this
    have hle : n₀ ≤ m.toNat := Nat.find_min' hex ⟨g, hgI, hgF, by rw [hm, Int.toNat_of_nonneg hm0]⟩
    rw [hg₀v, hm]
    have : ((n₀ : ℤ)) ≤ m := by have := Int.toNat_of_nonneg hm0; omega
    exact_mod_cast this

  have hxF := mem_fractionFieldIn_of_mem C hxC
  have hxv : μ ⟨g₀, hg₀F⟩ ≤ μ ⟨x, hxF⟩ := by
    have hxL := (icl_chartInFraction_iff C hI ⟨x, hxF⟩).1 hxi
    rw [hg₀v]
    refine Curves.GlobalStep.le_val_of_mem_icl μ (B := chartInFraction C) (fun b hb => isReesValuation_nonneg C I hI μ hμ b hb) (by positivity)
      (fun y hy => ?_) _ hxL
    have := hmin (y : E) hy y.2
    rw [hg₀v] at this
    exact this
  refine ⟨g₀, hg₀I, hg₀F, der_mem_fractionFieldIn C θ hθC hxF, ?_⟩
  exact hxv.trans (valuation_le_of_mem_valuationLogDerivations (fractionFieldIn C) μ hdiv θ hθlam x hxF _)

theorem exists_ne_zero_of_cosupported {A : Subalgebra k E} {P c : Set E} (hP0 : ∃ f ∈ P, f ≠ 0)
    (hcos : ∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A c) : ∃ g ∈ c, g ≠ 0 := by
  obtain ⟨f, hfP, hf0⟩ := hP0
  obtain ⟨n, hn⟩ := hcos f hfP
  by_contra h
  push Not at h
  have : spanIn A c = {0} := by
    unfold spanIn
    rw [Submodule.span_eq_bot.2 h]
    simp
  rw [this] at hn
  exact hf0 (pow_eq_zero_iff' |>.1 hn).1

theorem integralClosureStableIffRees_mp : ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ c : Set E, c ⊆ A → (∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A c) →
    IsIntegralClosureStable K F A₁ P c →
      ∀ μ : AddValuation (fractionFieldIn A₁) (WithTop ℤ), IsReesValuation A₁ c μ → foliationLogDerivationExtensions K F A₁ P ⊆ valuationLogDerivations (fractionFieldIn A₁) μ := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hA hKA hPA hP0 hgood c hc hcos hS μ hμ
  obtain ⟨hfg, -⟩ := admissibleCover_fg_integrallyClosed hA hgood.1
  have hcA₁ : c ⊆ A₁ := fun x hx => le_admissibleCover hgood.1 (hc hx)
  exact mem_valuationLogDerivations_of_isIntegralClosureStable K F A₁ hfg P c hcA₁ hS μ hμ

theorem integralClosureStableIffRees_of_reesValuativeCriterion (hcrit : ReesValuativeCriterion.{u}) : IntegralClosureStableIffRees.{u} := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hA hKA hPA hP0 hgood c hc hcos
  obtain ⟨hfg, hnorm⟩ := admissibleCover_fg_integrallyClosed hA hgood.1
  have hcA₁ : c ⊆ A₁ := fun x hx => le_admissibleCover hgood.1 (hc hx)
  refine ⟨fun hS μ hμ => mem_valuationLogDerivations_of_isIntegralClosureStable K F A₁ hfg P c hcA₁ hS μ hμ, fun hlam => ?_⟩
  exact isIntegralClosureStable_of_subset_valuationLogDerivations hcrit K F A₁ hfg hnorm P c hcA₁ (exists_ne_zero_of_cosupported hP0 hcos) hlam

theorem integralClosureStableOfPowerEq_of_reesValuativeCriterion (hcrit : ReesValuativeCriterion.{u}) : IntegralClosureStableOfPowerEq.{u} := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hA hKA hPA hP0 hgood c hc hcos cs N N' hcs hScs hN hN' hEq
  obtain ⟨hfg, hnorm⟩ := admissibleCover_fg_integrallyClosed hA hgood.1
  have hcA₁ : c ⊆ A₁ := fun x hx => le_admissibleCover hgood.1 (hc hx)

  have hSN : IsIntegralClosureStable K F A₁ P (idealPowSet A₁ c N) := by
    intro θ hθ x hx hxi
    have hθC := ((mem_foliationLogDerivationExtensions_iff K F A₁ P θ).1 hθ).2.1
    have h1 : x ∈ Desingularization.LogRegularModels.integralClosureIdeal A₁ (idealPowSet A₁ cs N') := (hEq x hx).2 hxi
    have h2 := isIntegralClosureStable_idealPowSet K F A₁ P cs hfg hnorm hcs hScs N' θ hθ x hx h1
    exact (hEq (θ x) (hθC x hx)).1 h2
  refine isIntegralClosureStable_of_subset_valuationLogDerivations hcrit K F A₁ hfg hnorm P c hcA₁ (exists_ne_zero_of_cosupported hP0 hcos) (fun μ hμ => ?_)
  exact mem_valuationLogDerivations_of_isIntegralClosureStable K F A₁ hfg P (idealPowSet A₁ c N) (idealPowSet_sub A₁ hcA₁ N) hSN μ
    (isReesValuation_idealPowSet A₁ c hcA₁ N hN μ hμ)

end Ap

end Foliation.AllRanks.Global.InvariantIdeals
