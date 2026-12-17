import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.FiniteSubalgebraPSpan
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.LocalMonomialization

universe u

variable (p : ℕ) [Fact p.Prime]

theorem existsRegularChartInCompletion : ExistsRegularChartInCompletion.{u} p := by
  intro Ω _ _ w κ₁ hk S d e u W hSreg hdim hu hle hmax hW hb A₀ hA₀ hA₀S htA hres β hβA hβ0 hβ
  classical
  set t : Fin (d + e) → Ω := fun i => ((Fin.append u W i : S) : Ω) with htdef
  have hcoe : ∀ a : (Fin (d + e) → Fin p) → S,
      ((∑ I, pMonomial p (Fin.append u W) I * a I ^ p : S) : Ω) = ∑ I, pMonomial p t I * (a I : Ω) ^ p := by
    intro a
    push_cast
    simp [pMonomial, htdef]
  have hU : ∀ a b : (Fin (d + e) → Fin p) → Ω, (∀ I, a I ∈ S) → (∀ I, b I ∈ S) →
      ∑ I, pMonomial p t I * a I ^ p = ∑ I, pMonomial p t I * b I ^ p → a = b := by
    intro a b ha hb' hab
    let a' : (Fin (d + e) → Fin p) → S := fun I => ⟨a I, ha I⟩
    let b' : (Fin (d + e) → Fin p) → S := fun I => ⟨b I, hb' I⟩
    obtain ⟨c, -, hc⟩ := hb (∑ I, pMonomial p (Fin.append u W) I * a' I ^ p)
    have h1 := hc a' rfl
    have h2 := hc b' (by apply Subtype.ext; rw [hcoe, hcoe]; exact hab)
    funext I
    have := congrArg (fun f => ((f I : S) : Ω)) (h1.trans h2.symm)
    simpa [a', b'] using this
  have hSp : PSpansWithin p (S : Set Ω) t := by
    intro f hf
    obtain ⟨a, ha, -⟩ := hb ⟨f, hf⟩
    refine ⟨fun I => (a I : Ω), fun I => (a I).2, ?_⟩
    have := congrArg Subtype.val ha
    rw [hcoe] at this
    exact this
  obtain ⟨A', hA'fg, hA₀A', hA'S, hA'β, hA'sp⟩ :=
    exists_fg_subalgebra_pSpansWithin_of_le κ₁ Ω t A₀ S β ((isFFinite_iff_isFrobeniusFinite κ₁ p).mp hk) hA₀ hU htA hβA hβ0 hβ hA₀S hSp
  set R : Subalgebra κ₁ Ω := centerSubalgebra w A' with hRdef
  have hR : ∀ x : Ω, x ∈ R ↔ ∃ a ∈ A', ∃ b : S, (b : Ω) ∈ A' ∧ IsUnit b ∧ x = a / b := by
    intro x
    rw [hRdef, mem_centerSubalgebra]
    constructor
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      refine ⟨g, hg, ⟨h, hA'S hh⟩, hh, ?_, rfl⟩
      by_contra hnu
      have hm : (⟨h, hA'S hh⟩ : S) ∈ maximalIdeal S := (mem_maximalIdeal _).2 hnu
      rw [hmax] at hm
      change w h < 1 at hm
      rw [h1] at hm
      exact lt_irrefl _ hm
    · rintro ⟨a, ha, b, hbA, hbu, rfl⟩
      refine ⟨a, ha, b, hbA, ?_, rfl⟩
      have hnm : b ∉ maximalIdeal S := fun h => (mem_maximalIdeal _).1 h hbu
      rw [hmax] at hnm
      exact le_antisymm (hle b) (not_lt.1 hnm)
  obtain ⟨hRS, hreg, hdimR, hmaxIncl, hmaxSpan, -, -⟩ :=
    exists_le_isRegularLocalRing_localization_maximalIdeal_iff κ₁ Ω A' S R u W hA'fg (fun i => hA₀A' (htA i)) hA'sp hA'S hu hdim hW hR
  have hsurj : ∀ s : S, ∃ r : S, (r : Ω) ∈ R ∧ s - r ∈ maximalIdeal S := by
    intro s
    obtain ⟨a, ha, hsa⟩ := hres s
    have haR : a ∈ R := centerSubalgebra_mono hA₀A' ha
    refine ⟨⟨a, hRS haR⟩, haR, ?_⟩
    rw [hmax]
    exact hsa
  have h2 := localization_mem_iff_mem_adjoin_and_mem regularLocalFormCoeffMemMaximalIdeal κ₁ Ω A' S R u W hA'fg (fun i => hA₀A' (htA i)) hA'sp hA'S hu hdim hW hR hsurj
  refine ⟨A', hA'fg, hA₀A', hA'S, hA'β, R, coe_centerSubalgebra A', hRS, hreg, hdimR, fun f => ?_, hmaxSpan, h2⟩
  rw [hmaxIncl f, hmax]
  rfl

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
