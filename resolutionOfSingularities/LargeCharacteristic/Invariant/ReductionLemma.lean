import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.LimitLemma.Setting
import LargeCharacteristic.Invariant.ReductionAssembly
import LargeCharacteristic.Invariant.ReductionConstantTerm

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

open LimitLemma

variable {p n N : ℕ} [Fact p.Prime] {ι : Type*}

theorem reduction_eq_pow_mod_maximalIdeal (S : Setting p n) (F : MonicSystem S.Lam ι)
    (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) (i : ι) :
    ∃ cbar : S.k, (F.f i).map ((PowerSeries.constantCoeff (R := S.k)).comp
      (MvPowerSeries.constantCoeff (σ := Fin n) (R := PowerSeries S.k))) =
        (Polynomial.X - Polynomial.C cbar) ^ F.deg := by
  exact reductionW0_eq_pow S F c hadm i

theorem reduction_alternative [NeZero N] [Finite ι] (g : Gauge N) (hg : g.Good p) (hn : n ≤ N)
    (S : Setting p n) (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass)
    (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) :
    (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w) ∨
      ∃ Xc : Fin n → S.Lam, S.IsCoordinates Xc ∧ (∀ s, 0 < S.centre.w s → S.ev (Xc s) = 0) ∧
        (∃ C' : Centre (Fin n) S.K', C'.Y = S.recentred Xc ∧ C'.w = S.centre.w ∧
          S.centre.Equiv C') ∧
        ∃ ĉ : ι → S.Lam,
          (∀ i, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff (ĉ i)) = 0) ∧
          (∀ i, S.io (ĉ i) - c i ∈ S.centre.ideal 1) ∧
          (∃ V : Centre (Fin n) S.k, V.Y = (fun s => S.red (Xc s)) ∧ V.w = S.centre.w ∧
            (F.map S.red).Admissible (fun i => S.red (ĉ i)) V) ∧
          ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg →
            (Polynomial.taylor (ĉ i) (F.f i)).coeff (F.deg - l) ∈
              Ideal.span {h | ∃ b : Fin n →₀ ℕ, (l : ℝ) ≤ exponentWeight S.centre.w b ∧
                ∏ s, Xc s ^ b s = h} := by
  rcases n with _ | m
  · exact Or.inr (reduction_dim_zero S F hW c hadm)
  · by_cases h : (F.map S.red).inv g < ENNReal.ofReal (g.psi S.centre.w)
    · exact Or.inl h
    · right
      obtain ⟨Xc, hX, hev, C', hY, hw', hE⟩ := reduction_hasGoodReduction g hg hn S F hW c hadm h
      obtain ⟨ĉ, hĉ0, hĉ⟩ := reduction_exists_translation g hg hn S F hW c hadm h
      obtain ⟨hV, hco⟩ :=
        reduction_admissible_of_translation S F c hadm Xc hX hev C' hY hw' hE ĉ hĉ0 hĉ
      exact ⟨Xc, hX, hev, ⟨C', hY, hw', hE⟩, ĉ, hĉ0, hĉ, hV, hco⟩

end MonicSystem

end LargeCharacteristic

end
