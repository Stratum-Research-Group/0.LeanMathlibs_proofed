import Foliation.AllRanks.Local.TerminalCase.TerminalDataFromBridgeInputs
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Local.Statement Splitting

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem derivation_rootOfUnity_eq_zero [CharZero Ω] (D : Derivation k Ω Ω) {w : Ω} {N : ℕ} (hN : 0 < N) (hw : w ^ N = 1) :
    D w = 0 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hw
    exact zero_ne_one hw
  have h1 : D (w ^ N) = 0 := by rw [hw]; exact D.map_one_eq_zero
  rw [Derivation.leibniz_pow] at h1
  simp only [smul_eq_mul, nsmul_eq_mul] at h1
  rcases mul_eq_zero.1 h1 with h' | h'
  · exact absurd (by exact_mod_cast h' : N = 0) hN.ne'
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd (pow_eq_zero_iff'.1 h'').1 hw0
    · exact h''

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Local.Statement Splitting

theorem structureConstantsHomogeneous : StructureConstantsHomogeneous.{u} := by
  intro k Ω _ _ _ _ _ K F A N₁ N₂ Ξ _ deg hac hfin hsym a b m hcst
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : IsAlgClosed Ω := hac
  have : Finite Ξ := hfin

  have key : ∀ chr : Multiplicative Ξ →* Ωˣ,
      chr (Multiplicative.ofAdd (deg a + deg b)) = chr (Multiplicative.ofAdd (deg m)) := by
    intro chr
    obtain ⟨S, hS, hsc, hU⟩ := hsym chr
    set u : Fin A.ρ → Ω := fun j => ((chr (Multiplicative.ofAdd (deg j)) : Ωˣ) : Ω) with hu
    have hroot : ∀ j, u j ^ Nat.card (Multiplicative Ξ) = 1 := by
      intro j
      simp only [hu, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    have hpos : 0 < Nat.card (Multiplicative Ξ) := Nat.card_pos
    have hkill : ∀ (D : Derivation k Ω Ω) (c : Fin A.ρ) (j : Fin A.ρ),
        D ((Pi.single c 1 : Fin A.ρ → Ω) j * u j) = 0 := by
      intro D c j
      rw [Pi.single_apply]
      split_ifs
      · rw [one_mul]; exact derivation_rootOfUnity_eq_zero D hpos (hroot j)
      · rw [zero_mul]; exact D.map_zero
    have hkill1 : ∀ (D : Derivation k Ω Ω) (c : Fin A.ρ) (j : Fin A.ρ), D ((Pi.single c 1 : Fin A.ρ → Ω) j) = 0 := by
      intro D c j
      rw [Pi.single_apply]
      split_ifs
      · exact D.map_one_eq_zero
      · exact D.map_zero
    have hact : ∀ X : Fin A.ρ → Ω, S.actAlgebroid X = fun j => X j * u j := by
      intro X
      funext j
      rw [AlgebroidSymmetry.actAlgebroid, hsc, hU, Matrix.vecMul_diagonal]
      rfl
    have hb := congrFun (hS.bracket_act (Pi.single a 1) (Pi.single b 1)) m
    rw [hact, hact, hact] at hb
    simp only [AlgebroidData.bracket] at hb
    rw [hkill, hkill, hkill1, hkill1] at hb
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, add_zero, sub_zero] at hb

    have hb' : (u a * u b) * A.structConst a b m = u m * A.structConst a b m := by
      linear_combination hb
    have huu : u a * u b = u m := mul_right_cancel₀ hcst hb'
    apply Units.ext
    simp only [ofAdd_add, map_mul, Units.val_mul]
    exact huu
  have hne : NeZero ((Monoid.exponent (Multiplicative Ξ) : ℕ) : Ω) :=
    ⟨Nat.cast_ne_zero.2 (Monoid.exponent_ne_zero_of_finite)⟩
  have h := (CommGroup.forall_apply_eq_apply_iff (Multiplicative Ξ) (M := Ω)).1 key
  exact (Multiplicative.ofAdd.injective h).symm

end Foliation.AllRanks.Local.TerminalCase
