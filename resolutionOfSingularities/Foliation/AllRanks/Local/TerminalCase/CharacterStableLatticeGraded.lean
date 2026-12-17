import Foliation.AllRanks.Local.TerminalCase.Statement.FrameAndLattices

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement Splitting Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isIntegralMatrix_add' {m n : Type} {A B : Matrix m n Ω} (hA : IsIntegralMatrix A) (hB : IsIntegralMatrix B) : IsIntegralMatrix (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hA i j) (hB i j))

theorem isIntegralMatrix_smul_of_norm_le_one {m n : Type} {A : Matrix m n Ω} (c : Ω) (hc : ‖c‖ ≤ 1) (hA : IsIntegralMatrix A) : IsIntegralMatrix (c • A) :=
  fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_one₀ hc (norm_nonneg _) (hA i j)

theorem isIntegralMatrix_finset_sum {m n : Type} {ι : Type*} (s : Finset ι) (A : ι → Matrix m n Ω) (h : ∀ i ∈ s, IsIntegralMatrix (A i)) :
    IsIntegralMatrix (∑ i ∈ s, A i) := fun a b => by
  rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i hi => h i hi a b)

theorem isIntegralMatrix_mul' {l m n : Type} [Fintype m] {A : Matrix l m Ω} {B : Matrix m n Ω} (hA : IsIntegralMatrix A) (hB : IsIntegralMatrix B) :
    IsIntegralMatrix (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    (fun l _ => by rw [norm_mul]; exact mul_le_one₀ (hA i l) (norm_nonneg _) (hB l j))

theorem norm_natCast_eq_one_of_std {K : IntermediateField k Ω} {F : MonomialFrame K} (hS : IsStandardFramedSetup K F) (n : ℕ) (hn : n ≠ 0) :
    ‖(n : Ω)‖ = 1 := by
  haveI : CharZero k := hS.1.1
  have h := hS.1.2.2.norm_algebraMap_eq_one (n : k) (Nat.cast_ne_zero.mpr hn)
  simpa using h

theorem sum_character_apply_eq_ite {G : Type} [CommGroup G] [DecidableEq G] [Finite G] [HasEnoughRootsOfUnity Ω (Monoid.exponent G)]
    [Fintype (G →* Ωˣ)] (a : G) :
    ∑ ch : G →* Ωˣ, ((ch a : Ωˣ) : Ω) = if a = 1 then (Fintype.card (G →* Ωˣ) : Ω) else 0 := by
  classical
  split_ifs with ha
  · subst ha; simp
  · obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G Ω ha
    set S := ∑ ch : G →* Ωˣ, ((ch a : Ωˣ) : Ω) with hSdef
    have hre : S = ((φ a : Ωˣ) : Ω) * S := by
      rw [hSdef, Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft φ) _ _ (fun ch => by simp)).symm
    have hne : ((φ a : Ωˣ) : Ω) - 1 ≠ 0 := by
      intro h
      apply hφ
      ext
      simpa [sub_eq_zero] using h
    have : (((φ a : Ωˣ) : Ω) - 1) * S = 0 := by rw [_root_.sub_mul, _root_.one_mul, ← hre, sub_self]
    exact (mul_eq_zero.mp this).resolve_left hne

theorem norm_character_apply_eq_one {G : Type} [CommGroup G] [Finite G] (ch : G →* Ωˣ) (a : G) : ‖((ch a : Ωˣ) : Ω)‖ = 1 := by
  have hn : 0 < Nat.card G := Nat.card_pos
  have h1 : ((ch a : Ωˣ) : Ω) ^ (Nat.card G) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← _root_.map_pow, pow_card_eq_one', _root_.map_one, Units.val_one]
  have h2 : ‖((ch a : Ωˣ) : Ω)‖ ^ (Nat.card G) = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h2

theorem characterStableLatticeIsGraded (K : IntermediateField k Ω) (F : MonomialFrame K) : CharacterStableLatticeIsGraded K F := by
  intro hS Ξ _ _ _ q deg P hP hch χ
  classical
  haveI : IsAlgClosed Ω := hS.1.2.2.isAlgClosed
  have hnat := norm_natCast_eq_one_of_std hS
  haveI : CharZero Ω := charZero_of_inj_zero fun n hn => by
    by_contra h
    have := hnat n h
    rw [hn, norm_zero] at this
    exact zero_ne_one this
  let G := Multiplicative Ξ
  haveI : NeZero ((Monoid.exponent G : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite)⟩
  haveI : HasEnoughRootsOfUnity Ω (Monoid.exponent G) := inferInstance
  haveI : Finite (G →* Ωˣ) :=
    Finite.of_equiv G (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G Ω).some.toEquiv.symm
  letI : Fintype (G →* Ωˣ) := Fintype.ofFinite _
  set N : ℕ := Fintype.card (G →* Ωˣ) with hN
  have hNpos : N ≠ 0 := Fintype.card_ne_zero
  let Dg : (G →* Ωˣ) → Matrix (Fin q) (Fin q) Ω :=
    fun ch => Matrix.diagonal (fun l => ((ch (Multiplicative.ofAdd (deg l)) : Ωˣ) : Ω))

  have hproj : Matrix.diagonal (fun l => if deg l = χ then (1 : Ω) else 0) =
      (N : Ω)⁻¹ • ∑ ch : G →* Ωˣ, (((ch (Multiplicative.ofAdd χ) : Ωˣ) : Ω))⁻¹ • Dg ch := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Dg, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      have hs : ∑ ch : G →* Ωˣ, (((ch (Multiplicative.ofAdd χ) : Ωˣ) : Ω))⁻¹ *
          ((ch (Multiplicative.ofAdd (deg i)) : Ωˣ) : Ω) =
          ∑ ch : G →* Ωˣ, ((ch (Multiplicative.ofAdd (deg i - χ)) : Ωˣ) : Ω) := by
        refine Finset.sum_congr rfl fun ch _ => ?_
        rw [ofAdd_sub, map_div, Units.val_div_eq_div_val, div_eq_inv_mul]
      rw [hs, sum_character_apply_eq_ite]
      by_cases hd : deg i = χ
      · simp only [hd, sub_self, ofAdd_zero, if_true]
        rw [← hN]; exact (inv_mul_cancel₀ ((Nat.cast_ne_zero (R := Ω)).mpr hNpos)).symm
      · have : Multiplicative.ofAdd (deg i - χ) ≠ 1 := by
          intro h; apply hd; have := congrArg Multiplicative.toAdd h; simpa [sub_eq_zero] using this
        rw [if_neg this]; simp [hd]
    · simp [hij]
  have hint : ∀ ch : G →* Ωˣ, IsIntegralMatrix (P * Dg ch * P⁻¹) := fun ch => hch ch
  rw [hproj, Matrix.mul_smul, Matrix.smul_mul]
  refine isIntegralMatrix_smul_of_norm_le_one _ ?_ ?_
  · rw [norm_inv, hnat N hNpos, inv_one]
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine isIntegralMatrix_finset_sum _ _ fun ch _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine isIntegralMatrix_smul_of_norm_le_one _ ?_ (hint ch)
    rw [norm_inv, norm_character_apply_eq_one]; simp

end Foliation.AllRanks.Local.TerminalCase
