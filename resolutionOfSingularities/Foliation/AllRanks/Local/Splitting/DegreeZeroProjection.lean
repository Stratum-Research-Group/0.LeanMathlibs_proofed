import Foliation.AllRanks.Local.Splitting.PhiBelowTauSet

universe u

namespace Foliation.AllRanks.Local.Splitting

section

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem charZero_of_std (hStd : IsStandardFramedSetup K F) : CharZero Ω := by
  have := hStd.1.1
  exact charZero_of_injective_algebraMap (algebraMap k Ω).injective

theorem norm_natCast_eq_one_of_std (hStd : IsStandardFramedSetup K F) {n : ℕ} (hn : n ≠ 0) : ‖(n : Ω)‖ = 1 := by
  have := hStd.1.1
  rw [← _root_.map_natCast (algebraMap k Ω) n]
  exact hStd.1.2.2.norm_algebraMap_eq_one _ (Nat.cast_ne_zero.2 hn)

section Char

variable {Ξ : Type} [AddCommGroup Ξ] [Finite Ξ]

theorem finite_characters [IsAlgClosed Ω] [CharZero Ω] : Finite (Multiplicative Ξ →* Ωˣ) := by
  have : NeZero ((Monoid.exponent (Multiplicative Ξ) : ℕ) : Ω) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  apply Nat.finite_of_card_ne_zero
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  exact Nat.card_pos.ne'

open Classical in
theorem sum_characters_apply [IsAlgClosed Ω] [CharZero Ω] [Fintype (Multiplicative Ξ →* Ωˣ)] (ξ : Ξ) :
    ∑ ch : Multiplicative Ξ →* Ωˣ, ((ch (Multiplicative.ofAdd ξ) : Ωˣ) : Ω) =
      if ξ = 0 then (Fintype.card (Multiplicative Ξ →* Ωˣ) : Ω) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hne : Multiplicative.ofAdd ξ ≠ 1 := by simpa using h
    have : NeZero ((Monoid.exponent (Multiplicative Ξ) : ℕ) : Ω) :=
      ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    obtain ⟨ch0, hch0⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative Ξ) Ω hne
    set c : Ω := ((ch0 (Multiplicative.ofAdd ξ) : Ωˣ) : Ω)
    set S := ∑ ch : Multiplicative Ξ →* Ωˣ, ((ch (Multiplicative.ofAdd ξ) : Ωˣ) : Ω)
    have e : c * S = S := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ch0) _ _ (fun ch => by simp [c, MonoidHom.mul_apply])
    have hc : c ≠ 1 := fun h1 => hch0 (Units.ext h1)
    have : (c - 1) * S = 0 := by rw [_root_.sub_mul, _root_.one_mul, e, sub_self]
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd (sub_eq_zero.1 h2) hc
    · exact h2

end Char

variable {A : AlgebroidData k Ω} {N₁ N₂ : AlgebroidModule A} (T₁ : TurrittinDecomp N₁) (T₂ : TurrittinDecomp N₂)

open Classical in

theorem phiLtTau_degreeZero_part (hStd : IsStandardFramedSetup K F) (hA : A.IsLieRinehart) (hN₁ : N₁.IsFlat) (hN₂ : N₂.IsFlat) (hT₁ : T₁.IsTurrittin F)
    (hT₂ : T₂.IsTurrittin F) {Ξ : Type} [AddCommGroup Ξ] [Finite Ξ] (deg : Fin A.ρ → Ξ)
    (hdeg : ∀ j, deg j ≠ 0 → A.basisAnchor j = 0 ∧ ∀ i, A.boundaryCoeff j i = 0)
    (hch : ∀ ch : Multiplicative Ξ →* Ωˣ, ∃ S : AlgebroidSymmetry N₁ N₂, S.IsSymmetry F ∧ S.fieldAut = AlgEquiv.refl ∧
      S.algebroidMatrix = Matrix.diagonal (fun j => ((ch (Multiplicative.ofAdd (deg j)) : Ωˣ) : Ω)))
    {X : Fin A.ρ → Ω} (hX : PhiLtTau F T₁ T₂ X) :
    PhiLtTau F T₁ T₂ (fun j => if deg j = 0 then X j else 0) := by
  classical
  have := charZero_of_std hStd
  have : IsAlgClosed Ω := hStd.1.2.2.isAlgClosed
  have : Finite (Multiplicative Ξ →* Ωˣ) := finite_characters
  have : Fintype (Multiplicative Ξ →* Ωˣ) := Fintype.ofFinite _
  set X0 : Fin A.ρ → Ω := fun j => if deg j = 0 then X j else 0 with hX0

  have hhat : A.anchor X0 = A.anchor X := by
    unfold AlgebroidData.anchor
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : deg j = 0
    · simp [X0, hj]
    · simp [X0, hj, (hdeg j hj).1]
  have hphi : A.anchorOrder X0 = A.anchorOrder X := by unfold AlgebroidData.anchorOrder; rw [hhat]

  let V : (Multiplicative Ξ →* Ωˣ) → Fin A.ρ → Ω :=
    fun ch j => X j * ((ch (Multiplicative.ofAdd (deg j)) : Ωˣ) : Ω)
  have hV : ∀ ch, A.anchorOrder X < tauSeminorm F T₁ T₂ (V ch) := fun ch => by
    obtain ⟨S, hS, hsc, hU⟩ := hch ch
    have := anchorOrder_lt_tauSeminorm_symmetry_act T₁ T₂ hStd hA hN₁ hN₂ hT₁ hT₂ S hS hX
    have e : S.actAlgebroid X = V ch := by
      unfold AlgebroidSymmetry.actAlgebroid
      rw [hsc, hU]
      ext j
      rw [Matrix.vecMul_diagonal]
      rfl
    rwa [e] at this
  set N := Fintype.card (Multiplicative Ξ →* Ωˣ) with hN
  have hN0 : N ≠ 0 := Fintype.card_ne_zero
  have hNΩ : (N : Ω) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hsum : X0 = ∑ ch, (N : Ω)⁻¹ • V ch := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V, ← Finset.mul_sum, sum_characters_apply]
    by_cases hj : deg j = 0
    · simp only [X0, hj, if_true]
      rw [mul_comm (X j), ← _root_.mul_assoc, inv_mul_cancel₀ hNΩ, _root_.one_mul]
    · simp [X0, hj]
  unfold PhiLtTau
  rw [hphi, hsum]
  refine lt_tauSeminorm_linear_finLinearCombination T₁ T₂ hStd hA _ _ _ (anchorOrder_ne_top_of_phiLtTau T₁ T₂ hX) (fun ch _ => ?_) (fun ch _ => hV ch)
  apply LieAndTame.nu_nonneg_of_norm_le_one
  rw [norm_inv, norm_natCast_eq_one_of_std hStd hN0, inv_one]

end

end Foliation.AllRanks.Local.Splitting
