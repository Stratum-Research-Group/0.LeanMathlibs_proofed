import Foliation.AllRanks.Local.TerminalTower.Statements
import Foliation.Curves.Local.ThickTowers.GaloisConjugateBasisFields
import Foliation.Curves.Local.ThickTowers.SmallChartSplittingAdapted
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

theorem xpow_neg_eq_inv (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow (-γ) = (F.valuePow γ)⁻¹ := by
  have h := hF.valuePow_add γ hγ (-γ) (neg_mem hγ)
  rw [add_neg_cancel, xpow_zero hF] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem xpow_neg_mul_xpow (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow (-γ) * F.valuePow γ = 1 := by
  rw [xpow_neg_eq_inv hF hγ, inv_mul_cancel₀ (hF.valuePow_ne_zero γ hγ)]

theorem mem_residueCoordAlgClosure_of_pow_eq_one {ζ : Ω} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) : ζ ∈ residueCoordAlgClosure F := by
  have h1 : IsIntegral k ζ := IsIntegral.of_pow hn (by rw [hζ]; exact isIntegral_one)
  have h2 : IsIntegral (IntermediateField.adjoin k (Set.range F.residueCoord)) ζ := h1.tower_top
  show ζ ∈ ((algebraicClosure (IntermediateField.adjoin k (Set.range F.residueCoord)) Ω).restrictScalars k)
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff']
  exact h2

theorem xpow_neg_mul_mem_Kh_of_close (hF : F.IsMonomialFrame) (hL1 : MonomialExpansionFacts K F) (hL2 : HenselisationFixedFieldAveraging K) (hB : TowerFieldsBasicFacts K F) {γ : ℝ}
    (hγ : γ ∈ divisibleValueGroup K) {k1 c : Ω} (hk1 : k1 ∈ completionIn K) (hc : c ∈ residueCoordAlgClosure F)
    (hlt : ‖F.valuePow γ * k1 - c‖ < 1) : F.valuePow (-γ) * c ∈ henselizationField K := by
  have hcKa : c ∈ algClosureInCompletion K := hB.2.2.1 (hB.2.1 hc)
  have hXKa : F.valuePow γ ∈ algClosureInCompletion K := hF.valuePow_mem γ hγ
  have hXnKa : F.valuePow (-γ) ∈ algClosureInCompletion K := hF.valuePow_mem (-γ) (neg_mem hγ)
  have hX0 : F.valuePow γ ≠ 0 := hF.valuePow_ne_zero γ hγ
  have hneg := xpow_neg_eq_inv hF hγ
  refine ⟨mul_mem hXnKa hcKa, fun σ hσ => ?_⟩
  set X : algClosureInCompletion K := ⟨F.valuePow γ, hXKa⟩ with hXdef
  set C : algClosureInCompletion K := ⟨c, hcKa⟩ with hCdef
  obtain ⟨ζ, ⟨n, hn, hζn⟩, hσX⟩ := (hL1.2.2.2.2.2 σ hσ).1 γ hγ X rfl
  have hζk : ζ ∈ residueCoordAlgClosure F := mem_residueCoordAlgClosure_of_pow_eq_one hn hζn
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hζn; exact zero_ne_one hζn
  have hζ1 : ‖ζ‖ = 1 := hL1.1 ζ hζk hζ0
  have hk1G : k1 ∈ fixedByDecompositionGroup K := by rw [hL2.2.1]; exact hk1
  have hXpos : 0 < ‖F.valuePow γ‖ := norm_pos_iff.mpr hX0
  obtain ⟨b, hb1, hb2⟩ := hk1G σ hσ (1 / ‖F.valuePow γ‖) (by positivity)
  have hsm : ∀ z : Ω, ‖z‖ < 1 / ‖F.valuePow γ‖ → ‖F.valuePow γ * z‖ < 1 := fun z hz => by
    rw [norm_mul]; rw [lt_div_iff₀ hXpos] at hz; linarith

  have h1 : ‖F.valuePow γ * (b : Ω) - c‖ < 1 := by
    have e : F.valuePow γ * (b : Ω) - c = (F.valuePow γ * k1 - c) + -(F.valuePow γ * (k1 - b)) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt hlt (by rw [norm_neg]; exact hsm _ hb1))

  have h2 : ‖ζ * F.valuePow γ * ((σ b : algClosureInCompletion K) : Ω) - ((σ C : algClosureInCompletion K) : Ω)‖ < 1 := by
    have hiso := hσ.2 (X * b - C)
    rw [map_sub, map_mul] at hiso
    have e1 : (((σ X * σ b - σ C : algClosureInCompletion K)) : Ω) = ζ * F.valuePow γ * ((σ b : algClosureInCompletion K) : Ω) - ((σ C : algClosureInCompletion K) : Ω) := by
      push_cast; rw [hσX]
    have e2 : (((X * b - C : algClosureInCompletion K)) : Ω) = F.valuePow γ * (b : Ω) - c := by push_cast; rfl
    rw [e1, e2] at hiso
    rw [hiso]; exact h1
  have h3 : ‖((σ C : algClosureInCompletion K) : Ω) - ζ * c‖ < 1 := by
    have e : ((σ C : algClosureInCompletion K) : Ω) - ζ * c =
        -(ζ * F.valuePow γ * ((σ b : algClosureInCompletion K) : Ω) - ((σ C : algClosureInCompletion K) : Ω)) +
          (ζ * (F.valuePow γ * (((σ b : algClosureInCompletion K) : Ω) - k1)) + ζ * (F.valuePow γ * k1 - c)) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_neg]; exact h2) ?_)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hζ1, one_mul]; refine hsm _ ?_; rw [norm_sub_rev]; exact hb2
    · rw [norm_mul, hζ1, one_mul]; exact hlt
  have hmem : ((σ C : algClosureInCompletion K) : Ω) - ζ * c ∈ residueCoordAlgClosure F :=
    sub_mem ((hL1.2.2.2.2.2 σ hσ).2.2 C hc) (mul_mem hζk hc)
  have hσC : ((σ C : algClosureInCompletion K) : Ω) = ζ * c := by
    by_contra hne
    have := hL1.1 _ hmem (sub_ne_zero.mpr hne)
    linarith
  have e : (⟨F.valuePow (-γ) * c, mul_mem hXnKa hcKa⟩ : algClosureInCompletion K) = X⁻¹ * C := by
    apply Subtype.ext
    show F.valuePow (-γ) * c = ((X⁻¹ * C : algClosureInCompletion K) : Ω)
    push_cast
    rw [hneg, show ((X : algClosureInCompletion K) : Ω) = F.valuePow γ from rfl, show ((C : algClosureInCompletion K) : Ω) = c from rfl]
  rw [e, map_mul, map_inv₀]
  apply Subtype.ext
  push_cast
  rw [hσX, hσC, show ((X : algClosureInCompletion K) : Ω) = F.valuePow γ from rfl, show ((C : algClosureInCompletion K) : Ω) = c from rfl]
  field_simp

theorem xpow_neg_mul_derivation_xpow_mem_completionIn [CharZero Ω] (hF : F.IsMonomialFrame) (θ : Derivation k Ω Ω)
    (hθ : ∀ z ∈ completionIn K, θ z ∈ completionIn K) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    F.valuePow (-γ) * θ (F.valuePow γ) ∈ completionIn K := by
  obtain ⟨N, hN, hM⟩ := exists_pow_xpow_mem hF hγ
  have hX0 : F.valuePow γ ≠ 0 := hF.valuePow_ne_zero γ hγ
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hθM : θ (F.valuePow γ ^ (M + 1)) ∈ completionIn K := hθ _ (subset_closure hM)
  have hlp : θ (F.valuePow γ ^ (M + 1)) = ((M + 1 : ℕ) : Ω) * F.valuePow γ ^ M * θ (F.valuePow γ) := by
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]; ring
  have hN0 : ((M + 1 : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have key : F.valuePow (-γ) * θ (F.valuePow γ) =
      θ (F.valuePow γ ^ (M + 1)) / (((M + 1 : ℕ) : Ω) * F.valuePow γ ^ (M + 1)) := by
    rw [xpow_neg_eq_inv hF hγ, hlp]
    field_simp
    ring
  rw [key]
  have hNK : ((M + 1 : ℕ) : Ω) ∈ completionIn K := by
    have := ratCast_mem_khat (K := K) ((M + 1 : ℕ) : ℚ); rwa [Rat.cast_natCast] at this
  exact Foliation.Curves.Local.ThickTowers.div_mem_completionIn hθM (mul_mem_khat hNK (subset_closure hM))

theorem xpow_neg_mul_derivation_mem_completionIn [CharZero Ω] (hF : F.IsMonomialFrame) (θ : Derivation k Ω Ω)
    (hθ : ∀ z ∈ completionIn K, θ z ∈ completionIn K) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) {h : Ω}
    (hh : F.valuePow (-γ) * h ∈ completionIn K) : F.valuePow (-γ) * θ h ∈ completionIn K := by
  have h1 : F.valuePow (-γ) * F.valuePow γ = 1 := xpow_neg_mul_xpow hF hγ
  obtain ⟨k0, hk0, rfl⟩ : ∃ k0 ∈ completionIn K, h = F.valuePow γ * k0 :=
    ⟨_, hh, by rw [← mul_assoc, mul_comm (F.valuePow γ), h1, one_mul]⟩
  have e : F.valuePow (-γ) * θ (F.valuePow γ * k0) = θ k0 + k0 * (F.valuePow (-γ) * θ (F.valuePow γ)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination θ k0 * h1
  rw [e]
  exact add_mem_khat (hθ k0 hk0) (mul_mem_khat hk0 (xpow_neg_mul_derivation_xpow_mem_completionIn hF θ hθ hγ))

end

open TerminalTower in

theorem splittingSemiInvariant (K : IntermediateField k Ω) (F : MonomialFrame K) : SplittingSemiInvariant K F := by
  intro hStd ρ gam D0 abar bbar hT0 Tn hTn hTnK cn hcn hKh τ _ _ _ _ i γ hγ h hh
  have : CharZero k := hStd.1.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hF : F.IsMonomialFrame := hStd.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hL1, hL2, _, _, _, _, _, _, _, _, _, _, _, hL10, _, _, _, _, hL15,
    _, _, _, _, _, _, _, hB, _⟩ := allStatements_of_std K F hStd
  have hgi : gam i ∈ divisibleValueGroup K := hT0.exponent_mem_divisibleValueGroup i
  have hxK : ∀ l, F.valueCoord l ∈ completionIn K := fun l => subset_closure (hF.valueCoord_mem l)
  have htK : ∀ q, F.residueCoord q ∈ completionIn K := fun q => subset_closure (hF.residueCoord_mem q)
  have hDK : ∀ z ∈ completionIn K, D0 i z ∈ completionIn K := fun z hz =>
    mem_completionIn_of_gmaps hL2 fun σ hσ => hT0.derivation_commutes_galois i σ hσ z z (gmaps_const hL2 hσ hz)
  have hinv : ∀ e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ Tn.Index, (e.isLeft ∨ ∃ j, e = .inr (.inl j)) →
      ∀ z ∈ completionIn K, basisDerivationExtension cn e z ∈ completionIn K := fun e he z hz =>
    mem_completionIn_of_gmaps hL2 fun σ hσ =>
      basisDerivationExtension_mem_khat_of_x_or_t hF hL1 hL2 hB hL10 hL15 hTn hTnK cn hcn hKh e he σ hσ z z (gmaps_const hL2 hσ hz)
  have hxd : ∀ l, ∀ z ∈ completionIn K, natLogDerivX cn l z ∈ completionIn K := by
    intro l z hz
    rw [natLogDerivX_eq_natLogDerivXComb hF hL10 hL15 hB hTn cn hcn l]
    unfold natLogDerivXComb
    rw [derivation_sum_smul_apply]
    exact sum_mem_khat _ fun m _ => mul_mem_khat (ratCast_mem_khat _) (hinv (.inl m) (Or.inl rfl) z hz)
  have hXi : F.valuePow (-(gam i)) * F.valuePow (gam i) = 1 := xpow_neg_mul_xpow hF hgi
  have hP : F.valuePow (-(γ + gam i)) = F.valuePow (-(gam i)) * F.valuePow (-γ) := by
    rw [show -(γ + gam i) = -(gam i) + -γ by ring]
    exact hF.valuePow_add _ (neg_mem hgi) _ (neg_mem hγ)
  unfold splitDerivationNoTie lowPartNoTie
  rw [Derivation.coe_sub, Pi.sub_apply, Derivation.coe_add, Pi.add_apply, derivation_sum_smul_apply,
    derivation_sum_smul_apply, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine sub_mem_khat ?_ (add_mem_khat (sum_mem_khat _ fun l _ => ?_) (sum_mem_khat _ fun q _ => ?_))
  · have e : F.valuePow (-(γ + gam i)) * (F.valuePow (gam i) • D0 i) h = F.valuePow (-γ) * D0 i h := by
      rw [Derivation.smul_apply, smul_eq_mul, hP]
      linear_combination (F.valuePow (-γ) * D0 i h) * hXi
    rw [e]; exact xpow_neg_mul_derivation_mem_completionIn hF (D0 i) hDK hγ hh
  · have hab := (hT0.logDerivResidue_spec i l)
    have hA : F.valuePow (-(gam i)) * abar i l ∈ completionIn K :=
      hL2.1 (xpow_neg_mul_mem_Kh_of_close hF hL1 hL2 hB hgi (Foliation.Curves.Local.ThickTowers.div_mem_completionIn (hDK _ (hxK l)) (hxK l)) hab.1
        (by rw [← mul_div_assoc]; exact hab.2))
    have e : F.valuePow (-(γ + gam i)) * (((F.valuePow (gam i) • D0 i) (F.valueCoord l) / F.valueCoord l - abar i l) *
        natLogDerivX cn l h) = (D0 i (F.valueCoord l) / F.valueCoord l - F.valuePow (-(gam i)) * abar i l) *
        (F.valuePow (-γ) * natLogDerivX cn l h) := by
      rw [Derivation.smul_apply, smul_eq_mul, hP]
      linear_combination (D0 i (F.valueCoord l) / F.valueCoord l * (F.valuePow (-γ) * natLogDerivX cn l h)) * hXi
    rw [e]
    exact mul_mem_khat (sub_mem_khat (Foliation.Curves.Local.ThickTowers.div_mem_completionIn (hDK _ (hxK l)) (hxK l)) hA)
      (xpow_neg_mul_derivation_mem_completionIn hF _ (hxd l) hγ hh)
  · have hbb := (hT0.derivResidue_spec i q)
    have hA : F.valuePow (-(gam i)) * bbar i q ∈ completionIn K :=
      hL2.1 (xpow_neg_mul_mem_Kh_of_close hF hL1 hL2 hB hgi (hDK _ (htK q)) hbb.1 hbb.2)
    have e : F.valuePow (-(γ + gam i)) * (((F.valuePow (gam i) • D0 i) (F.residueCoord q) - bbar i q) *
        basisDerivationExtension cn (.inr (.inl q)) h) = (D0 i (F.residueCoord q) - F.valuePow (-(gam i)) * bbar i q) *
        (F.valuePow (-γ) * basisDerivationExtension cn (.inr (.inl q)) h) := by
      rw [Derivation.smul_apply, smul_eq_mul, hP]
      linear_combination (D0 i (F.residueCoord q) * (F.valuePow (-γ) * basisDerivationExtension cn (.inr (.inl q)) h)) * hXi
    rw [e]
    exact mul_mem_khat (sub_mem_khat (hDK _ (htK q)) hA)
      (xpow_neg_mul_derivation_mem_completionIn hF _ (hinv (.inr (.inl q)) (Or.inr ⟨q, rfl⟩)) hγ hh)

end

end Foliation.AllRanks.Local.TerminalTower
