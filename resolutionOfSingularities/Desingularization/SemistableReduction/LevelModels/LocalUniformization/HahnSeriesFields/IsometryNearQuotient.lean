import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueIntermediateFieldMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AutomorphismMovingCoefficient
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

section
variable {k₀ k K κ : Type*} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)]
  [Algebra k₀ κ] [Algebra k₀ k]

theorem exists_isometry_coeff_eq_mul {c : ℝ → κ} (h0 : c 0 = 1) (hc : ∀ a b, c (a + b) = c a * c b)
    (hk : ∀ (a : k) (γ : ℝ), (algebraMap k (RealHahnSeriesField κ) a).coeff γ ≠ 0 → c γ = 1) :
    ∃ g : isometries k (RealHahnSeriesField κ), ∀ x γ, ((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) x).coeff γ = c γ * x.coeff γ := by
  have h1 : ∀ a, c (-a) * c a = 1 := fun a => by rw [← hc, neg_add_cancel, h0]
  have h : ∀ a, c a ≠ 0 := fun a => right_ne_zero_of_mul_eq_one (h1 a)
  let e : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ :=
    { toFun := ResidueFieldOfClass.twistCoeff c
      invFun := ResidueFieldOfClass.twistCoeff fun γ => c (-γ)
      left_inv := fun x => RealHahnSeriesField.ext fun γ => by
        rw [ResidueFieldOfClass.twistCoeff_coeff, ResidueFieldOfClass.twistCoeff_coeff, ← mul_assoc, h1, one_mul]
      right_inv := fun x => RealHahnSeriesField.ext fun γ => by
        rw [ResidueFieldOfClass.twistCoeff_coeff, ResidueFieldOfClass.twistCoeff_coeff, ← mul_assoc, mul_comm (c γ), h1, one_mul]
      map_mul' := ResidueFieldOfClass.twistCoeff_mul hc h
      map_add' := fun x y => RealHahnSeriesField.ext fun γ => by simp only [ResidueFieldOfClass.twistCoeff_coeff, RealHahnSeriesField.coeff_add, mul_add]
      commutes' := fun a => RealHahnSeriesField.ext fun γ => by
        rw [ResidueFieldOfClass.twistCoeff_coeff]
        by_cases h' : (algebraMap k (RealHahnSeriesField κ) a).coeff γ = 0
        · rw [h', mul_zero]
        · rw [hk a γ h', one_mul] }
  refine ⟨⟨e, fun x => le_antisymm (RealHahnSeriesField.norm_le_norm_of_support_subset fun γ hγ => ?_)
    (RealHahnSeriesField.norm_le_norm_of_support_subset fun γ hγ => ?_)⟩, fun _ _ => rfl⟩
  · change c γ * x.coeff γ = 0
    rw [hγ, mul_zero]
  · exact (mul_eq_zero.1 hγ).resolve_left (h γ)

theorem exists_isometry_hasSameLeadingTerms_comp [hT : CoeffsInBaseField k₀ k κ] [hS : SupportInValueGroup k κ] [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeriesField κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖)
    (hr : ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = (P f).coeff 0) :
    ∃ g : isometries k (RealHahnSeriesField κ), hT.residueAutHom g = 1 ∧
      HasSameLeadingTerms (((g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp P) Q := by
  let φ : Additive Kˣ →+ ℝ := AddMonoidHom.mk' (fun f => (P (f.toMul : Kˣ)).order) fun f g => by
    simp only [toMul_add, Units.val_mul, map_mul]
    exact RealHahnSeriesField.order_mul (by simp) (by simp)
  have ho : ∀ f : Kˣ, (Q f).order = (P f).order := fun f => ResidueFieldOfClass.order_eq_of_norm_eq (by simp) (hn f)
  obtain ⟨c, h0, hc, h⟩ := ResidueFieldOfClass.exists_exp_hom_comp_eq_of_ker_le φ (ResidueFieldOfClass.leadingCoeffHom Q / ResidueFieldOfClass.leadingCoeffHom P) fun f hf => by
    have h1 : (P f).order = 0 := hf
    rw [MonoidHom.div_apply, div_eq_one]
    refine Units.ext ?_
    change (Q f).coeff (Q f).order = (P f).coeff (P f).order
    rw [ho, h1]
    exact hr f (by rw [RealHahnSeriesField.norm_of_ne_zero (by simp), h1]; simp)
  have hk : ∀ (a : k) (γ : ℝ), (algebraMap k (RealHahnSeriesField κ) a).coeff γ ≠ 0 → c γ = 1 := fun a γ ha => by
    obtain ⟨d, hd0, hd⟩ := hS.supp a γ ha
    have hd' : algebraMap k K d ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 hd0
    have hx : algebraMap k (RealHahnSeriesField κ) d ≠ 0 := (map_ne_zero_iff _ (algebraMap k (RealHahnSeriesField κ)).injective).2 hd0
    have h3 := h (Units.mk0 (algebraMap k K d) hd')
    rw [MonoidHom.div_apply, Units.val_div_eq_div_val] at h3
    change c (P (algebraMap k K d)).order = (Q (algebraMap k K d)).coeff (Q (algebraMap k K d)).order /
      (P (algebraMap k K d)).coeff (P (algebraMap k K d)).order at h3
    rw [P.commutes, Q.commutes, div_self (RealHahnSeriesField.coeff_order_ne_zero hx), hd] at h3
    exact h3
  obtain ⟨g, hg⟩ := exists_isometry_coeff_eq_mul h0 hc hk
  refine ⟨g, AlgEquiv.ext fun a => by rw [hT.residueAutHom_apply, hg, h0, one_mul, RealHahnSeriesField.coeff_C_zero]; rfl,
    fun f hf => ?_⟩
  change ‖Q f - (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (P f)‖ < ‖(g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) (P f)‖
  have hP : P f ≠ 0 := by simpa using hf
  rw [isometries.norm_apply, RealHahnSeriesField.norm_of_ne_zero hP, RealHahnSeriesField.norm_lt_exp_iff]
  intro δ hδ
  have h2 : (Q f).order = (P f).order := ho (Units.mk0 f hf)
  rw [RealHahnSeriesField.coeff_sub, hg]
  rcases hδ.lt_or_eq with hδ | rfl
  · rw [RealHahnSeriesField.coeff_eq_zero_of_lt_order hδ, RealHahnSeriesField.coeff_eq_zero_of_lt_order (h2 ▸ hδ), mul_zero, sub_zero]
  · have h3 := h (Units.mk0 f hf)
    rw [MonoidHom.div_apply, Units.val_div_eq_div_val] at h3
    change c (P f).order = (Q f).coeff (Q f).order / (P f).coeff (P f).order at h3
    rw [h3, div_mul_cancel₀ _ (RealHahnSeriesField.coeff_order_ne_zero hP), h2, sub_self]

theorem exists_isometry_smul_toNearQuotient_eq [hT : CoeffsInBaseField k₀ k κ] [SupportInValueGroup k κ] [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeriesField κ}
    (hn : ∀ f, ‖Q f‖ = ‖P f‖) (τ : κ ≃ₐ[k₀] κ) (hr : ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = τ ((P f).coeff 0)) :
    ∃ g : isometries k (RealHahnSeriesField κ), g • toNearQuotient P = toNearQuotient Q ∧ hT.residueAutHom g = τ := by
  obtain ⟨g, h1, h2⟩ := exists_isometry_hasSameLeadingTerms_comp
    (P := ((hT.coeffAction τ : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) : RealHahnSeriesField κ →ₐ[k] RealHahnSeriesField κ).comp P) (Q := Q)
    (fun f => (hn f).trans (isometries.norm_apply (hT.coeffAction τ) (P f)).symm)
    (fun f hf => hr f ((isometries.norm_apply (hT.coeffAction τ) (P f)).symm.trans_le hf))
  obtain ⟨u, h3, h4⟩ := ResidueFieldOfClass.exists_mem_gradedTrivial_smul_toNearQuotient_eq h2
  refine ⟨u * (g * hT.coeffAction τ), by rw [mul_smul, mul_smul]; exact h4, ?_⟩
  rw [map_mul, map_mul, hT.residueAutHom_eq_one_of_mem_gradedTrivial h3, h1, one_mul, one_mul]
  exact AlgEquiv.ext (hT.residueAutHom_coeffAction τ)

theorem exists_algEquiv_coeff_zero_eq_of_norm_eq [hT : CoeffsInBaseField k₀ k κ] [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeriesField κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖)
    (hP : (algebraicMatroid k₀ κ).IsRkFinite (hT.residueIntermediateField P)) :
    ∃ τ : κ ≃ₐ[k₀] κ, ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = τ ((P f).coeff 0) := by
  have hw : ∀ x : hT.residueIntermediateField P, ∃ c : κ, ∀ f, ‖P f‖ ≤ 1 → (x : κ) = (P f).coeff 0 → c = (Q f).coeff 0 := by
    rintro ⟨_, f, hf, rfl⟩
    refine ⟨_, fun g hg e => ResidueFieldOfClass.coeff_zero_eq_of_norm_sub_lt_one (x := Q f) ?_⟩
    rw [← map_sub, hn, map_sub]
    exact ResidueFieldOfClass.norm_sub_lt_one_of_coeff_zero_eq hf hg e
  choose s hs using hw
  have ha : ∀ a : k₀, s (algebraMap k₀ _ a) = algebraMap k₀ κ a := fun a => by
    rw [hs _ (algebraMap k K (algebraMap k₀ k a)), Q.commutes, hT.const, RealHahnSeriesField.coeff_C_zero]
    · rw [P.commutes, hT.const]
      exact RealHahnSeriesField.norm_C_le_one _
    · rw [P.commutes, hT.const, RealHahnSeriesField.coeff_C_zero]
      rfl
  let σ : hT.residueIntermediateField P →ₐ[k₀] κ :=
    { toFun := s
      map_one' := by simpa using ha 1
      map_zero' := by simpa using ha 0
      commutes' := ha
      map_mul' := fun x y => by
        obtain ⟨f, hf, e⟩ := x.2
        obtain ⟨g, hg, e'⟩ := y.2
        rw [hs x f hf e, hs y g hg e', hs (x * y) (f * g), map_mul, ResidueFieldOfClass.coeff_zero_mul] <;>
          simp only [hn, hf, hg, map_mul]
        · exact (ResidueFieldOfClass.integerSubring κ).mul_mem hf hg
        · rw [ResidueFieldOfClass.coeff_zero_mul hf hg, ← e, ← e']
          rfl
      map_add' := fun x y => by
        obtain ⟨f, hf, e⟩ := x.2
        obtain ⟨g, hg, e'⟩ := y.2
        rw [hs x f hf e, hs y g hg e', hs (x + y) (f + g), map_add, RealHahnSeriesField.coeff_add] <;>
          simp only [map_add]
        · exact (ResidueFieldOfClass.integerSubring κ).add_mem hf hg
        · rw [RealHahnSeriesField.coeff_add, ← e, ← e']
          rfl }
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_injective (trdeg_lt_of_isRkFinite_range (hT.residueIntermediateField P).val Subtype.val_injective
    (by rwa [show range (hT.residueIntermediateField P).val = hT.residueIntermediateField P from Subtype.range_coe])) (hT.residueIntermediateField P).val σ
    Subtype.val_injective (σ : hT.residueIntermediateField P →+* κ).injective
  exact ⟨τ, fun f hf => ((hτ ⟨_, f, hf, rfl⟩).trans (hs _ f hf rfl)).symm⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
