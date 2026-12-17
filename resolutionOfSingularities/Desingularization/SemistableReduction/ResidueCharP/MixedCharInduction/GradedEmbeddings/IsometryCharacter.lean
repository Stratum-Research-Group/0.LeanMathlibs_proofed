import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometryNearQuotient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeriesExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeries
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_C_zero RealHahnSeriesField.coeff_add RealHahnSeriesField.coeff_eq_zero_of_lt_order RealHahnSeriesField.coeff_order_ne_zero RealHahnSeriesField.coeff_sub RealHahnSeriesField.ext RealHahnSeriesField.norm_C_le_one RealHahnSeriesField.norm_le_norm_of_support_subset RealHahnSeriesField.norm_lt_exp_iff RealHahnSeriesField.norm_of_ne_zero RealHahnSeriesField.order_mul ExistsAutMovingCoeffTwoGrounds SupportInValueGroup ResidueFieldOfClass.integerSubring ResidueFieldOfClass.coeff_zero_eq_of_norm_sub_lt_one ResidueFieldOfClass.coeff_zero_mul ResidueFieldOfClass.exists_mem_gradedTrivial_smul_toNearQuotient_eq ResidueFieldOfClass.leadingCoeffHom ResidueFieldOfClass.norm_sub_lt_one_of_coeff_zero_eq ResidueFieldOfClass.order_eq_of_norm_eq ResidueFieldOfClass.twistCoeff ResidueFieldOfClass.twistCoeff_coeff ResidueFieldOfClass.twistCoeff_mul CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.LeastCoefficient
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
section
variable {k₀ k K κ : Type*} [Field k₀] [Field k] [Field K] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k K] [Algebra k (OfResidueField κ)]
  [Algebra k₀ κ]

theorem exists_isometry_coeff_eq_mul_character {c : ℝ → κ} (h0 : c 0 = 1) (hc : ∀ a b, c (a + b) = c a * c b)
    (hk : ∀ (a : k) (γ : ℝ), (algebraMap k (OfResidueField κ) a).coeff γ ≠ 0 → c γ = 1) :
    ∃ g : isometries k (OfResidueField κ), ∀ x γ, ((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) x).coeff γ = c γ * x.coeff γ := by
  have h1 : ∀ a, c (-a) * c a = 1 := fun a => by rw [← hc, neg_add_cancel, h0]
  have h : ∀ a, c a ≠ 0 := fun a => right_ne_zero_of_mul_eq_one (h1 a)
  have he : c (TeichmullerSeries.Parameters.e κ) = 1 := by
    obtain ⟨d, hd0, hd⟩ := exists_ne_zero_order_algebraMap_eq_e k κ
    have h2 := TeichmullerSeries.coeff_order_ne_zero ((map_ne_zero_iff _ (algebraMap k (OfResidueField κ)).injective).2 hd0)
    rw [hd] at h2
    exact hk d _ h2
  let e : OfResidueField κ ≃ₐ[k] OfResidueField κ :=
    { toFun := MovesAndTwists.twist c
      invFun := MovesAndTwists.twist fun γ => c (-γ)
      left_inv := fun x => TeichmullerSeries.ext fun γ => by
        rw [MovesAndTwists.coeff_twist, MovesAndTwists.coeff_twist, ← mul_assoc, h1, one_mul]
      right_inv := fun x => TeichmullerSeries.ext fun γ => by
        rw [MovesAndTwists.coeff_twist, MovesAndTwists.coeff_twist, ← mul_assoc, mul_comm (c γ), h1, one_mul]
      map_mul' := MovesAndTwists.twist_mul hc h he
      map_add' := MovesAndTwists.twist_add hc h he
      commutes' := fun a => TeichmullerSeries.ext fun γ => by
        rw [MovesAndTwists.coeff_twist]
        by_cases h' : (algebraMap k (OfResidueField κ) a).coeff γ = 0
        · rw [h', mul_zero]
        · rw [hk a γ h', one_mul] }
  refine ⟨⟨e, fun x => le_antisymm (TeichmullerSeries.norm_le_of_support_subset fun γ hγ => ?_)
    (TeichmullerSeries.norm_le_of_support_subset fun γ hγ => ?_)⟩, fun _ _ => rfl⟩
  · change c γ * x.coeff γ = 0
    rw [hγ, mul_zero]
  · exact (mul_eq_zero.1 hγ).resolve_left (h γ)

theorem exists_residueAut_eq_one_hasSameLeadingTerms [hT : CompatibleResidueGround k₀ k κ] [hS : ExponentsInValueGroup k κ] [IsAlgClosed κ] {P Q : K →ₐ[k] OfResidueField κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖)
    (hr : ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = (P f).coeff 0) :
    ∃ g : isometries k (OfResidueField κ), hT.residueAut g = 1 ∧
      HasSameLeadingTerms (((g : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp P) Q := by
  let φ : Additive Kˣ →+ ℝ := AddMonoidHom.mk' (fun f => (P (f.toMul : Kˣ)).order) fun f g => by
    simp only [toMul_add, Units.val_mul, map_mul]
    exact TeichmullerSeries.order_mul (by simp) (by simp)
  have ho : ∀ f : Kˣ, (Q f).order = (P f).order := fun f => MovesAndTwists.ord_eq_of_norm_eq (by simp) (hn f)
  obtain ⟨c, h0, hc, h⟩ := ResidueFieldOfClass.exists_exp_hom_comp_eq_of_ker_le φ (MovesAndTwists.leadingCoeffHom Q / MovesAndTwists.leadingCoeffHom P) fun f hf => by
    have h1 : (P f).order = 0 := hf
    rw [MonoidHom.div_apply, div_eq_one]
    refine Units.ext ?_
    change (Q f).coeff (Q f).order = (P f).coeff (P f).order
    rw [ho, h1]
    exact hr f (by rw [TeichmullerSeries.norm_eq_exp_neg_order (by simp), h1]; simp)
  have hk : ∀ (a : k) (γ : ℝ), (algebraMap k (OfResidueField κ) a).coeff γ ≠ 0 → c γ = 1 := fun a γ ha => by
    obtain ⟨d, hd0, hd⟩ := hS.supp a γ ha
    have hd' : algebraMap k K d ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 hd0
    have hx : algebraMap k (OfResidueField κ) d ≠ 0 := (map_ne_zero_iff _ (algebraMap k (OfResidueField κ)).injective).2 hd0
    have h3 := h (Units.mk0 (algebraMap k K d) hd')
    rw [MonoidHom.div_apply, Units.val_div_eq_div_val] at h3
    change c (P (algebraMap k K d)).order = (Q (algebraMap k K d)).coeff (Q (algebraMap k K d)).order /
      (P (algebraMap k K d)).coeff (P (algebraMap k K d)).order at h3
    rw [P.commutes, Q.commutes, div_self (TeichmullerSeries.coeff_order_ne_zero hx), hd] at h3
    exact h3
  obtain ⟨g, hg⟩ := exists_isometry_coeff_eq_mul_character h0 hc hk
  refine ⟨g, AlgEquiv.ext fun a => by rw [hT.residueAut_apply, hg, h0, one_mul, TeichmullerSeries.coeff_teichmullerHom_zero]; rfl,
    fun f hf => ?_⟩
  change ‖Q f - (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (P f)‖ < ‖(g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (P f)‖
  have hP : P f ≠ 0 := by simpa using hf
  rw [isometries.norm_apply, TeichmullerSeries.norm_eq_exp_neg_order hP, TeichmullerSeries.norm_sub_lt_exp_neg_iff]
  intro δ hδ
  have h2 : (Q f).order = (P f).order := ho (Units.mk0 f hf)
  rw [hg]
  rcases hδ.lt_or_eq with hδ | rfl
  · rw [TeichmullerSeries.coeff_eq_zero_of_lt_order hδ, TeichmullerSeries.coeff_eq_zero_of_lt_order (h2 ▸ hδ), mul_zero]
  · have h3 := h (Units.mk0 f hf)
    rw [MonoidHom.div_apply, Units.val_div_eq_div_val] at h3
    change c (P f).order = (Q f).coeff (Q f).order / (P f).coeff (P f).order at h3
    rw [h3, div_mul_cancel₀ _ (TeichmullerSeries.coeff_order_ne_zero hP), h2]

theorem exists_smul_toNearQuotient_eq_residueAut_eq [hT : CompatibleResidueGround k₀ k κ] [ExponentsInValueGroup k κ] [IsAlgClosed κ] {P Q : K →ₐ[k] OfResidueField κ}
    (hn : ∀ f, ‖Q f‖ = ‖P f‖) (τ : κ ≃ₐ[k₀] κ) (hr : ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = τ ((P f).coeff 0)) :
    ∃ g : isometries k (OfResidueField κ), g • toNearQuotient P = toNearQuotient Q ∧ hT.residueAut g = τ := by
  obtain ⟨g, h1, h2⟩ := exists_residueAut_eq_one_hasSameLeadingTerms
    (P := ((hT.coeffAut τ : OfResidueField κ ≃ₐ[k] OfResidueField κ) : OfResidueField κ →ₐ[k] OfResidueField κ).comp P) (Q := Q)
    (fun f => (hn f).trans (isometries.norm_apply (hT.coeffAut τ) (P f)).symm)
    (fun f hf => hr f ((isometries.norm_apply (hT.coeffAut τ) (P f)).symm.trans_le hf))
  obtain ⟨u, h3, h4⟩ := MovesAndTwists.exists_gradedTrivial_smul_toNearQuotient_eq h2
  refine ⟨u * (g * hT.coeffAut τ), by rw [mul_smul, mul_smul]; exact h4, ?_⟩
  rw [map_mul, map_mul, hT.residueAut_eq_one_of_mem_gradedTrivial h3, h1, one_mul, one_mul]
  exact AlgEquiv.ext (hT.residueAut_coeffAut τ)

theorem exists_algEquiv_coeff_zero_eq_of_norm_eq [hT : CompatibleResidueGround k₀ k κ] [IsAlgClosed κ] {P Q : K →ₐ[k] OfResidueField κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖)
    (hP : (algebraicMatroid k₀ κ).IsRkFinite (hT.residueFieldOfPoint P)) :
    ∃ τ : κ ≃ₐ[k₀] κ, ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = τ ((P f).coeff 0) := by
  have hw : ∀ x : hT.residueFieldOfPoint P, ∃ c : κ, ∀ f, ‖P f‖ ≤ 1 → (x : κ) = (P f).coeff 0 → c = (Q f).coeff 0 := by
    rintro ⟨_, f, hf, rfl⟩
    refine ⟨_, fun g hg e => MovesAndTwists.coeff_zero_eq_of_norm_sub_lt_one (x := Q f) ?_⟩
    rw [← map_sub, hn, map_sub]
    exact MovesAndTwists.norm_sub_lt_one_of_coeff_zero_eq hf hg e
  choose s hs using hw
  have ha : ∀ a : k₀, s (algebraMap k₀ _ a) = algebraMap k₀ κ a := fun a => by
    rw [hs _ (algebraMap k K (hT.residueLift a)), Q.commutes, hT.coeff_zero_algebraMap_groundLift]
    · rw [P.commutes]
      exact hT.norm_algebraMap_residueLift_le_one _
    · rw [P.commutes, hT.coeff_zero_algebraMap_groundLift]
      rfl
  let σ : hT.residueFieldOfPoint P →ₐ[k₀] κ :=
    { toFun := s
      map_one' := by simpa using ha 1
      map_zero' := by simpa using ha 0
      commutes' := ha
      map_mul' := fun x y => by
        obtain ⟨f, hf, e⟩ := x.2
        obtain ⟨g, hg, e'⟩ := y.2
        rw [hs x f hf e, hs y g hg e', hs (x * y) (f * g), map_mul, MovesAndTwists.coeff_zero_mul] <;>
          simp only [hn, hf, hg, map_mul]
        · exact (MovesAndTwists.integers κ).mul_mem hf hg
        · rw [MovesAndTwists.coeff_zero_mul hf hg, ← e, ← e']
          rfl
      map_add' := fun x y => by
        obtain ⟨f, hf, e⟩ := x.2
        obtain ⟨g, hg, e'⟩ := y.2
        rw [hs x f hf e, hs y g hg e', hs (x + y) (f + g), map_add, MovesAndTwists.coeff_zero_add] <;>
          simp only [hn, hf, hg, map_add]
        · exact (MovesAndTwists.integers κ).add_mem hf hg
        · rw [MovesAndTwists.coeff_zero_add hf hg, ← e, ← e']
          rfl }
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_injective (trdeg_lt_of_isRkFinite_range (hT.residueFieldOfPoint P).val Subtype.val_injective
    (by rwa [show range (hT.residueFieldOfPoint P).val = hT.residueFieldOfPoint P from Subtype.range_coe])) (hT.residueFieldOfPoint P).val σ
    Subtype.val_injective (σ : hT.residueFieldOfPoint P →+* κ).injective
  exact ⟨τ, fun f hf => ((hτ ⟨_, f, hf, rfl⟩).trans (hs _ f hf rfl)).symm⟩

end

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.CompatibleResidueGround
