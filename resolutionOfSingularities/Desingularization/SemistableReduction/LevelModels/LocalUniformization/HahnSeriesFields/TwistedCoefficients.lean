import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueFieldOfPoint
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BasePointStabilizer Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)]

def twistCoeff (c : ℝ → κ) (x : RealHahnSeriesField κ) : RealHahnSeriesField κ :=
  RealHahnSeriesField.mk (fun γ => c γ * x.coeff γ) (x.isWF_support.mono fun γ hγ e => hγ (by simp [e]))

theorem twistCoeff_coeff (c : ℝ → κ) (x : RealHahnSeriesField κ) (γ : ℝ) : (twistCoeff c x).coeff γ = c γ * x.coeff γ := rfl

theorem twistCoeff_mul {c : ℝ → κ} (hc : ∀ a b, c (a + b) = c a * c b) (h : ∀ a, c a ≠ 0)
    (x y : RealHahnSeriesField κ) : twistCoeff c (x * y) = twistCoeff c x * twistCoeff c y := by
  refine RealHahnSeriesField.ext fun γ => ?_
  have hs : ∀ x : RealHahnSeriesField κ, (twistCoeff c x).toHahnSeries.support = x.toHahnSeries.support := fun x => by
    ext δ
    change c δ * x.coeff δ ≠ 0 ↔ x.coeff δ ≠ 0
    simp [h]
  have h1 := HahnSeries.coeff_mul (x := x.toHahnSeries) (y := y.toHahnSeries) (a := γ)
  have h2 := HahnSeries.coeff_mul (x := (twistCoeff c x).toHahnSeries) (y := (twistCoeff c y).toHahnSeries) (a := γ)
  change c γ * (x.toHahnSeries * y.toHahnSeries).coeff γ = ((twistCoeff c x).toHahnSeries * (twistCoeff c y).toHahnSeries).coeff γ
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr (by congr 1 <;> simp [hs]) fun ij hij => ?_
  have h3 : ij.1 + ij.2 = γ := (Finset.mem_antidiagonal.1 hij).2.2
  change _ = (c ij.1 * x.toHahnSeries.coeff ij.1) * (c ij.2 * y.toHahnSeries.coeff ij.2)
  rw [← h3, hc]
  ring

theorem exists_exp_hom_comp_eq_of_ker_le [IsAlgClosed κ] {A : Type*} [CommGroup A] (φ : Additive A →+ ℝ)
    (ψ : A →* κˣ) (h : ∀ a, φ (Additive.ofMul a) = 0 → ψ a = 1) :
    ∃ c : ℝ → κ, c 0 = 1 ∧ (∀ a b, c (a + b) = c a * c b) ∧
      ∀ a, c (φ (Additive.ofMul a)) = ψ a := by
  let : DivisibleBy (Additive κˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : κ) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz
      exact x.toMul.ne_zero hz.symm
    exact ⟨Additive.ofMul (Units.mk0 z hz0), Additive.toMul.injective (Units.ext (by simpa using hz))⟩
  let : DivisibleBy (Additive κˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible (Additive κˣ)).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift φ) (QuotientAddGroup.kerLift_injective φ)
    (QuotientAddGroup.lift φ.ker ψ.toAdditive fun a ha => congrArg Additive.ofMul (h a.toMul ha))
  refine ⟨fun γ => ((χ γ).toMul : κˣ), by simp, fun a b => by simp, fun a => ?_⟩
  have := DFunLike.congr_fun hχ (QuotientAddGroup.mk (Additive.ofMul a))
  exact congrArg (fun z : Additive κˣ => ((z.toMul : κˣ) : κ)) this

theorem order_eq_of_norm_eq {x y : RealHahnSeriesField κ} (hx : x ≠ 0) (h : ‖y‖ = ‖x‖) : y.order = x.order := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h.symm)
  rw [RealHahnSeriesField.norm_of_ne_zero hx, RealHahnSeriesField.norm_of_ne_zero hy] at h
  exact neg_injective (Real.exp_injective h)

theorem coeff_order_mul {x y : RealHahnSeriesField κ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).coeff (x * y).order = x.coeff x.order * y.coeff y.order := by
  rw [RealHahnSeriesField.order_mul hx hy]
  have := HahnSeries.coeff_mul_order_add_order x.toHahnSeries y.toHahnSeries
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at this
  exact this

noncomputable def leadingCoeffHom (Q : K →ₐ[k] RealHahnSeriesField κ) : Kˣ →* κˣ :=
  MonoidHom.mk' (fun f => Units.mk0 ((Q f).coeff (Q f).order) (RealHahnSeriesField.coeff_order_ne_zero (by simp)))
    fun f g => Units.ext (by
      simp only [Units.val_mul, map_mul, Units.val_mk0]
      exact coeff_order_mul (by simp) (by simp))

theorem exists_mem_gradedTrivial_smul_toNearQuotient_eq [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeriesField κ} (h : HasSameLeadingTerms P Q) :
    ∃ g : isometries k (RealHahnSeriesField κ), (g : RealHahnSeriesField κ ≃ₐ[k] RealHahnSeriesField κ) ∈ gradedTrivial k (RealHahnSeriesField κ) ∧ g • toNearQuotient P = toNearQuotient Q := by
  have : IsAlgClosed (RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  obtain ⟨g, h1, h2⟩ := exists_gradedTrivial_smul_basePoint_eq (hahnField_sphericallyComplete κ) (P := P) ⟨toNearQuotient Q, toNearQuotient_mem_gradedClasses_iff.2 h⟩
  exact ⟨g, h1, congrArg Subtype.val h2⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass
