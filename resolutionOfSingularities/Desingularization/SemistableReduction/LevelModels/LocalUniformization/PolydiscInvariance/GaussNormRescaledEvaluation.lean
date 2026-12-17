import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TaylorCoefficientPolynomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem gaussNorm_rescaleBy_eval₂ (hGE : GaussExtensionProperties vk) {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (b : Fin s)
    (η η₁ : SeminormPoint vk K) (η' η₁' : SeminormPoint vk K') (q : PowerSeriesHom vk K σ) (q' ψ : PowerSeriesHom vk K' σ) (R : Subalgebra vk.integer K)
    (hV : IsPurelyTranscendentalBy i v) (hc : ∀ a, 0 < c a) (hG : IsGaussExtension i v c η η') (hG1 : IsGaussExtension i v c η₁ η₁')
    (hP : IsGaussPointOfBall η q R (c b) η₁) (hE : IsExtensionFixing i v q q') (hψ : ∀ f, ψ f = rescaleBy (fun _ => v b) q' f)
    (P : MvPolynomial (Fin s) K) (hPR : ∀ m, P.coeff m ∈ R) :
    (∀ d, coeff d (ψ (MvPolynomial.eval₂ (i : K →+* K') v P)) ∈ η'.R ∧
      η'.v (coeff d (ψ (MvPolynomial.eval₂ (i : K →+* K') v P))) ≤ η₁'.v (MvPolynomial.eval₂ (i : K →+* K') v P)) ∧
    GlobalPrincipalization.gaussNorm η' (ψ (MvPolynomial.eval₂ (i : K →+* K') v P)) = η₁'.v (MvPolynomial.eval₂ (i : K →+* K') v P) := by
  set y := MvPolynomial.eval₂ (i : K →+* K') v P with hy
  have hv' : ∀ a, v a ∈ η'.R ∧ η'.v (v a) = c a := fun a => ⟨((hGE.top hV hG hc).2 a).1, hG.2.2.1 a⟩
  have htop1 : η₁.R = ⊤ := hP.1
  have htop1' : η₁'.R = ⊤ := ((hGE.top hV hG1 hc).1).2 htop1
  have hv1 : ∀ a, v a ∈ η₁'.R ∧ η₁'.v (v a) = c a := fun a => ⟨by rw [htop1']; trivial, hG1.2.2.1 a⟩
  have hcb : 0 < c b := hc b
  have hc0 : ∀ a, 0 ≤ c a := fun a => (hc a).le
  have hlow1 : ∀ m, η₁.v (P.coeff m) * radiusPow c m ≤ η₁'.v y :=
    fun m => hG1.2.2.2 P (fun d => by rw [htop1]; trivial) m
  have hB : ∀ m d, coeff d (q (P.coeff m)) ∈ η.R ∧
      η.v (coeff d (q (P.coeff m))) * c b ^ Finsupp.degree d ≤ η₁.v (P.coeff m) := fun m d =>
    ⟨(hP.2 _ (hPR m)).1.1 d, by have := (hP.2 _ (hPR m)).1.2 d; rwa [radiusPow_const] at this⟩
  have hy1 : 0 ≤ η₁'.v y := η₁'.nonneg y
  have hz : ∀ d, MvPolynomial.eval₂ (i : K →+* K') v (taylorCoeffPoly q d P) ∈ η'.R ∧
      η'.v (MvPolynomial.eval₂ (i : K →+* K') v (taylorCoeffPoly q d P)) ≤ η₁'.v y / c b ^ Finsupp.degree d := by
    intro d
    have hpos : 0 < c b ^ Finsupp.degree d := pow_pos hcb _
    refine eval₂_mem_support_and_le i v c η η' hG.1 hv' (taylorCoeffPoly q d P) (fun m => by rw [taylorCoeffPoly_coeff]; exact (hB m d).1)
      (div_nonneg hy1 hpos.le) (fun m => ?_)
    rw [taylorCoeffPoly_coeff, le_div_iff₀ hpos]
    calc η.v (coeff d (q (P.coeff m))) * radiusPow c m * c b ^ Finsupp.degree d
        = (η.v (coeff d (q (P.coeff m))) * c b ^ Finsupp.degree d) * radiusPow c m := by ring
      _ ≤ η₁.v (P.coeff m) * radiusPow c m := mul_le_mul_of_nonneg_right (hB m d).2 (radiusPow_nonneg hc0 m)
      _ ≤ η₁'.v y := hlow1 m
  have hval : ∀ d, η'.v (coeff d (ψ y)) =
      c b ^ Finsupp.degree d * η'.v (MvPolynomial.eval₂ (i : K →+* K') v (taylorCoeffPoly q d P)) := by
    intro d
    rw [hy, coeff_rescaleBy_eval₂ i v b q q' ψ hE hψ P d, η'.mul _ (η'.R.pow_mem (hv' b).1 _) _ (hz d).1,
      toFun_pow η' (hv' b).1, (hv' b).2]
  have hCoeffMemAndBound : ∀ d, coeff d (ψ y) ∈ η'.R ∧ η'.v (coeff d (ψ y)) ≤ η₁'.v y := by
    intro d
    have hpos : 0 < c b ^ Finsupp.degree d := pow_pos hcb _
    refine ⟨?_, ?_⟩
    · rw [hy, coeff_rescaleBy_eval₂ i v b q q' ψ hE hψ P d]
      exact η'.R.mul_mem (η'.R.pow_mem (hv' b).1 _) (hz d).1
    · rw [hval d]
      calc c b ^ Finsupp.degree d * η'.v (MvPolynomial.eval₂ (i : K →+* K') v (taylorCoeffPoly q d P))
          ≤ c b ^ Finsupp.degree d * (η₁'.v y / c b ^ Finsupp.degree d) :=
            mul_le_mul_of_nonneg_left (hz d).2 hpos.le
        _ = η₁'.v y := by field_simp
  have hbdd : BddAbove (Set.range fun d => η'.v (coeff d (ψ y))) :=
    ⟨η₁'.v y, by rintro _ ⟨d, rfl⟩; exact (hCoeffMemAndBound d).2⟩
  refine ⟨hCoeffMemAndBound, le_antisymm (ciSup_le fun d => (hCoeffMemAndBound d).2) ?_⟩
  have hg0 : 0 ≤ GlobalPrincipalization.gaussNorm η' (ψ y) := le_trans (η'.nonneg _) (le_ciSup hbdd 0)
  refine (eval₂_mem_support_and_le i v c η₁ η₁' hG1.1 hv1 P (fun m => by rw [htop1]; trivial) hg0 (fun m => ?_)).2
  obtain ⟨d₀, hd₀⟩ := (hP.2 _ (hPR m)).2
  have hl := hG.2.2.2 (taylorCoeffPoly q d₀ P) (fun m' => by rw [taylorCoeffPoly_coeff]; exact (hB m' d₀).1) m
  rw [taylorCoeffPoly_coeff] at hl
  calc η₁.v (P.coeff m) * radiusPow c m
      = c b ^ Finsupp.degree d₀ * (η.v (coeff d₀ (q (P.coeff m))) * radiusPow c m) := by rw [← hd₀]; ring
    _ ≤ c b ^ Finsupp.degree d₀ * η'.v (MvPolynomial.eval₂ (i : K →+* K') v (taylorCoeffPoly q d₀ P)) :=
        mul_le_mul_of_nonneg_left hl (pow_nonneg hcb.le _)
    _ = η'.v (coeff d₀ (ψ y)) := (hval d₀).symm
    _ ≤ GlobalPrincipalization.gaussNorm η' (ψ y) := le_ciSup hbdd d₀

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
