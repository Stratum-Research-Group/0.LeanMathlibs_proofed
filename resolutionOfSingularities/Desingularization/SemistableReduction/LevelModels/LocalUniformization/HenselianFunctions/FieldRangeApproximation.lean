import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HomogeneousApproximation
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem exists_mem_fieldRange_near_mul_eval_pow [CompleteSpace Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hT : HenselianIsRestrictedPowerSeries.{u})
    (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) :
    ∃ (ζ κ : Ω) (Nn m₀ : ℕ) (H : MvPolynomial (Fin X.e) Ω), ζ ∈ D.Y.Q.fieldRange ∧ ‖ζ‖ ≤ 1 ∧
      κ ∈ closureSubfield K ∧ ‖κ‖ = 1 ∧ 0 < Nn ∧ 0 < m₀ ∧ H.IsHomogeneous m₀ ∧ CoeffsMemClosure K H ∧ ‖eval D.Y.s' H‖ = 1 ∧
      ‖ζ - κ * (eval D.Y.s' H) ^ Nn‖ < 1 := by
  have hw := isAdmissibleBase_of_isLargeExtension hB
  have hA := HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw
  obtain ⟨b, γ, m₀, H, hm₀, hγ0, hγS, ⟨h₀, hh₀K, hh₀⟩, hHhom, hHS, hHn, hy, hyy⟩ := exists_isHomogeneous_near_baseEmbedding_mul_pow hT hG hL D
  have hxK : ∀ i, X.C₃.x i ∈ K := fun i => mem_of_mem_ring X.C₃ (X.C₃.x_mem i).1
  let x : Fin X.C₃.r → K := fun i => ⟨X.C₃.x i, hxK i⟩
  have hx : ValuesMulIndependent k (restrictValuation (normValuation Ω) K) x := (valuesMulIndependent_restrictValuation_iff x).2 X.C₃.valIndep
  have hmax : ∀ y : Fin (X.C₃.r + 1) → K, ¬ ValuesMulIndependent k (restrictValuation (normValuation Ω) K) y := fun y hy' => by
    have := le_rationalRank hw hA hK.1 (x := fun i => (y i : Ω)) (fun i => (y i).2) ((valuesMulIndependent_restrictValuation_iff y).1 hy')
    rw [← X.C₃.r_eq] at this; omega
  have hh₀0 : (⟨h₀, hh₀K⟩ : K) ≠ 0 := fun h => by
    have : h₀ = 0 := congrArg Subtype.val h
    rw [this, norm_zero] at hh₀; exact (norm_pos_iff.2 hγ0).ne hh₀
  obtain ⟨Nn, α, c, hN, hc, hα⟩ := exists_nnnorm_pow_eq_mul_prod_of_maximal hx hmax ⟨h₀, hh₀K⟩ hh₀0
  let XαK : K := algebraMap k K c * ∏ i, x i ^ α i
  have hXα : (XαK : Ω) = algebraMap k Ω c * ∏ i, X.C₃.x i ^ α i := by
    show K.val XαK = _
    simp only [XαK, map_mul, map_prod, map_zpow₀]; rfl
  have hXα0 : (XαK : Ω) ≠ 0 := by
    rw [hXα]
    exact mul_ne_zero ((map_ne_zero _).2 hc) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (X.C₃.valIndep.1 i))
  have hXαn : ‖(XαK : Ω)‖ = ‖γ‖ ^ Nn := by
    have h1 := congrArg (fun z : ℝ≥0 => (z : ℝ)) hα
    simp only [NNReal.coe_pow, NNReal.coe_mul, coe_nnnorm, NNReal.coe_prod, NNReal.coe_zpow] at h1
    rw [hXα, norm_mul, norm_prod]; simp only [norm_zpow]; rw [← h1, hh₀]
  choose hxi ε hε heq using fun i => exists_baseEmbedding_boundaryCoord_eq_mul D i
  have hQX : D.Q₀ XαK = (XαK : Ω) * ∏ i, ε i ^ α i := by
    simp only [XαK, map_mul, map_prod, map_zpow₀]
    rw [hXα, AlgHom.commutes, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_zpow, ← heq i]
  have hE : ‖(∏ i, ε i ^ α i) - 1‖ < 1 := norm_prod_sub_one_lt_one _ fun i _ => norm_zpow_sub_one_lt_one (hε i) _
  have hE0 : (∏ i, ε i ^ α i) ≠ 0 := fun h => by rw [h, zero_sub, norm_neg, norm_one] at hE; exact lt_irrefl _ hE
  set E := ∏ i, ε i ^ α i with hEdef
  set y := D.Q₀ (b : K) * D.Y.u ^ m₀ / γ with hydef
  set y₀ := eval D.Y.s' H with hy₀def
  set κ := γ ^ Nn / (XαK : Ω) with hκdef
  have hκS : κ ∈ closureSubfield K := div_mem (pow_mem hγS _) (mem_closureSubfield_of_mem XαK.2)
  have hκn : ‖κ‖ = 1 := by rw [hκdef, norm_div, norm_pow, hXαn, div_self (pow_pos (norm_pos_iff.2 hγ0) _).ne']
  set ζ := (D.Q₀ (b : K) * D.Y.u ^ m₀) ^ Nn / D.Q₀ XαK with hζdef
  have hζe : ζ = κ * y ^ Nn * E⁻¹ := by
    rw [hζdef, hQX, hκdef, hydef]
    field_simp
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hγ0)]
  have hζF : ζ ∈ D.Y.Q.fieldRange :=
    div_mem (pow_mem (mul_mem (baseEmbedding_mem_embedding_fieldRange D _) (pow_mem (gaussVariable_mem_embedding_fieldRange D) _)) _) (baseEmbedding_mem_embedding_fieldRange D _)
  have hEi : ‖E⁻¹ - 1‖ < 1 := norm_inv_sub_one_lt_one hE
  have hEin : ‖E⁻¹‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one hEi
  have hζn : ‖ζ‖ ≤ 1 := by rw [hζe, norm_mul, norm_mul, norm_pow, hκn, hy, hEin]; simp
  have hclose : ‖ζ - κ * y₀ ^ Nn‖ < 1 := by
    rw [hζe, show κ * y ^ Nn * E⁻¹ - κ * y₀ ^ Nn = κ * (y ^ Nn * (E⁻¹ - 1) + (y ^ Nn - y₀ ^ Nn)) by ring,
      norm_mul, hκn, one_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow, hy, one_pow, one_mul]; exact hEi
    · exact norm_pow_sub_pow_lt_one hy.le hHn.le hyy Nn
  exact ⟨ζ, κ, Nn, m₀, H, hζF, hζn, hκS, hκn, hN, hm₀, hHhom, hHS, hHn, hclose⟩

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
