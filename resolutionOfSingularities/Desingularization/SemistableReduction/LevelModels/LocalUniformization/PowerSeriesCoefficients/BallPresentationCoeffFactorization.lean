import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPointConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DominationComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SmallBallPresentation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun q _ => R.mul_mem (hF _) (hG _)

theorem mem_span_singleton {z : Subalgebra vk.integer K} {g x : K} : x ∈ span z {g} ↔ ∃ a ∈ z, x = g * a := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩

theorem exists_coeff_mul_of_isLogCoordSystem {π : IdealSheaf vk K} {y : Subalgebra vk.integer K} {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool}
    {τ₀ : PowerSeriesHom vk K σ} (hL : IsLogCoordSystem π y x ε τ₀) {n₁ u₁ : K} (hn : n₁ ∈ monomials π y) (hu : u₁ ∈ y) (d : σ →₀ ℕ) :
    ∃ r ∈ y, coeff d (τ₀ (n₁ * u₁)) = n₁ * r := by
  obtain ⟨U, hU, -, hτ⟩ := hL.scales n₁ hn
  have hk := hL.keeps u₁ hu
  refine ⟨coeff d (U * τ₀ u₁), hasCoeffsIn_mul hU hk d, ?_⟩
  rw [map_mul, hτ, mul_assoc, coeff_C_mul]
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_coeff_isBallPresentation_eq_mul (hBallPresentationProperties : BallPresentationProperties vk) (i : K →ₐ[k] K') {T : K'} (π : IdealSheaf vk K) {y : Subalgebra vk.integer K}
    (hPt : IsPoint y) (hπ : π y ⊆ y) (hne : ∃ f ∈ π y, f ≠ 0) {z : Subalgebra vk.integer K'} (hle : y.map (i.restrictScalars vk.integer) ≤ z) (hT : T ∈ z)
    {p : LocalPresentation vk K'} (hp : IsBallPresentation i π y ![T] T p) {n₁ u₁ : K} (hn : n₁ ∈ monomials π y) (hu : u₁ ∈ y)
    (d : Fin p.N →₀ ℕ) (hd : d ≠ 0) : ∃ a ∈ z, coeff d (p.τ (i (n₁ * u₁))) = i n₁ * T * a := by
  obtain ⟨c, e, hb⟩ := (hBallPresentationProperties.pres_iff i T π y p).1 hp
  obtain ⟨τ₀, hL⟩ := (hBallPresentationProperties.pt π y c hPt hπ hne).1
  rw [hBallPresentationProperties.coef i T _ _ τ₀ p e hL.move hL.tr hL.sep hb]
  obtain ⟨r, hr, hrr⟩ := exists_coeff_mul_of_isLogCoordSystem hL hn hu (Finsupp.equivMapDomain e d)
  rw [hrr]
  have hdeg : Finsupp.degree d ≠ 0 := fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
  refine ⟨T ^ m * i r, z.mul_mem (z.pow_mem hT m) (hle ⟨r, hr, rfl⟩), ?_⟩
  rw [hm, pow_succ, map_mul]; ring

theorem coeff_subst_mem_of_hasCoeffsInWithoutConstant (hBallPresentationProperties : BallPresentationProperties vk) {N N' : ℕ} {z : Subalgebra vk.integer K'} {c : Fin N → MvPowerSeries (Fin N') K'}
    (hc : HasCoeffsInWithoutConstant (z : Set K') c) (S : Submodule z K') {F : MvPowerSeries (Fin N) K'}
    (hF : ∀ d, d ≠ 0 → coeff d F ∈ S) (d' : Fin N' →₀ ℕ) (hd' : d' ≠ 0) : coeff d' (subst c F) ∈ S := by
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero fun a => (hc a).2
  have hsplit : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  rw [hsplit, subst_add hs, subst_C, map_add, coeff_C, if_neg hd', zero_add]
  have h1 := hBallPresentationProperties.deg (R := z) c (F - C (constantCoeff F)) hc d'
  unfold span at h1
  have hle : Submodule.span z {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧
      g = coeff d (F - C (constantCoeff F))} ≤ S := by
    rw [Submodule.span_le]
    rintro g ⟨d, -, rfl⟩
    by_cases h0 : d = 0
    · subst h0
      simp [S.zero_mem]
    · rw [map_sub, coeff_C, if_neg h0, sub_zero]
      exact hF d h0
  exact hle h1
end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SmallBallPresentation
