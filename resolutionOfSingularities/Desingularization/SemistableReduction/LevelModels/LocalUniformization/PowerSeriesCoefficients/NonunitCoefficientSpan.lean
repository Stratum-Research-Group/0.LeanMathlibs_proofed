import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LexLowestCoefficient
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem mem_span_of_le_of_mem_span {R O : Subalgebra vk.integer K} (hRO : R ≤ O) {S : Set K} {x : K} (hx : x ∈ span R S) :
    x ∈ span O S := by
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span O S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have h := Submodule.smul_mem (Submodule.span O S) (⟨r, hRO r.2⟩ : O) hy
    rw [Subalgebra.smul_def, smul_eq_mul] at h ⊢
    exact h

theorem hasCoeffsIn_C_inv_pow_mul_of_mem_span_pow {R O : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) {I : Set K} {g : K}
    (hk : ∀ r ∈ R, HasCoeffsIn (O : Set K) (τ r)) (hI : ∀ i ∈ I, HasCoeffsIn (O : Set K) (C g⁻¹ * τ i)) :
    ∀ (j : ℕ), ∀ y ∈ ((Submodule.span R I) ^ j : Submodule R K), HasCoeffsIn (O : Set K) (C (g⁻¹ ^ j) * τ y) := by
  have h1 : ∀ y ∈ Submodule.span R I, HasCoeffsIn (O : Set K) (C g⁻¹ * τ y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hI x hx
    | zero => intro d; simp
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact hasCoeffsIn_add (O := O.toSubring) hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_left_comm]
      exact hasCoeffsIn_mul (O := O.toSubring) (hk r r.2) hx
  intro j
  induction j with
  | zero =>
    intro y hy
    rw [pow_zero, Submodule.mem_one] at hy
    obtain ⟨r, rfl⟩ := hy
    rw [pow_zero, map_one, one_mul]
    exact hk _ r.2
  | succ j ih =>
    intro y hy
    rw [Submodule.pow_succ] at hy
    refine Submodule.mul_induction_on hy (fun m hm n hn => ?_) (fun x y hx hy => ?_)
    · have h : C (g⁻¹ ^ (j + 1)) * τ (m * n) = (C (g⁻¹ ^ j) * τ m) * (C g⁻¹ * τ n) := by
        rw [map_mul, pow_succ, map_mul]; ring
      rw [h]; exact hasCoeffsIn_mul (O := O.toSubring) (ih m hm) (h1 n hn)
    · rw [map_add, mul_add]; exact hasCoeffsIn_add (O := O.toSubring) hx hy

theorem exists_coeff_forall_mem_span_coeff (hB : SpecLocalizationProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) {R O : Subalgebra vk.integer K} (hR : IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) (hRO : R ≤ O) (hO : IsValuationSubalgebra O)
    {F : MvPowerSeries σ K} (hFl : HasCoeffsInFieldOfDefinition vk F) (hF : HasCoeffsIn (R : Set K) F) : ∃ e0, ∀ d, coeff d F ∈ span O {coeff e0 F} := by
  obtain ⟨-, -, hOp⟩ := hB.val hO
  obtain ⟨T, hTS, hTfin, hTspan⟩ := hB.fin_span (S := Set.range fun d => coeff d F) (hL hR hFl hF)
    (by rintro _ ⟨d, rfl⟩; exact hF d)
  obtain ⟨b, hb, hbspan⟩ := hOp (insert (coeff 0 F) T) (hTfin.insert _) ⟨_, Set.mem_insert _ _⟩
  have hbc : ∃ e0, b = coeff e0 F := by
    rcases hb with rfl | hb
    · exact ⟨0, rfl⟩
    · obtain ⟨e, he⟩ := hTS hb; exact ⟨e, he.symm⟩
  obtain ⟨e0, rfl⟩ := hbc
  refine ⟨e0, fun d => ?_⟩
  rw [← hbspan]
  have h1 : coeff d F ∈ span R T := by
    rw [hTspan]; exact Submodule.subset_span ⟨d, rfl⟩
  exact Submodule.span_mono (Set.subset_insert _ _) (mem_span_of_le_of_mem_span hRO h1)

theorem mem_span_nonunitsIn_iff (hB : SpecLocalizationProperties vk) {O : Subalgebra vk.integer K} (hO : IsLocalSubalgebra O) (y : K) :
    y ∈ Submodule.span O (nonunitsIn O) ↔ y ∈ nonunitsIn O := by
  have h := hB.nonU_add hO
  change ((Submodule.span O (nonunitsIn O) : Set K)) = nonunitsIn O at h
  rw [← SetLike.mem_coe, h]

theorem false_of_isUnitIn_coeff_of_pow_mem_nonunitsIn (hB : SpecLocalizationProperties vk) [Finite σ] {O : Subalgebra vk.integer K} (hO : IsLocalSubalgebra O) {H : MvPowerSeries σ K}
    (hH : HasCoeffsIn (O : Set K) H) (e0 : σ →₀ ℕ) (he0 : IsUnitIn O (coeff e0 H)) (n : ℕ) (Y : MvPowerSeries σ K)
    (hY : ∀ d, coeff d Y ∈ nonunitsIn O) (heq : H ^ n = Y) : False := by
  classical
  letI : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
  have wf : WellFounded (fun a b : σ →₀ ℕ => toLex a < toLex b) :=
    InvImage.wf toLex (Finsupp.Lex.wellFoundedLT_of_finite (α := σ) (N := ℕ))
  let NS := Submodule.span O (nonunitsIn O)
  let M : AddSubmonoid K := NS.toAddSubmonoid
  have hMm : ∀ y, y ∈ M ↔ y ∈ nonunitsIn O := mem_span_nonunitsIn_iff hB hO
  have hM : ∀ x ∈ O.toSubring, ∀ y ∈ M, x * y ∈ M := by
    intro x hx y hy
    have h := Submodule.smul_mem NS (⟨x, hx⟩ : O) hy
    rwa [Subalgebra.smul_def, smul_eq_mul] at h
  obtain ⟨e, he, hmin⟩ := wf.has_min {d | coeff d H ∉ nonunitsIn O} ⟨e0, fun h => h.2 he0⟩
  have hlow : ∀ e', toLex e' < toLex e → coeff e' H ∈ M := by
    intro e' he'
    rw [hMm]; by_contra hc; exact hmin e' hc he'
  obtain ⟨-, m, hm, hmeq⟩ := coeff_pow_of_lex_lowest O.toSubring M hM hH e hlow n
  have hu : IsUnitIn O (coeff e H) := by
    by_contra hc; exact he ⟨hH e, hc⟩
  have hc : coeff (n • e) (H ^ n) ∈ M := by rw [hMm, heq]; exact hY _
  have hun : coeff e H ^ n ∈ M := by
    have h : coeff e H ^ n = coeff (n • e) (H ^ n) - m := by rw [hmeq]; ring
    rw [h]; exact NS.sub_mem hc hm
  rw [hMm] at hun
  apply hun.2
  refine ⟨O.pow_mem hu.1 n, pow_ne_zero _ hu.2.1, ?_⟩
  rw [← inv_pow]; exact O.pow_mem hu.2.2 n

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
