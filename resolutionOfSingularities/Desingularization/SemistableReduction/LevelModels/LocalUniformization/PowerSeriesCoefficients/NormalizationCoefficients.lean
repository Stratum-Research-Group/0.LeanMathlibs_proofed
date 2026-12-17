import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerMultipleCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_of_mem_adjoin (τ : PowerSeriesHom vk K σ) (B : Subalgebra vk.integer K) {S : Set K}
    (h : ∀ f ∈ S, HasCoeffsIn (B : Set K) (τ f)) : ∀ f ∈ Algebra.adjoin vk.integer S, HasCoeffsIn (B : Set K) (τ f) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    intro d
    classical
    rw [show algebraMap vk.integer K r = algebraMap k K (r : k) from rfl, AlgHom.commutes,
      MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact B.algebraMap_mem r
    · exact B.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add]
    exact hasCoeffsIn_add (O := B.toSubring) hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact hasCoeffsIn_mul (O := B.toSubring) hx hy

theorem mapsCoeffsInto_normalization (hB : SpecLocalizationProperties vk) (hK : KrullDomainProperty vk) (hN : NormalizationFinite vk) [Finite σ] (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K}
    (hτ : IsDeformationMap τ) (hA : A.FG) (hF : IsFractionSubalgebra A)
    (h : ∀ f ∈ A, HasCoeffsIn (GlobalPrincipalization.normalization A : Set K) (τ f)) : MapsCoeffsInto τ (GlobalPrincipalization.normalization A) := by
  classical
  obtain ⟨hch, T, hT, hTeq⟩ := hN hA hF
  choose a ha b hb hb0 hab using hF
  set d := ∏ t ∈ hT.toFinset, b t with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hb0 t
  have hdT : ∀ t ∈ T, d * t ∈ A := by
    intro t ht
    have ht' : t ∈ hT.toFinset := hT.mem_toFinset.2 ht
    rw [hd, ← Finset.mul_prod_erase _ _ ht']
    have hbt : b t * t = a t := by
      have e := hab t
      rw [eq_div_iff (hb0 t)] at e
      rw [mul_comm]
      exact e
    rw [mul_comm (b t), mul_assoc, hbt]
    exact A.mul_mem (Subalgebra.prod_mem _ fun t _ => hb t) (ha t)
  have hdN : ∀ y ∈ GlobalPrincipalization.normalization A, d * y ∈ A := by
    intro y hy
    rw [← SetLike.mem_coe, hTeq] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hdT x hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact A.add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
      exact A.mul_mem r.2 hx
  intro x hx
  have hD : τ d ≠ 0 := by
    intro h0
    apply hd0
    rw [← hτ d, h0, map_zero]
  refine hasCoeffsIn_of_hasCoeffsIn_mul_pow hB hK hN ⟨GlobalPrincipalization.normalization A, hch.1, hch.2.1, le_rfl, fun y hy =>
    ⟨y, hy, 1, Subalgebra.one_mem _, ⟨Subalgebra.one_mem _, one_ne_zero, by
      rw [inv_one]; exact Subalgebra.one_mem _⟩, by rw [div_one]⟩⟩
    hch.2.2 hD fun n => ?_
  rw [← map_pow, ← map_mul]
  exact h _ (hdN _ (Subalgebra.pow_mem _ hx n))

theorem div_mem_of_mem_span {R O : Subalgebra vk.integer K} (hRO : R ≤ O) {S' : Set K} {s : K}
    (h : ∀ t ∈ S', t / s ∈ O) : ∀ y ∈ span R S', y / s ∈ O := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact O.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact O.mul_mem (hRO r.2) hx

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
