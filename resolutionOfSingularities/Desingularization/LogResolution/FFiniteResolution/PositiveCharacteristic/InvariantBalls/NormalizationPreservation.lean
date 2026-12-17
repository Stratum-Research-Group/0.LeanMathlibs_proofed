import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.NormalizationMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallPushProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem preserves_of_mem_spec_normalization (hB : SubalgebraSpecProperties k) (hN : NormalizationFinite k) (hK : PreservationProperties k) (hS : PowerSeriesMapProperties k) {σ : Type} [Finite σ]
    (τ : PowerSeriesHom k K σ) (A B y : Subalgebra k K) (hτ : IsConstantCoeffSection τ) (hA : A.FG) (hF : IsFractionSubalgebra A)
    (hAB : IsLocalizationOf A B) (hKB : Preserves τ B) (hy : y ∈ spec (GlobalPresentations.normalization B)) : Preserves τ y := by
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
      rw [mul_comm]; exact e
    rw [mul_comm (b t), mul_assoc, hbt]
    exact A.mul_mem (Subalgebra.prod_mem _ fun t _ => hb t) (ha t)
  have hdN : ∀ z ∈ GlobalPresentations.normalization A, d * z ∈ A := by
    intro z hz
    rw [← SetLike.mem_coe, hTeq] at hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hdT x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact A.add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact A.mul_mem r.2 hx
  have hyl := hB.spec_iff.1 hy
  have hNBy : GlobalPresentations.normalization B ≤ y := hyl.2.1
  have hBy : B ≤ y := (le_normalization B).trans hNBy
  have hNAy : GlobalPresentations.normalization A ≤ y := fun x hx => hNBy (mem_normalization_iff.2 (isIntegral_of_le hAB.1 (mem_normalization_iff.1 hx)))
  have hloc : IsLocalizationOf (GlobalPresentations.normalization A) y := by
    refine ⟨hNAy, fun f hf => ?_⟩
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hyl.2.2 f hf
    obtain ⟨g, hg, s, hs, hsu, rfl⟩ := exists_isIntegral_div_of_isLocalizationOf hB hAB (mem_normalization_iff.1 ha)
    obtain ⟨g', hg', s', hs', hs'u, rfl⟩ := exists_isIntegral_div_of_isLocalizationOf hB hAB (mem_normalization_iff.1 hb)
    have hs'0 : s' ≠ 0 := hs'u.2.1
    refine ⟨g * s', (GlobalPresentations.normalization A).mul_mem (mem_normalization_iff.2 hg) (le_normalization A hs'),
      g' * s, (GlobalPresentations.normalization A).mul_mem (mem_normalization_iff.2 hg') (le_normalization A hs), ?_, ?_⟩
    · have e : g' * s = g' / s' * s' * s := by rw [div_mul_cancel₀ _ hs'0]
      rw [e]; exact isUnitIn_mul (isUnitIn_mul hbu (isUnitIn_of_le hBy hs'u)) (isUnitIn_of_le hBy hsu)
    · rw [div_div_div_eq, mul_comm s g']
  have hpt : IsPoint y := ⟨GlobalPresentations.normalization A, hch, hB.spec_iff.2 ⟨hyl.1, hloc⟩⟩
  obtain ⟨-, hnorm, -, hnoeth, -⟩ := hB.pt hpt
  have hD : τ d ≠ 0 := by
    intro h0; apply hd0; rw [← hτ d, h0, map_zero]
  have hNA : ∀ g ∈ GlobalPresentations.normalization A, HasCoeffsIn (y : Set K) (τ g) := by
    intro g hg
    refine hK.cic hnoeth hnorm hD fun n => ?_
    rw [← map_pow, ← map_mul]
    exact fun e => hBy (hKB _ (hAB.1 (hdN _ (Subalgebra.pow_mem _ hg n))) e)
  intro f hf
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 f hf
  have hc : IsUnitIn y (constantCoeff (τ b)) := by rw [hτ b]; exact hbu
  have hinv := hS.coefIn_inv (hNA b hb) hc
  have e : τ (a / b) = τ a * (τ b)⁻¹ := by
    calc τ (a / b) = τ (a / b) * (τ b * (τ b)⁻¹) := by rw [hinv.2, mul_one]
      _ = τ a * (τ b)⁻¹ := by rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hbu.2.1]
  rw [e]
  exact coeffsIn_mul (hNA a ha) hinv.1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallPushProperties
