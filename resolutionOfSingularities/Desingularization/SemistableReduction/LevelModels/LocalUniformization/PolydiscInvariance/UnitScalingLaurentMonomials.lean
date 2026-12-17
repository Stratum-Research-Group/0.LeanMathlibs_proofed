import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormalizedBlowupChartOfDominates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_span_of_scalesByUnit {S : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {m : K} (h : ScalesByUnit (S : Set K) τ m) :
    HasCoeffsIn (span S {m}) (τ m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  intro d
  rw [hτ, coeff_C_mul, mem_spanIn_singleton]
  exact ⟨coeff d u, hu d, by ring⟩

theorem isBoundedOnPolydisc_of_hasCoeffsIn_span (hWeightedBoundProperties : WeightedBoundProperties vk) {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {F : MvPowerSeries σ K}
    {p : K} (hF : HasCoeffsIn (span R {p}) F) (hpR : p ∈ R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsBoundedOnPolydisc w (fun _ => r) F (w.v p) := by
  refine ⟨fun d => hc.1 (mem_of_mem_spanIn_singleton hpR (hF d)), fun d => ?_⟩
  obtain ⟨a, ha, hd⟩ := mem_spanIn_singleton.1 (hF d)
  rw [hd, w.mul a (hc.1 ha) p (hc.1 hpR), hWeightedBoundProperties.rp_const]
  have h1 : r ^ Finsupp.degree d ≤ 1 := pow_le_one₀ hr0 hr1
  have h2 := toFun_le_one_of_hasCenter hc ha
  have h3 := w.nonneg a
  have h4 := w.nonneg p
  have h5 : 0 ≤ r ^ Finsupp.degree d := pow_nonneg hr0 _
  nlinarith [mul_le_mul h2 h1 h5 zero_le_one]

theorem mapsCoeffsInto_of_isLogTranslation (hL : AlgebraicLemmas vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hR : IsPoint R) (c : LogCoordinates R (π R))
    (τ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsDeformationMap τ) (ht : IsLogTranslation c 1 τ) : MapsCoeffsInto τ (R : Set K) := by
  obtain ⟨τ₀, h₀, ht₀, hk₀⟩ := (hL.taylorPt K π R hR c).1 1
  have : τ = τ₀ := (hL.taylorPt K π R hR c).2 τ τ₀ hτ h₀ (fun i => by rw [ht.1 i, ht₀.1 i])
    (fun i => by rw [ht.2.1 i, ht₀.2.1 i]) (fun i => by rw [ht.2.2 i, ht₀.2.2 i])
  subst this
  exact hk₀ (one_mem R)

theorem hasCoeffsIn_span_apply_boundaryGenerator (hL : AlgebraicLemmas vk) (hSA : CoeffSpanProperties vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hR : IsPoint R) (hπR : π R ⊆ R)
    (c : LogCoordinates R (π R)) (τ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsDeformationMap τ) (ht : IsLogTranslation c 1 τ)
    {p : K} (hp : π R = span R {p}) (hp0 : p ≠ 0) : HasCoeffsIn (span R {p}) (τ p) := by
  obtain ⟨a₀, ha₀, ha₁, hrad⟩ := c.bdry
  have hgR : algebraMap k K a₀ ∈ R := by
    have h := R.algebraMap_mem (⟨a₀, ha₁.le⟩ : vk.integer)
    rw [IsScalarTower.algebraMap_apply vk.integer k K] at h
    exact h
  have hsc : ScalesByUnit (R : Set K) τ (algebraMap k K a₀) := by
    refine ⟨1, fun d => ?_, by simp, by rw [mul_one, AlgHom.commutes, MvPowerSeries.algebraMap_apply]⟩
    classical
    rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  have hgrad : algebraMap k K a₀ ∈ radical R {p} := by
    have h1 : algebraMap k K a₀ ∈ radical R (π R) := by
      rw [hrad]; exact self_mem_rad hgR
    obtain ⟨_, n, hn⟩ := h1
    have hsp : span R (π R) = span R {p} := by rw [hp, spanIn_idem]
    exact ⟨hgR, n, by rw [← hsp]; exact hn⟩
  have hpR : p ∈ R := hπR (by rw [hp]; exact subset_spanIn _ _ rfl)
  exact hL.monoUnit K R hR τ (algebraMap k K a₀) p hτ (mapsCoeffsInto_of_isLogTranslation hL hR c τ hτ ht) hgR
    ((map_ne_zero _).2 ha₀) (hasCoeffsIn_span_of_scalesByUnit hsc) hpR hp0 hgrad

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
