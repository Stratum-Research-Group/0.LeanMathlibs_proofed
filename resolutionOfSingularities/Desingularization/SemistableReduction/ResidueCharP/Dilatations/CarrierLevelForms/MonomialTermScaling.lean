import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartNearGoodPoint
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_eq_mul_one_add_of_residue_eq {ξ B A' : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hB : IsLocalSubalgebra B) (hBξ : B ≤ ξ) (hA'B : A' ≤ B) (hρ : IsResidueMap ξ ρ)
    (hTA : residueImage ρ B ≤ residueImage ρ A') (p : vk.integer) (hp0 : algebraMap k K p ≠ 0) {N : ℕ}
    (hz : ∀ z ∈ A', z ∈ nonunitsIn ξ → z / algebraMap k K p ^ N ∈ closureIdeal ξ B)
    {t t' : ξ} (ht : (t : K) ∈ A') (ht' : (t' : K) ∈ A') (htt : ρ t = ρ t') {d : K'} (hd : d ∈ residueImage ρ B)
    (hdt : ρ t * d = algebraMap k K' p ^ N) : ∃ u ∈ closureIdeal ξ B, (t' : K) = t * (1 + u) := by
  obtain ⟨t'', ht'', rfl⟩ := mem_residueImage_iff.1 (hTA hd)
  have hPA : algebraMap k K p ∈ A' := A'.algebraMap_mem p
  have hρp : ρ (algebraMap vk.integer ξ p) = algebraMap k K' p := ρ.commutes p
  have h1 : ((t * t'' - algebraMap vk.integer ξ p ^ N : ξ) : K) ∈ nonunitsIn ξ :=
    ⟨(t * t'' - algebraMap vk.integer ξ p ^ N : ξ).2, (hρ.2 _).1 (by rw [map_sub, map_mul, map_pow, hρp, hdt, sub_self])⟩
  have h1c : ((t * t'' - algebraMap vk.integer ξ p ^ N : ξ) : K) = (t : K) * t'' - algebraMap k K p ^ N := by
    push_cast; rfl
  rw [h1c] at h1
  have hv := (mem_closureIdeal_iff hBξ).1 (hz _ (A'.sub_mem (A'.mul_mem ht ht'') (A'.pow_mem hPA N)) h1)
  have h2 : ((t' - t : ξ) : K) ∈ nonunitsIn ξ := ⟨(t' - t : ξ).2, (hρ.2 _).1 (by rw [map_sub, htt, sub_self])⟩
  have h2c : ((t' - t : ξ) : K) = (t' : K) - t := by push_cast; rfl
  rw [h2c] at h2
  have hw := (mem_closureIdeal_iff hBξ).1 (hz _ (A'.sub_mem ht' ht) h2)
  set P : K := algebraMap k K p with hP
  set v : K := ((t : K) * t'' - P ^ N) / P ^ N with hvdef
  set w : K := ((t' : K) - t) / P ^ N with hwdef
  have hPN : P ^ N ≠ 0 := pow_ne_zero _ hp0
  have hone : IsUnitIn B (1 : K) := ⟨B.one_mem, one_ne_zero, by rw [inv_one]; exact B.one_mem⟩
  have hu : IsUnitIn B (1 + v) := by
    have hneg : -v ∈ nonunitsIn ξ := by
      have := Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra.mul_mem_nonunitsIn (ξ.neg_mem ξ.one_mem) hv.2
      simpa using this
    have := isUnitIn_sub hB hBξ hone hneg (B.neg_mem hv.1)
    simpa using this
  refine ⟨t'' * (1 + v)⁻¹ * w, (mem_closureIdeal_iff hBξ).2 ⟨B.mul_mem (B.mul_mem (hA'B ht'') hu.2.2) hw.1,
    Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra.mul_mem_nonunitsIn (hBξ (B.mul_mem (hA'B ht'') hu.2.2)) hw.2⟩, ?_⟩
  have e1 : (t : K) * t'' = P ^ N * (1 + v) := by rw [hvdef]; field_simp; ring
  have e2 : (t' : K) = t + P ^ N * w := by rw [hwdef]; field_simp; ring
  have hu0 := hu.2.1
  calc (t' : K) = t + P ^ N * w := e2
    _ = t + (P ^ N * (1 + v)) * (1 + v)⁻¹ * w := by field_simp
    _ = t + ((t : K) * t'') * (1 + v)⁻¹ * w := by rw [e1]
    _ = t * (1 + t'' * (1 + v)⁻¹ * w) := by ring

theorem monomialTerm_single {r : ℕ} (e : Fin r → Kˣ) (c : k) (i : Fin r) : monomialTerm e (c, Pi.single i 1) = algebraMap k K c * e i := by
  simp only [monomialTerm]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem monomialTerm_scaled_eq_mul_prod_pow {r : ℕ} (e : Fin r → Kˣ) (ϖ : k) (n b : Fin r → ℕ) (c : k) :
    monomialTerm e (c * ∏ i, ϖ ^ (n i * b i), fun i => (b i : ℤ)) = algebraMap k K c * ∏ i, (algebraMap k K ϖ ^ n i * (e i : K)) ^ b i := by
  simp only [monomialTerm, map_mul, map_prod, map_pow, zpow_natCast, Units.coe_prod, Units.val_pow_eq_pow_val, mul_pow,
    Finset.prod_mul_distrib, pow_mul]
  ring

theorem monomialTerm_ne_zero {r : ℕ} (e : Fin r → Kˣ) {q : k × (Fin r → ℤ)} (h : q.1 ≠ 0) : monomialTerm e q ≠ 0 :=
  mul_ne_zero (by simpa using h) (Units.ne_zero _)
end

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents
