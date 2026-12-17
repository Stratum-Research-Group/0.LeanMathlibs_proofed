import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.UnitsWithCoeffIn
import Desingularization.SemistableReduction.LogChartAlgebra.MonoidMonomials
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasics
import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace UnitsWithCoeffs
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_rad_of_rad_eq_rad_singleton {R : Subalgebra k K} {πR : Set K} {g m : K} (hg : g ∈ R)
    (hb : Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {g}) (hm : πR ⊆ Desingularization.LogRegularModels.radical R {m}) : g ∈ Desingularization.LogRegularModels.radical R {m} := by
  have h1 : g ∈ Desingularization.LogRegularModels.radical R πR := by
    rw [hb]
    exact ⟨hg, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := h1
  have h2 : g ^ n ∈ Desingularization.LogRegularModels.radical R {m} := MonomialSpanIdeals.spanIn_radical_subset R m (Submodule.span_mono hm hn)
  obtain ⟨-, l, hl⟩ := h2
  exact ⟨hg, n * l, by rw [pow_mul]; exact hl⟩

theorem hasCoeffsIn_spanIn_of_mem_spanIn (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} (hT : ∀ m ∈ T, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ m)) :
    ∀ f ∈ Desingularization.LogRegularModels.spanIn R T, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R T at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    intro d
    exact Submodule.span_mono (Set.singleton_subset_iff.2 hx) (hT x hx d)
  | zero =>
    intro d
    rw [map_zero, map_zero]
    exact (Submodule.span R T).zero_mem
  | add x y _ _ hx hy =>
    intro d
    rw [map_add, map_add]
    exact (Submodule.span R T).add_mem (hx d) (hy d)
  | smul a x _ hx =>
    show HasCoeffsIn _ (τ ((a : K) * x))
    rw [map_mul]
    exact hSA.coefIn_mul (hR _ a.2) hx

theorem spanIn_coeffs_eq_spanIn (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {R : Subalgebra k K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K}
    (hT : ∀ m ∈ T, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ m)) :
    Desingularization.LogRegularModels.spanIn R {g | ∃ f ∈ Desingularization.LogRegularModels.spanIn R T, ∃ d, g = coeff d (τ f)} = Desingularization.LogRegularModels.spanIn R T := by
  apply Set.Subset.antisymm
  · intro x hx
    have hle : Submodule.span R {g | ∃ f ∈ Desingularization.LogRegularModels.spanIn R T, ∃ d, g = coeff d (τ f)} ≤ Submodule.span R T := by
      rw [Submodule.span_le]
      rintro g ⟨f, hf, d, rfl⟩
      exact hasCoeffsIn_spanIn_of_mem_spanIn hSA τ hR hT f hf d
    exact hle hx
  · intro x hx
    apply Submodule.subset_span
    exact ⟨x, hx, 0, by rw [coeff_zero_eq_constantCoeff_apply, h0]⟩

theorem hasCoeffsIn_taylor_of_mem (hTP : ExistsUniqueTaylorMapAtPoint k) {R : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hpt : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : IsLogTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ₀, h00, hτ₀, hk⟩ := (hTP K π R hpt c).1 1
  have e : τ = τ₀ := (hTP K π R hpt c).2 τ τ₀ h0 h00 (fun i => by rw [hτ.1 i, hτ₀.1 i])
    (fun i => by rw [hτ.2.1 i, hτ₀.2.1 i]) (fun i => by rw [hτ.2.2 i, hτ₀.2.2 i])
  subst e
  exact hk R.one_mem

theorem hasCoeffsIn_spanIn_taylor_of_mem_mono (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) {R : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}
    (hpt : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hτ : IsLogTranslation c 1 τ) (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ m) := by
  obtain ⟨a₀, ha₀, -, hb⟩ := c.bdry
  have hg : laurentMonomial c.e a₀ ∈ R := ConeMonomials.laurentMonomial_mem_of_mem_cone c ha₀
  obtain ⟨U, hU, hτg⟩ := taylor_laurentMonomial_eq_C_mul hSA R τ c.e Sum.inl (fun i => by rw [hτ.1 i, map_one, one_mul]) a₀
  have hcg : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {laurentMonomial c.e a₀}) (τ (laurentMonomial c.e a₀)) := by
    rw [hτg, mul_comm]
    exact hSA.coefIn_mul hU (hasCoeffsIn_C_spanIn_singleton R _)
  exact hTaylorPreservesMonomialDivisor K R hpt τ (laurentMonomial c.e a₀) m h0 hR hg (ConeMonomials.laurentMonomial_ne_zero c.e a₀) hcg hm.1 hm.2.1
    (mem_rad_of_rad_eq_rad_singleton hg hb hm.2.2)

end UnitsWithCoeffs
open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitsWithCoeffs

theorem monomialIdealBoundsTaylor_of_taylorPreservesMonomialDivisor (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hPt : Desingularization.SemistableReduction.BirationalAlgebra.SeminormPointProperties k)
    (hMod : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties k) (hTP : ExistsUniqueTaylorMapAtPoint k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k)
    (hDeformationExtension : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k) (hGs : Desingularization.SemistableReduction.BallFamilies.GaussNormProperties k) : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.MonomialIdealBoundsTaylor k := by
  intro K _ _ j F W R T hW hRW hgood hT
  have hpt : IsPoint R := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.isPoint_of_mem_variety (hMod.var hW).1 hRW
  have hmono : ∀ c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R),
      ∀ τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K, (∀ f, constantCoeff (τ f) = f) →
      IsLogTranslation c 1 τ → (∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) ∧ ∀ m ∈ T, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {m}) (τ m) :=
    fun c τ h0 hτ => ⟨hasCoeffsIn_taylor_of_mem hTP hpt c τ h0 hτ,
      fun m hm => hasCoeffsIn_spanIn_taylor_of_mem_mono hSA hTaylorPreservesMonomialDivisor hpt c τ h0 hτ (hasCoeffsIn_taylor_of_mem hTP hpt c τ h0 hτ) (hT hm)⟩
  refine ⟨?_, ?_⟩
  · intro B hBm
    obtain ⟨c, τ, h0, hτ, hBeq⟩ := hBm
    obtain ⟨hR, hTm⟩ := hmono c τ h0 hτ
    exact hBeq.trans (spanIn_coeffs_eq_spanIn hSA τ h0 hR hTm)
  · intro w _ hcen t ht hTt
    obtain ⟨c⟩ := hgood
    obtain ⟨τ, h0, hτ, -⟩ := (hTP K _ R hpt c).1 1
    obtain ⟨hR, hTm⟩ := hmono c τ h0 hτ
    refine ⟨c, τ, h0, hτ, fun f hf => ?_⟩
    have hsn := hGs.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hcen
    have hTR : T ⊆ R := fun m hm => (hT hm).1
    show (⨆ d, w.v (coeff d (τ f))) ≤ t
    apply ciSup_le
    intro d
    exact (hGs.span_le hsn hTR ht hTt).1 _ (hasCoeffsIn_spanIn_of_mem_spanIn hSA τ hR hTm f hf d)

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
