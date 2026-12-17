import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RadicalComapSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormExpansionList
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem scalesByUnit_algebraMap (τ : PowerSeriesHom vk K σ) (R : Subalgebra vk.integer K) (c : k) : ScalesByUnit (R : Set K) τ (algebraMap k K c) := by
  classical
  refine ⟨1, fun d => ?_, map_one _, by rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, mul_one]⟩
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem scalesByUnit_of_const_mem_radical (hK : CoeffPreservationProperties vk) [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {m : K} {c : k} (hτ : IsDeformationMap τ)
    (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hR : IsPoint R) (hk : MapsCoeffsInto τ R) (hm : m ∈ R) (hc : c ≠ 0) (hcm : algebraMap k K c ∈ radical R {m}) :
    ScalesByUnit R τ m := by
  obtain ⟨-, n, hn⟩ := hcm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  change (r : K) * m = (algebraMap k K c) ^ n at hr
  have hrm : m * (r : K) = algebraMap k K (c ^ n) := by rw [map_pow, ← hr, mul_comm]
  have h0 : m * (r : K) ≠ 0 := by rw [hrm]; exact (map_ne_zero _).2 (pow_ne_zero _ hc)
  refine hK.kmono τ hτ hlev hR hk hm r.2 h0 ?_
  rw [hrm]
  exact scalesByUnit_algebraMap τ R (c ^ n)

theorem scalesByUnit_of_subset_radical (hK : CoeffPreservationProperties vk) [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {πR : Set K} {m : K} {c : k}
    (hτ : IsDeformationMap τ) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hR : IsPoint R) (hk : MapsCoeffsInto τ R) (hm : m ∈ R) (hc : c ≠ 0)
    (hcπ : algebraMap k K c ∈ radical R πR) (hπm : πR ⊆ radical R {m}) : ScalesByUnit R τ m :=
  scalesByUnit_of_const_mem_radical hK τ hτ hlev hR hk hm hc (ChainLiftsToEquivariant.radical_subset_of_subset_radical hπm hcπ)

theorem scalesByUnit_mono {S T : Set K} (h : S ⊆ T) {τ : PowerSeriesHom vk K σ} {m : K} (hs : ScalesByUnit S τ m) : ScalesByUnit T τ m := by
  obtain ⟨u, hu, hu0, hτ⟩ := hs
  exact ⟨u, fun d => h (hu d), hu0, hτ⟩

theorem scalesByUnit_mul {R : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {a b : K} (ha : ScalesByUnit (R : Set K) τ a)
    (hb : ScalesByUnit (R : Set K) τ b) : ScalesByUnit (R : Set K) τ (a * b) := by
  classical
  obtain ⟨u, hu, hu0, hτu⟩ := ha
  obtain ⟨v', hv, hv0, hτv⟩ := hb
  refine ⟨u * v', fun d => ?_, by rw [map_mul, hu0, hv0, one_mul], by rw [map_mul, hτu, hτv, map_mul]; ring⟩
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun x _ => R.mul_mem (hu _) (hv _)

theorem scalesByUnit_pow {R : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {a : K} (ha : ScalesByUnit (R : Set K) τ a) (n : ℕ) :
    ScalesByUnit (R : Set K) τ (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap k K)]; exact scalesByUnit_algebraMap τ R 1
  | succ n ih => rw [pow_succ]; exact scalesByUnit_mul ih ha

theorem scalesByUnit_of_mem_radical (hK : CoeffPreservationProperties vk) [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {m f : K} (hτ : IsDeformationMap τ)
    (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hR : IsPoint R) (hk : MapsCoeffsInto τ R) (hm : m ∈ R) (hf0 : f ≠ 0) (hfs : ScalesByUnit (R : Set K) τ f)
    (hfm : f ∈ radical R {m}) : ScalesByUnit R τ m := by
  obtain ⟨-, n, hn⟩ := hfm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  change (r : K) * m = f ^ n at hr
  have hrm : m * (r : K) = f ^ n := by rw [← hr, mul_comm]
  have h0 : m * (r : K) ≠ 0 := by rw [hrm]; exact pow_ne_zero _ hf0
  refine hK.kmono τ hτ hlev hR hk hm r.2 h0 ?_
  rw [hrm]
  exact scalesByUnit_pow hfs n

theorem mapsFieldOfDefinitionToPowerSeries_torus_cons {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {m : PresentationFamily V} (hm : m ∈ c.M)
    {R : Subalgebra vk.integer K} {q : LocalPresentation vk K} (hq : q ∈ m.presentationsAt R) (τ : PowerSeriesHom vk K (expansionOfList [c.tor, q]).σ)
    (hτ : ∀ f, τ f = (expansionOfList [c.tor, q]).τ f) : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by
  obtain ⟨K₀, hK₀, htor, hfam, -⟩ := c.lev
  obtain ⟨i, hqi, -⟩ := hq
  refine ⟨K₀, hK₀, fun f hf d => ?_⟩
  rw [hτ f]
  exact GaussNorms.coeff_expansionOfList_mem_subfield K₀ [c.tor, q] (fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact htor
    · rw [hqi]; exact (hfam m hm i).2) f hf d

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ScalesByUnit
