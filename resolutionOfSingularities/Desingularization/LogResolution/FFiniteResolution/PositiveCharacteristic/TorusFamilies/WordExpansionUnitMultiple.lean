import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansionCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem preserves_and_isUnitMultiple_wordExpansion (hM : BirationalSubalgebras.ModelProperties k) (hch : ChainProperties k) (hA : PowerSeriesMapProperties k) {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    {C : TorusVarietyWithBoundary k K j} {c : PresentationChain C C.X} {z : Subalgebra k K} (hz : z ∈ C.X) {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt z l) :
    Preserves (wordExpansion l).τ (z : Set K) ∧ ∀ m ∈ monomials (pullback C.X C.π) z, IsUnitMultiple (z : Set K) (wordExpansion l).τ m := by
  have hmem := (hch.word_ok c hz hl).1
  have hk : ∀ p ∈ l, Preserves p.τ (z : Set K) := fun p hp => (hch.mapsCoeffsInto_of_isMember c C.var C.inv hz (hmem p hp)).1
  refine ⟨hA.word_keeps l z.zero_mem hk, fun m hm => hA.word_scales l hk fun p hp => ?_⟩
  exact ((hch.pi c (hM.self C).1 (isOpenIn_self C.var) C.inv).2 z hz p (hmem p hp)).2 m hm

theorem inv_mul_coeff_wordExpansion_mem_nonUnitsIn (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hch : ChainProperties k) (hA : PowerSeriesMapProperties k) (hBS : BallRankConditions.BallPresentationCoeffSmall k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
    {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K} (hset : IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra k B.K} (hz : z ∈ C.X) (hT : ¬ IsUnitIn z T) (hTm : T ∈ monomials (pullback C.X C.π) z)
    {y : Subalgebra k A.K} (hy : y ∈ V) (hdom : Dominates z (y.map i)) {l : List (LocalPresentation k B.K)} (hl : c.IsPresentationWordAt z l)
    {p : LocalPresentation k B.K} (hp : IsBallPresentationAt i A.boundaryIdeal V ![T] T z p) {n u : B.K} (hsm : BallRankConditions.IsImageOrCubeWitness i A.boundaryIdeal y T n u)
    (hn : n ∈ monomials (pullback C.X C.π) z) :
    ∀ d₁ (d₂ : Fin p.N →₀ ℕ), d₂ ≠ 0 → n⁻¹ * coeff d₁ ((wordExpansion l).τ (coeff d₂ (p.τ (n * u)))) ∈ nonUnitsIn z := by
  classical
  intro d₁ d₂ hd₂
  have hzl := isLocalSubalgebra_of_mem hb C.var hz
  obtain ⟨W, hW, -⟩ := hA.word_hom l
  have hWe : (wordExpansion l).τ = W := funext fun f => (hW f).symm
  rcases hsm with ⟨n₁, hn₁, u₁, hu₁, rfl, rfl⟩ | ⟨hnT, rfl⟩
  · obtain ⟨a, ha, hcoef⟩ := hBS A B i T N s V C c J' hset z hz y hy hdom p hp n₁ hn₁ u₁ hu₁ d₂ hd₂
    rw [← map_mul, hcoef, hWe]
    obtain ⟨hk, hsc⟩ := preserves_and_isUnitMultiple_wordExpansion hM hch hA hz hl
    obtain ⟨Un, hUn, -, hWn⟩ := hsc _ hn
    obtain ⟨UT, hUT, -, hCoverSubset⟩ := hsc _ hTm
    rw [hWe] at hWn hCoverSubset hk
    have hTz : T ∈ z := hTm.1
    have hne : i n₁ ≠ 0 := hn.2.1
    have hWa : HasCoeffsIn z (W a) := hk a ha
    have e : W (i n₁ * T * a) = MvPowerSeries.C (i n₁ * T) * (Un * UT * W a) := by
      rw [map_mul, map_mul, hWn, hCoverSubset, map_mul MvPowerSeries.C]; ring
    rw [e, coeff_C_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hc : coeff d₁ (Un * UT * W a) ∈ z :=
      hasCoeffsIn_mul hb hzl (hasCoeffsIn_mul hb hzl hUn hUT) hWa d₁
    rw [mul_comm]
    exact mul_mem_nonUnitsIn hb hzl hc ⟨hTz, hT⟩
  · have hpT : p.T = T := hp.1.choose_spec.2.1
    rw [mul_one, hnT, ← hpT, p.apply_radius, coeff_C, if_neg hd₂, hWe, map_zero, map_zero, mul_zero]
    exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
