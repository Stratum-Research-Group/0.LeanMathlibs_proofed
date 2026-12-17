import Desingularization.SemistableReduction.SeriesFamilies.BallPresentationComposeCoeffs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallFamilyCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallRankConditionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BallCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.composeList_preservesCoeffs_and_mapsToUnitMultiple (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hch : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hA : CoeffSpanProperties k) {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    {C : Desingularization.LogRegularModels.TorusInvariantPair k K j} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} {z : Subalgebra k K} (hz : z ∈ C.X) {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt z l) :
    PreservesCoeffs (composeList l).τ (z : Set K) ∧ ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z, MapsToUnitMultiple (z : Set K) (composeList l).τ m := by
  have hmem := (hch.word_ok c hz hl).1
  have hk : ∀ p ∈ l, PreservesCoeffs p.τ (z : Set K) := fun p hp =>
    (hch.mapsCoeffsInto_of_isMember c C.var C.inv hz (hmem p hp)).1
  refine ⟨hA.word_keeps l z.zero_mem hk, fun m hm => hA.word_scales l hk fun p hp => ?_⟩
  exact ((hch.pi c (hM.self C).1 (isOpenIn_self C.var) C.inv).2 z hz p (hmem p hp)).2 m hm

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.coeff_composeList_ballPresentation_mem_nonunits (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hch : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hA : CoeffSpanProperties k) (hBS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.BallPresentationCoeffSmall k)
    {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
    {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hset : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J')
    {z : Subalgebra k B.K} (hz : z ∈ C.X) (hT : ¬ Desingularization.LogRegularModels.IsUnitIn z T) (hTm : T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z)
    {y : Subalgebra k A.K} (hy : y ∈ V) (hdom : Desingularization.LogRegularModels.Dominates z (y.map i)) {l : List (LocalPresentation k B.K)} (hl : c.IsPresentationWordAt z l)
    {p : LocalPresentation k B.K} (hp : IsBallPresentationAt i A.uniformizerIdeal V ![T] T z p) {n u : B.K} (hsm : BallRankConditions.IsLiftedWitness i A.uniformizerIdeal y T n u)
    (hn : n ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback C.X C.π) z) :
    ∀ d₁ (d₂ : Fin p.N →₀ ℕ), d₂ ≠ 0 → n⁻¹ * coeff d₁ ((composeList l).τ (coeff d₂ (p.τ (n * u)))) ∈ Desingularization.LogRegularModels.nonUnits z := by
  classical
  intro d₁ d₂ hd₂
  have hzl := isLocalSubalgebra_of_mem hb C.var hz
  obtain ⟨W, hW, -⟩ := hA.word_hom l
  have hWe : (composeList l).τ = W := funext fun f => (hW f).symm
  rcases hsm with ⟨n₁, hn₁, u₁, hu₁, rfl, rfl⟩ | ⟨hnT, rfl⟩
  · obtain ⟨a, ha, hcoef⟩ := hBS A B i T N s V C c J' hset z hz y hy hdom p hp n₁ hn₁ u₁ hu₁ d₂ hd₂
    rw [← map_mul, hcoef, hWe]
    obtain ⟨hk, hsc⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.composeList_preservesCoeffs_and_mapsToUnitMultiple hM hch hA hz hl
    obtain ⟨Un, hUn, -, hWn⟩ := hsc _ hn
    obtain ⟨UT, hUT, -, hWPresentation⟩ := hsc _ hTm
    rw [hWe] at hWn hWPresentation hk
    have hTz : T ∈ z := hTm.1
    have hne : i n₁ ≠ 0 := hn.2.1
    have hWa : HasCoeffsIn z (W a) := hk a ha
    have e : W (i n₁ * T * a) = MvPowerSeries.C (i n₁ * T) * (Un * UT * W a) := by
      rw [map_mul, map_mul, hWn, hWPresentation, map_mul MvPowerSeries.C]; ring
    rw [e, coeff_C_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hc : coeff d₁ (Un * UT * W a) ∈ z :=
      hasCoeffsIn_mul hb hzl (hasCoeffsIn_mul hb hzl hUn hUT) hWa d₁
    rw [mul_comm]
    exact nonunit_mul hb hzl hc ⟨hTz, hT⟩
  · have hpT : p.T = T := hp.1.choose_spec.2.1
    rw [mul_one, hnT, ← hpT, p.expand_radius, coeff_C, if_neg hd₂, hWe, map_zero, map_zero, mul_zero]
    exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩

end Desingularization.SemistableReduction.BallFamilies.BallCodimension
