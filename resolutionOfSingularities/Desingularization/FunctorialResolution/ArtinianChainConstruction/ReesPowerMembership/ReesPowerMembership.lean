import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesDiagonals
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesPowerMembership
universe u

section

open AddMonoidAlgebra

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)

section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mem_piece_iff_isIntegralOver (𝔈 : Submodule A K) (IS : Ideal A) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (k : ℕ) (x : K) :
    x ∈ Q.piece (k, k) ↔ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule ((𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) ^ k) x := by
  rw [← SetLike.mem_coe, hQ.2 (k, k)]
  show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (𝔈 ^ (k + k) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ k) x ↔ _
  rw [mul_pow, mul_pow, ← mul_assoc, ← pow_add]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap (f : K) (hf : IsUnit f) (z : K) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf (algebraMap K (Localization.Away f) z) = z := by
  unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions
  exact IsLocalization.lift_eq _ z

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap_base (f : K) (hf : IsUnit f) (a : A) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf (algebraMap A (Localization.Away f) a) = algebraMap A K a := by
  rw [IsScalarTower.algebraMap_apply A K (Localization.Away f), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap]

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_invSelf (f : K) (hf : IsUnit f) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf (IsLocalization.Away.invSelf f) = Ring.inverse f := by
  have h0 := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf) (IsLocalization.Away.mul_invSelf f (S := Localization.Away f))
  rw [map_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.awayToFractions_algebraMap, map_one] at h0
  have h1 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions f hf (IsLocalization.Away.invSelf f) * (hf.unit : K) = 1 := by
    rw [hf.unit_spec, mul_comm]; exact h0
  rw [Ring.inverse_of_isUnit hf]
  exact Units.eq_inv_of_mul_eq_one_right h1

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mul_inverse_mem_adjoin {mc : ℕ} (cc : Fin mc → K) (f : K) {g : K} (hg : g ∈ Submodule.span A (Set.range cc)) :
    g * Ring.inverse f ∈
      Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse f) '' Set.range cc) := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, mul_assoc]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) hx

private theorem pow_mul_inverse_mem_adjoin {mc : ℕ} (cc : Fin mc → K) (f : K) :
    ∀ (m : ℕ) (z : K), z ∈ Submodule.span A (Set.range cc) ^ m → z * Ring.inverse f ^ m ∈
      Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse f) '' Set.range cc) := by
  intro m
  induction m with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hz
    rw [pow_zero, mul_one]
    exact Subalgebra.algebraMap_mem _ a
  | succ m ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on (C := fun z => z * Ring.inverse f ^ (m + 1) ∈
      Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse f) '' Set.range cc)) hz ?_ ?_
    · intro z₁ h₁ z₂ h₂
      have e1 : z₁ * z₂ * Ring.inverse f ^ (m + 1) = (z₁ * Ring.inverse f ^ m) * (z₂ * Ring.inverse f) := by ring
      rw [e1]
      exact Subalgebra.mul_mem _ (ih z₁ h₁) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mul_inverse_mem_adjoin cc f h₂)
    · intro x y hx hy; rw [add_mul]; exact Subalgebra.add_mem _ hx hy

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mul_inverse_pow_mem_generatedAlgebra (𝔈 : Submodule A K) (IS : Ideal A) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {mc : ℕ} (cc : Fin mc → K)
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (f : K) (n : ℕ) {x : K}
    (hx : x ∈ Q.piece (n, n)) : x * Ring.inverse f ^ n ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc f := by
  have h1 := (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ n x).1 hx
  rw [← hspan] at h1
  obtain ⟨N, a, ha, he⟩ := h1
  have hmem : ∀ t, a t * Ring.inverse f ^ (n * t) ∈
      Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse f) '' Set.range cc) := fun t =>
    pow_mul_inverse_mem_adjoin cc f (n * t) (a t) (by rw [pow_mul]; exact ha t)
  unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isIntegral_of_monic_equation (fun t => (⟨_, hmem t⟩ : Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse f) '' Set.range cc))) (n := N) ?_
  have key := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.integral_equation_scale (Ring.inverse f ^ n) x N a
  beta_reduce at key
  rw [he, mul_zero] at key
  rw [mul_comm x, ← key]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  show a (t + 1) * Ring.inverse f ^ (n * (t + 1)) * _ = _
  rw [pow_mul]; ring

end

end

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.mem_diagonal_piece_iff_isIntegralOver : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesDiagonalMemIffIntegralOver.{u} := fun _ _ _ _ _ Q 𝔈 IS hQ k x => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mem_piece_iff_isIntegralOver Q 𝔈 IS hQ k x

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.diagonal_piece_mul_inverse_pow_mem : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesDiagonalDivMemBlowupChart.{u} := fun _ _ _ _ _ Q 𝔈 IS hQ _ cc hspan f n _ hx => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.mul_inverse_pow_mem_generatedAlgebra Q 𝔈 IS hQ cc hspan f n hx

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ReesPowerMembership.ReesPowerMembership
