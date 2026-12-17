import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.LocalizedCharts.AdjoinRatios
import Desingularization.FunctorialResolution.LocalizedCharts.RatioPrimeIdeal
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.ChartMembership
universe u

section

noncomputable section

section

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.isUnit_of_mem_nonZeroDivisors {K : Type u} [CommRing K] [IsArtinianRing K] {x : K} (hx : x ∈ nonZeroDivisors K) : IsUnit x :=
  IsArtinianRing.isUnit_of_mem_nonZeroDivisors hx

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_algebraMap {K : Type u} [CommRing K] (x : K) (hx : IsUnit x) (z : K) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (algebraMap K (Localization.Away x) z) = z := by
  unfold _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions IsLocalization.Away.lift
  rw [IsLocalization.lift_eq]; rfl

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_invSelf {K : Type u} [CommRing K] (x : K) (hx : IsUnit x) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (IsLocalization.Away.invSelf x) = Ring.inverse x := by
  symm; apply _root_.Desingularization.FunctorialResolution.LocalizedCharts.ring_inverse_eq_of_mul_eq_one
  have h := congrArg (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx) (IsLocalization.Away.mul_invSelf x :
    algebraMap K (Localization.Away x) x * IsLocalization.Away.invSelf x = 1)
  rw [map_mul, map_one, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_algebraMap] at h
  rw [mul_comm]; exact h

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_mem_chart {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {mc : ℕ} (cc : Fin mc → K)
    {𝔟 : Submodule A K} (h𝔟 : Submodule.span A (Set.range cc) = 𝔟) (x : K) (hx : IsUnit x) (y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway 𝔟 x) :
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (y : Localization.Away x) ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc x := by
  let D₂ : Subalgebra A K := _root_.Desingularization.FunctorialResolution.LocalizedCharts.adjoinRatios (Set.range (algebraMap A K)) (Set.range cc) x
  let G₁ : Set (Localization.Away x) := {z | ∃ g ∈ 𝔟,
    z = algebraMap K (Localization.Away x) g * IsLocalization.Away.invSelf x}
  let φA : Localization.Away x →ₐ[A] K := AlgHom.mk (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx) (fun a => by
    rw [IsScalarTower.algebraMap_apply A K (Localization.Away x)]; exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_algebraMap x hx _)
  have hG : ∀ g ∈ 𝔟, g * Ring.inverse x ∈ D₂ := by
    intro g hg
    rw [← h𝔟] at hg
    induction hg using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨j, rfl⟩, rfl⟩)
    | zero => rw [zero_mul]; exact D₂.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact D₂.add_mem ha hb
    | smul a b _ hb => rw [smul_mul_assoc]; exact D₂.smul_mem hb a
  have hmap : (Algebra.adjoin A G₁).map φA ≤ D₂ := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨z, ⟨g, hg, rfl⟩, rfl⟩
    have e : φA (algebraMap K (Localization.Away x) g * IsLocalization.Away.invSelf x) = g * Ring.inverse x := by
      show _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx _ = _
      rw [map_mul, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_algebraMap, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.awayLift_invSelf]
    rw [e]; exact hG g hg
  have hy : IsIntegral (Algebra.adjoin A G₁) (y : Localization.Away x) := by
    have h : (y : Localization.Away x) ∈
        (integralClosure (Algebra.adjoin A G₁) (Localization.Away x)).restrictScalars A := y.2
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at h
    exact h
  let ψ : Algebra.adjoin A G₁ →+* D₂ :=
    (φA.toRingHom.comp (Algebra.adjoin A G₁).val.toRingHom).codRestrict D₂
      (fun z => hmap (Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩))
  have h2 : IsIntegral D₂ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx (y : Localization.Away x)) :=
    hy.map_of_comp_eq ψ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions x hx) (RingHom.ext fun _ => rfl)
  exact (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.mem_relIntegralClosure (D := D₂)).2 h2

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.isIntegralOverSubmodule_self {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (N : Submodule A K) {x : K} (hx : x ∈ N) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N x := by
  classical
  refine ⟨0, fun n => if n = 1 then -x else 0, fun n => ?_, ?_⟩
  · show (if n = 1 then -x else 0) ∈ N ^ n
    split_ifs with h
    · subst h; rw [pow_one]; exact N.neg_mem hx
    · exact Submodule.zero_mem _
  · simp

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.mem_reesDegree_one_zero {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K}
    {IS : Ideal A} (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {c : K} (hc : c ∈ 𝔈) : c ∈ Q.piece (0 + 1, 0) := by
  have h := hR.2 (0 + 1, 0)
  rw [← SetLike.mem_coe, h]
  exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.isIntegralOverSubmodule_self _ (by simpa using hc)

lemma _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.mem_reesDegree_zero_one {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K}
    {IS : Ideal A} (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {c' : K} (hc' : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) : c' ∈ Q.piece (0, 0 + 1) := by
  have h := hR.2 (0, 0 + 1)
  rw [← SetLike.mem_coe, h]
  exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.isIntegralOverSubmodule_self _ (by simpa using hc')

end

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.ChartMembership
