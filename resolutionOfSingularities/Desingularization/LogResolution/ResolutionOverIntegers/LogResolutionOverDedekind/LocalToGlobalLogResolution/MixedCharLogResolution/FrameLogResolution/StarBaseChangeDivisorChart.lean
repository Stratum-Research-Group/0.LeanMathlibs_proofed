import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def StarBaseChangeDivisorChart : Prop := ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β →
  ∀ (Q' : AddSubmonoid (Fin r → ℤ)) (j : Fin r → ℤ), IsToric Q' → Q ≤ Q' → j ∈ Q →
    (∀ q' ∈ Q', ∃ c : ℕ, q' + c • j ∈ Q) →
    (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → ∃ γ ∈ Q, γ - j ∈ Q' ∧ IsUnitIn R (unitMonomial e γ)) →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q})) ∧
    Nonempty (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p (Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q})) Q' e α β)

theorem starBaseChangeDivisorChart : StarBaseChangeDivisorChart.{u} p := by
  intro K _ _ _ A r Q e α β hA T Q' j hQ'T hQQ' hj hjc hcos
  exact (Fact.out : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p)).toricAdicChartExtendMonoid p.p p.κ p.red p.e p.m0 p.s p.parameters p.φ p.hB K A Q e α β
    (ResidueCharacteristic.not_isUnit_residueChar p) hA T Q' j hQ'T hQQ' hj hjc hcos

theorem exists_add_nsmul_mem_of_mem_saturation {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}
    (hQsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) (hΓ : Γ ⊆ Q) (hj : j ∈ Q)
    (hsat : ∀ q' ∈ Q', ∃ n : ℕ, 0 < n ∧
      n • q' ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ)) :
    ∀ q' ∈ Q', ∃ c : ℕ, q' + c • j ∈ Q := by
  have hcl : ∀ y ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ),
      ∃ c : ℕ, y + c • j ∈ Q := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨g, hg, rfl⟩
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hΓ hg⟩
    | zero => exact ⟨0, by simpa using Q.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨c₁, h₁⟩ := hx
      obtain ⟨c₂, h₂⟩ := hy
      refine ⟨c₁ + c₂, ?_⟩
      have : x + y + (c₁ + c₂) • j = (x + c₁ • j) + (y + c₂ • j) := by rw [add_nsmul]; abel
      rw [this]; exact Q.add_mem h₁ h₂
  intro q' hq'
  obtain ⟨n, hn, hnq⟩ := hsat q' hq'
  obtain ⟨c, hc⟩ := hcl _ hnq
  refine ⟨c, hQsat _ n hn ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : (m + 1) • (q' + c • j) = ((m + 1) • q' + c • j) + (m * c) • j := by
    rw [smul_add, smul_smul, show (m + 1) * c = c + m * c by ring, add_nsmul j c (m * c)]; abel
  rw [this]
  exact Q.add_mem hc (Q.nsmul_mem hj _)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
