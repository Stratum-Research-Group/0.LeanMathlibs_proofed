import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToricAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricDataFromChart
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution (fg_adjoin_range)
section
variable {Λ K₂ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.monomialAlgebra_fg {K : Type u} [Field K] [Algebra Λ K] [Algebra K K₂] [IsScalarTower Λ K K₂] {p : ℕ}
    {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (T : K₂) {s' k : ℕ} (q : Fin s' → (Fin c.n → ℤ) × ℤ)
    (w : Fin k → (Fin c.n → ℤ) × ℤ) : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra c T q w).FG := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LaurentMonomials.monomialAlgebra
  simp only [Algebra.adjoin_union]
  refine ((Subalgebra.FG.sup ?_ (fg_adjoin_range _)).sup (fg_adjoin_range _)).sup (fg_adjoin_range _)
  have e : Set.range (fun a : c.A => algebraMap K K₂ (a : K)) = (IsScalarTower.toAlgHom Λ K K₂) '' (c.A : Set K) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  rw [e, Algebra.adjoin_image, Algebra.adjoin_eq]
  exact Subalgebra.FG.map _ c.chart.1
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonApproximation Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusTorsorLocallyToric_of_chartExists_of_toricAtPoint (hC : RadiusTorsorChartExists Λ p κ red s t φ) (hP : RadiusTorsorToricAtPoint Λ p κ red s t φ) :
    RadiusTorsorLocallyToric Λ p κ red s t φ := by
  intro hW K K₂ _ _ _ _ _ _ _ _ j F F₂ V T r₀ mm hp hsc hV hpr hr0 htors hmI hmInv hmono hsnc cV z hz R' hR' W' hW' hd hdz
  obtain ⟨A₁, hA₁, hRA, hA₁sub⟩ :=
    hC hW K K₂ j F F₂ V T r₀ mm hp hsc hV hpr hr0 htors hmI hmInv hmono hsnc cV z hz R' hR' W' hW' hd hdz
  obtain ⟨s', k, q, w, hBasisAdapted, hRB, hT⟩ :=
    hP hW K K₂ j F F₂ V T r₀ mm hp hsc hV hpr hr0 htors hmI hmInv hmono hsnc cV z hz R' hR' W' hW' hd hdz
  obtain ⟨d₀, hd₀B, hd₀, hR'd, hsub⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ToricMonomialAlgebra.exists_spec_away_subset_spec_of_mem_spec (monomialAlgebra_fg cV T q w) hA₁ hRB hRA
  exact ⟨s', k, q, w, d₀, hBasisAdapted, hd₀B, hd₀, hR'd, fun R hR => hA₁sub R (hsub hR), hT⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
