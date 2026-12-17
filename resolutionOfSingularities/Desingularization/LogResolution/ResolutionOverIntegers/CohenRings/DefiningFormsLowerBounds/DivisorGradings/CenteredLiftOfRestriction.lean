import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftedSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftedSupport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorusCoordinateUnitPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionInvariantCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelResidueMaps
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftsOffBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftedSeminormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveCenterLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LiftedSeminormCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialFractionRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.GaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover Polynomial
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm.exists_isCentredAt_of_restrictsTo [IsNoetherianRing Λ] (D : DivisorConstructionData Λ p e t) {wH : LocalSeminorm Λ D.H.K} {R0 : Subalgebra Λ D.H.K}
    (hR0 : R0 ∈ D.H.F.X) (hc : wH.IsCentredAt R0) (hπ : idealNorm D.H.F.X D.H.F.π wH = Real.exp (-1))
    {wHp : LocalSeminorm Λ D.Hp.K} (hR : wHp.R ∈ D.Hp.F.X) (hres : wHp.RestrictsTo wH)
    (hT : wHp.v D.Tp ^ D.S.radiusExponent = Real.exp (-1)) : ∃ R ∈ D.Hp.F.X, wHp.IsCentredAt R := by
  have hb : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hgr : GradingProperties Λ := gradingProperties_of_chartAxioms Λ hb
  have he0 : (0 : ℝ) < Real.exp (-1) := Real.exp_pos _
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hA⟩ := exists_torsorData_mem_spec hb hgr D.H.F.inv D.thyp hR0
  have hTD' := hRadiusTorsorChartData
  obtain ⟨-, -, -, hm₁A, hm₂A, -, -, hgen⟩ := hTD'
  obtain ⟨hg1, hg2⟩ := hgen R0 hA
  have hAR : A ≤ R0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hA
  have hRw : R0 ≤ wH.R := hc.1
  have hm₁π : m₁ ∈ D.H.F.π R0 := by rw [hg1]; exact Submodule.subset_span (Set.mem_singleton m₁)
  have hmax : ∀ f ∈ D.H.F.π R0, wH.v f ≤ wH.v m₁ := by
    intro f hf
    rw [hg1] at hf
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    show wH.v ((r : D.H.K) * m₁) ≤ _
    rw [wH.mul _ (hRw r.2) _ (hRw (hAR hm₁A))]
    have h1 := (hc.2 r r.2).1
    have h2 := wH.nonneg m₁
    nlinarith
  have hv1 : wH.v m₁ = Real.exp (-1) := by
    rw [← hπ, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.idealNorm_eq_of_le_toFun D.H.F.var hR0 hc hm₁π hmax]
  have hm₂U : IsUnitIn R0 m₂ := PolynomialFractionRing.isUnitIn_of_one_mem_spanIn (hAR hm₂A) (by rw [← hg2]; exact one_mem R0)
  have hvm₂ : wH.v m₂ = 1 := by
    have h1 := (hc.2 m₂ hm₂U.1).1
    have h2 := (hc.2 m₂⁻¹ hm₂U.2.2).1
    have h3 := wH.mul _ (hRw hm₂U.1) _ (hRw hm₂U.2.2)
    rw [mul_inv_cancel₀ hm₂U.2.1, wH.one] at h3
    nlinarith [wH.nonneg m₂, wH.nonneg m₂⁻¹]
  have hdown : ∀ a, a ∈ wH.R → algebraMap D.H.K D.Hp.K a ∈ wHp.R := fun a ha => by
    have : a ∈ comapBase (K := D.H.K) wHp.R := by rw [← hres.1]; exact ha
    exact this
  have hvup : ∀ a, wHp.v (algebraMap D.H.K D.Hp.K a) = wH.v a := fun a => (hres.2 a).symm
  have hm₁U : IsUnitIn wH.R m₁ := isUnitIn_point_of_apply_ne_zero wH (hRw (hAR hm₁A)) (by rw [hv1]; exact he0.ne')
  have hm₂U' : IsUnitIn wH.R m₂ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hRw hm₂U
  have hvm₁i : wH.v m₁⁻¹ = (Real.exp (-1))⁻¹ := by
    have h3 := wH.mul _ hm₁U.1 _ hm₁U.2.2
    rw [mul_inv_cancel₀ hm₁U.2.1, wH.one, hv1] at h3
    exact eq_inv_of_mul_eq_one_right h3.symm
  have hTne : wHp.v D.Tp ≠ 0 := by
    intro h; rw [h, zero_pow (by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega)] at hT; linarith
  have hTR : D.Tp ∈ wHp.R := mem_point_of_apply_ne_zero wHp hTne
  have hTpUnit : IsUnitIn wHp.R D.Tp := isUnitIn_point_of_apply_ne_zero wHp hTR hTne
  set u := algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent with hu
  have hq : m₂ / m₁ ∈ wH.R := by rw [div_eq_mul_inv]; exact mul_mem hm₂U'.1 hm₁U.2.2
  have huR : u ∈ wHp.R := mul_mem (hdown _ hq) (pow_mem hTR _)
  have hvu : wHp.v u = 1 := by
    rw [hu, wHp.mul _ (hdown _ hq) _ (pow_mem hTR _), PolynomialFractionRing.apply_pow wHp hTR, hT, hvup, div_eq_mul_inv,
      wH.mul _ hm₂U'.1 _ hm₁U.2.2, hvm₂, hvm₁i]
    field_simp
  have huU : IsUnitIn wHp.R u := isUnitIn_point_of_apply_ne_zero wHp huR (by rw [hvu]; exact one_ne_zero)
  have hvui : wHp.v u⁻¹ = 1 := by
    have h3 := wHp.mul _ huU.1 _ huU.2.2
    rw [mul_inv_cancel₀ huU.2.1, wHp.one, hvu, one_mul] at h3
    exact h3.symm
  obtain ⟨-, hNorm, -⟩ := hb.pt (isChartPoint_of_mem_of_isNormalVariety D.Hp.F.var hR)
  set C0 := Algebra.adjoin Λ (((mapToExtensionField (K' := D.Hp.K) A : Subalgebra Λ D.Hp.K) : Set D.Hp.K) ∪ {u, u⁻¹}) with hC0
  have hC0R : C0 ≤ wHp.R := by
    apply Algebra.adjoin_le
    rintro x (⟨a, ha, rfl⟩ | rfl | hx)
    · exact hdown a (hRw (hAR ha))
    · exact huR
    · rw [Set.mem_singleton_iff.1 hx]; exact huU.2.2
  have hBdef : radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization C0 := rfl
  have hBR : radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp ≤ wHp.R := by
    rw [hBdef]; exact normalization_le_of_le hC0R hNorm
  have hC01 : ∀ c ∈ C0, wHp.v c ≤ 1 := by
    intro c hc'
    induction hc' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, rfl⟩ | rfl | hx
      · show wHp.v (algebraMap D.H.K D.Hp.K a) ≤ 1
        rw [hvup]; exact (hc.2 a (hAR ha)).1
      · rw [hvu]
      · rw [Set.mem_singleton_iff.1 hx, hvui]
    | algebraMap r => exact wHp.triv r
    | add x y hx hy ihx ihy => exact (wHp.add _ (hC0R hx) _ (hC0R hy)).trans (max_le ihx ihy)
    | mul x y hx hy ihx ihy =>
      rw [wHp.mul _ (hC0R hx) _ (hC0R hy)]
      exact mul_le_one₀ ihx (wHp.nonneg _) ihy
  have hB1 : ∀ b ∈ radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp, wHp.v b ≤ 1 := by
    intro b hbB
    have hbR := hBR hbB
    rw [hBdef] at hbB
    induction hbB using Algebra.adjoin_induction with
    | mem x hx => exact PolynomialFractionRing.apply_le_one_of_isIntegral wHp hC0R hC01 (hBR (by rw [hBdef]; exact Algebra.subset_adjoin hx)) hx
    | algebraMap r => exact wHp.triv r
    | add x y hx hy ihx ihy =>
      have hxR : x ∈ wHp.R := hBR (by rw [hBdef]; exact hx)
      have hyR : y ∈ wHp.R := hBR (by rw [hBdef]; exact hy)
      exact (wHp.add _ hxR _ hyR).trans (max_le (ihx hxR) (ihy hyR))
    | mul x y hx hy ihx ihy =>
      have hxR : x ∈ wHp.R := hBR (by rw [hBdef]; exact hx)
      have hyR : y ∈ wHp.R := hBR (by rw [hBdef]; exact hy)
      rw [wHp.mul _ hxR _ hyR]
      exact mul_le_one₀ (ihx hxR) (wHp.nonneg _) (ihy hyR)
  let Pc : Ideal (radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp) :=
    { carrier := {b | wHp.v (b : D.Hp.K) < 1}
      add_mem' := fun {a b} ha hb' => by
        show wHp.v ((a : D.Hp.K) + b) < 1
        exact lt_of_le_of_lt (wHp.add _ (hBR a.2) _ (hBR b.2)) (max_lt ha hb')
      zero_mem' := by show wHp.v (0 : D.Hp.K) < 1; rw [apply_zero]; exact zero_lt_one
      smul_mem' := fun c {x} hx => by
        show wHp.v ((c : D.Hp.K) * x) < 1
        rw [wHp.mul _ (hBR c.2) _ (hBR x.2)]
        have h1 := hB1 c c.2
        have hx' : wHp.v (x : D.Hp.K) < 1 := hx
        nlinarith [wHp.nonneg (c : D.Hp.K), wHp.nonneg (x : D.Hp.K)] }
  have hprime : Pc.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one]
      intro h
      have : wHp.v (1 : D.Hp.K) < 1 := h
      rw [wHp.one] at this; exact lt_irrefl _ this
    · intro a b hab
      have hab' : wHp.v ((a : D.Hp.K) * b) < 1 := hab
      rw [wHp.mul _ (hBR a.2) _ (hBR b.2)] at hab'
      by_contra hn
      push Not at hn
      obtain ⟨ha, hb'⟩ := hn
      have ha' : ¬ wHp.v (a : D.Hp.K) < 1 := ha
      have hb'' : ¬ wHp.v (b : D.Hp.K) < 1 := hb'
      push Not at ha' hb''
      nlinarith
  have hcR : localizationAt (radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp) Pc ≤ wHp.R := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hbP, rfl⟩)
    · exact hBR hx
    · have hbP' : ¬ wHp.v (b : D.Hp.K) < 1 := hbP
      have hv : wHp.v (b : D.Hp.K) = 1 := le_antisymm (hB1 _ b.2) (not_lt.mp hbP')
      exact (isUnitIn_point_of_apply_ne_zero wHp (hBR b.2) (by rw [hv]; exact one_ne_zero)).2.2
  refine ⟨localizationAt (radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp) Pc, ?_, hcR, ?_⟩
  · rw [D.isRadiusTorsorFrame.2.2.1]; exact ⟨A, m₁, m₂, hRadiusTorsorChartData, ⟨Pc, hprime, rfl⟩⟩
  · intro f hf
    obtain ⟨a, s, hs, hfs⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.exists_mul_eq_of_mem_localizationAt _ Pc hprime hf
    have hs' : ¬ wHp.v (s : D.Hp.K) < 1 := hs
    have hvs : wHp.v (s : D.Hp.K) = 1 := le_antisymm (hB1 _ s.2) (not_lt.mp hs')
    have hfR := hcR hf
    have hva : wHp.v f = wHp.v (a : D.Hp.K) := by rw [← hfs, wHp.mul _ hfR _ (hBR s.2), hvs, mul_one]
    have hsU : IsUnitIn (localizationAt (radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp) Pc) (s : D.Hp.K) :=
      Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.isUnitIn_localizationAt _ Pc hs
    refine ⟨by rw [hva]; exact hB1 _ a.2, ?_⟩
    rw [hva]
    have key : IsUnitIn (localizationAt (radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp) Pc) f ↔
        IsUnitIn (localizationAt (radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp) Pc) (a : D.Hp.K) := by
      constructor
      · intro h; rw [← hfs]; exact isUnitIn_mul h hsU
      · intro h
        have e : f = a * (s : D.Hp.K)⁻¹ := by rw [← hfs]; field_simp [hsU.2.1]
        rw [e]; exact isUnitIn_mul h (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.inv hsU)
    rw [key, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hprime a]
    exact Iff.rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.LiftedSeminorm
