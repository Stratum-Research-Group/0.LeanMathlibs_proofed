import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ProductChartExtensionPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.IntegralResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

namespace TiltPointExtension

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TiltPointExtension.eq_of_hasValue {Vp : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} {f : K}
    {c c' : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c') : c = c' := by
  obtain ⟨_, e1⟩ := h
  obtain ⟨_, e2⟩ := h'
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj (e1.symm.trans e2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TiltPointExtension.hasValue_congr {Vp : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K} {f g : K}
    {c : O} (e : f = g) (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ g c := e ▸ h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TiltPointExtension.inv_mem_support_of_hasValue {Vp : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) {y : K}
    {c : O} (hv : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp τ y c) (hc : c ≠ 0) : y⁻¹ ∈ τ.R := by
  obtain ⟨hy, e⟩ := hv
  have h0 : τ.η ⟨y, hy⟩ ≠ 0 := by
    rw [e]; exact fun h0 => hc (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj (by rw [h0, map_zero]))
  by_contra hn
  exact h0 ((τ.ker ⟨y, hy⟩).2 (fun hU => hn hU.2.2))

variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TiltPointExtension.exists_tiltPoint_extension (Vp : PerfectCompleteValuation p O) (ib : Kb →ₐ[kb] K) (Rb : Subalgebra kb Kb) (A : Subalgebra kb K) (φ : A →+* O)
    (τO : Rb →+* O) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb) (q : Ideal Rb) (hq : q.IsPrime) (hR : τP.R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Rb q)
    (hτO : ∀ x : Rb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp τP x (τO x))
    (hRA : ∀ y : Rb, ib (y : Kb) ∈ A) (hφ : ∀ (y : Rb) (hy : ib (y : Kb) ∈ A), φ ⟨ib y, hy⟩ = τO y)
    (hcont : ∀ x : Kb, ib x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (RingHom.ker φ) → x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Rb (RingHom.ker τO)) :
    ∃ ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K, ζ.R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (RingHom.ker φ) ∧ (∀ a : A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a (φ a)) ∧
      (∀ y : Rb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (ib y) (τO y)) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltPointRestriction.IsRestriction ib ζ τP := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨ζ, hζR, hζη⟩ := ValuationLtOneIdeal.exists_tiltPoint_of_ringHom Vp A φ
  have hAζ : ∀ a : A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a (φ a) := fun a =>
    ⟨by rw [hζR]; exact Algebra.subset_adjoin (Or.inl a.2), hζη a _⟩
  have hRbζ : ∀ y : Rb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (ib y) (τO y) := fun y => by
    have := hAζ ⟨ib y, hRA y⟩
    rwa [hφ] at this
  have hRbP : ∀ y : Rb, (y : Kb) ∈ τP.R := fun y => by
    rw [hR]; exact Algebra.subset_adjoin (Or.inl y.2)
  have ne0 : ∀ b : Rb, b ∉ q → (b : Kb) ≠ 0 := fun b hb h =>
    hb (by rw [show b = 0 from Subtype.ext h]; exact q.zero_mem)
  have hne : ∀ b : Rb, b ∉ q → τO b ≠ 0 := by
    intro b hb h0
    have hbU : IsUnitIn τP.R (b : Kb) := ⟨hRbP b, ne0 b hb, by
      rw [hR]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
    obtain ⟨hb1, e⟩ := hτO b
    exact (τP.ker ⟨b, hb1⟩).1 (by rw [e, h0, map_zero]) hbU
  have hsub : τP.R ≤ ζ.R.comap ib := by
    rw [hR]
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · show ib x ∈ ζ.R
      rw [hζR]; exact Algebra.subset_adjoin (Or.inl (hRA ⟨x, hx⟩))
    · show ib (b : Kb)⁻¹ ∈ ζ.R
      rw [map_inv₀, hζR]
      refine Algebra.subset_adjoin (Or.inr ⟨⟨ib b, hRA b⟩, ?_, rfl⟩)
      rw [RingHom.mem_ker, hφ]
      exact hne b hb
  have hle : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Rb (RingHom.ker τO) ≤ τP.R := by
    apply Algebra.adjoin_le
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact hRbP ⟨y, hy⟩
    · exact inv_mem_support_of_hasValue τP (hτO b) (fun h0 => hb (RingHom.mem_ker.2 h0))
  have hsup : ζ.R.comap ib ≤ τP.R := by
    intro x hx
    have hx' : ib x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (RingHom.ker φ) := by rw [← hζR]; exact hx
    exact hle (hcont x hx')
  refine ⟨ζ, hζR, hAζ, hRbζ, le_antisymm hsub hsup, ?_⟩
  intro x hx hx'
  have hx2 : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Rb q := hR ▸ hx
  obtain ⟨a, s, hs, hxe⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.mem_localizationAt hq).1 hx2
  have hs0 : (s : Kb) ≠ 0 := ne0 s hs
  obtain ⟨ha1, ea1⟩ := hτO a
  obtain ⟨hs1, es1⟩ := hτO s
  obtain ⟨ha2, ea2⟩ := hRbζ a
  obtain ⟨hs2, es2⟩ := hRbζ s
  have hc : algebraMap O (FractionRing O) (τO s) ≠ 0 := fun h =>
    hne s hs (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj (by rw [h, map_zero]))
  have m1 : τP.η ⟨x, hx⟩ * algebraMap O (FractionRing O) (τO s) = algebraMap O (FractionRing O) (τO a) := by
    rw [← es1, ← ea1, ← map_mul]; congr 1; apply Subtype.ext
    show x * s = a
    rw [hxe, div_mul_cancel₀ _ hs0]
  have m2 : ζ.η ⟨ib x, hx'⟩ * algebraMap O (FractionRing O) (τO s) = algebraMap O (FractionRing O) (τO a) := by
    rw [← es2, ← ea2, ← map_mul]; congr 1; apply Subtype.ext
    show ib x * ib s = ib a
    rw [← map_mul, hxe, div_mul_cancel₀ _ hs0]
  exact mul_right_cancel₀ hc (m1.trans m2.symm)

end TiltPointExtension

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.tiltPointExtends_of_existsRingHomExtension {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    (Λ kb : Type u) [CommRing Λ] [Field kb] (h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ExistsRingHomExtensionToProductChart O) (h2 : ∀ [IsDomain O], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.MemLocalizationAtKerOfProductChart O)
    (h3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ExistsRingHomOfIntegralTiltPoint Vp) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltPointExtends Vp Λ kb := by
  have hdom := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  intro red mt t KV _ _ j FV TD ek CD K _ _ E τP b₀ hspec hint hπ hunit
  obtain ⟨τO, hτO⟩ := h3 kb TD.Kb τP CD.D.Rb hint
  obtain ⟨P, hPc, hPh, c0, hc0, hc0e⟩ := E.h_pol
  obtain ⟨Ph, hPh'⟩ : P ∈ Set.range (MvPolynomial.map CD.D.Rb.val.toRingHom) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hy
    exact ⟨⟨_, hPc d⟩, rfl⟩
  have hψ : coeffMapEval E.ib E.β CD.D.Rb Ph = E.h := by
    rw [← hPh, ← hPh', coeffMapEval, RingHom.comp_apply, ← MvPolynomial.map_map, MvPolynomial.aeval_def]
    rfl
  have hu : IsUnit (MvPolynomial.eval₂ τO b₀ Ph) := by
    have hv := hunit P (MvPolynomial.map τO Ph) hPc hPh (fun d => by
      rw [MvPolynomial.coeff_map, ← hPh', MvPolynomial.coeff_map]; exact hτO _)
    rw [MvPolynomial.eval_map] at hv
    exact isUnit_of_dvd_one (Vp.dvd_of_le 1 _ (by rw [hv, map_one]))
  obtain ⟨hF, hrep, φ, hφ⟩ := h1 kb TD.Kb K E.ib E.β CD.D.Rb E.h Ph τO b₀ E.indep hψ E.h_ne hu
  have hpC : ∀ y : CD.D.Rb, coeffMapEval E.ib E.β CD.D.Rb (MvPolynomial.C y) = E.ib y := fun y => by simp [coeffMapEval]
  have hpX : ∀ b, coeffMapEval E.ib E.β CD.D.Rb (MvPolynomial.X b) = E.β b := fun b => by simp [coeffMapEval]
  have hφx : ∀ F (x : K) (hx : x ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart E.ib E.β CD.D.Rb E.h), coeffMapEval E.ib E.β CD.D.Rb F = x →
      φ ⟨x, hx⟩ = MvPolynomial.eval₂ τO b₀ F := by
    rintro F x hx rfl; exact hφ F hx
  have hRA : ∀ y : CD.D.Rb, E.ib (y : TD.Kb) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart E.ib E.β CD.D.Rb E.h := fun y => by
    rw [← hpC]; exact hF _
  have hφib : ∀ (y : CD.D.Rb) (hy : E.ib (y : TD.Kb) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart E.ib E.β CD.D.Rb E.h), φ ⟨E.ib y, hy⟩ = τO y :=
    fun y hy => by rw [hφx _ _ hy (hpC y), MvPolynomial.eval₂_C]
  have hfrac := (TD.T.chRb CD.D CD.mem).1.2.1
  have hcont := h2 kb TD.Kb K E.ib E.β CD.D.Rb E.h Ph τO b₀ φ E.indep hψ E.h_ne hu hfrac hrep hφ
  obtain ⟨q, hq, hR⟩ := hspec
  obtain ⟨ζ, hζR, hAζ, hRbζ, hres⟩ :=
    TiltPointExtension.exists_tiltPoint_extension Vp E.ib CD.D.Rb _ φ τO τP q hq hR hτO hRA hφib hcont
  obtain ⟨c, hvc, hc0', hc1⟩ := hπ
  obtain rfl : c = τO CD.D.πRb := TiltPointExtension.eq_of_hasValue hvc (hτO _)
  refine ⟨ζ, ⟨?_, ?_, ⟨τO CD.D.πRb, TiltPointExtension.hasValue_congr E.hπA.symm (hRbζ _), hc0', hc1⟩⟩, hres, ?_⟩
  · rw [E.A_eq]; exact ⟨_, RingHom.ker_isPrime φ, hζR⟩
  · intro a
    have ha : (a : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart E.ib E.β CD.D.Rb E.h := by rw [← E.A_eq]; exact a.2
    exact ⟨φ ⟨a, ha⟩, hAζ ⟨a, ha⟩⟩
  · intro b
    have hb : E.β b ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart E.ib E.β CD.D.Rb E.h := by rw [← hpX]; exact hF _
    have := hAζ ⟨_, hb⟩
    rwa [hφx (MvPolynomial.X b) _ hb (hpX b), MvPolynomial.eval₂_X] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
