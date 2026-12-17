import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TorusGaussPointHomogeneousDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TorusGaussPoint

namespace TorusGaussPoint

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact le_localizationAt A q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.subset_pullback_of_mem {X : PointSpace k K} {π : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ X) : π R ⊆ pullback X π R :=
  fun _ hf => Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_isUnitIn_of_one_mem_spanIn (hB : ChartAxioms k) [FaithfulSMul k K] {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {S : Set K} (hSR : S ⊆ R)
    (h1 : (1 : K) ∈ spanIn R S) : ∃ s ∈ S, IsUnitIn R s := by
  by_contra hn
  push Not at hn
  have hsub : spanIn R S ⊆ nonUnitsIn R := by
    rw [← hB.nonU_add hL]
    exact Submodule.span_mono fun s hs => ⟨hSR hs, hn s hs⟩
  exact (hsub h1).2 ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ∈ S) (hu : IsUnitIn R s) :
    (1 : K) ∈ spanIn R S := by
  obtain ⟨-, hs0, hsi⟩ := hu
  have h := Submodule.smul_mem (Submodule.span R S) (⟨s⁻¹, hsi⟩ : R)
    (Submodule.subset_span hs : s ∈ Submodule.span R S)
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  have e : ((⟨s⁻¹, hsi⟩ : R) : K) * s = 1 := inv_mul_cancel₀ hs0
  rw [e] at h
  exact h

end TorusGaussPoint

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.existsTorusGaussPoint : ExistsTorusGaussPoint.{u} := by
  intro k K _ _ _ jj F Ach w hA hinv hAX hw
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective k K).2 (algebraMap k K).injective
  obtain ⟨hwX, hw1, Rc, ⟨hRcA, hRcZ⟩, hwc⟩ := hw
  have hAR : Ach ≤ Rc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.le_of_mem_spec hRcA
  have H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.GaussPointData F.G w Ach := by
    refine ⟨fun x hx => ?_, fun x hx => hwc.1 (hAR hx)⟩
    obtain ⟨s, c, hc, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.gradingProperties k).decomp hinv hx
    exact ⟨s, c, ⟨fun l => (hc l).1, e⟩, fun l => (hc l).2⟩
  set γ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussPoint H with hγdef
  have hγA : γ.R ∈ spec Ach := ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussKernel H, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussKernel_isPrime H, rfl⟩
  obtain ⟨S, hSA, hShom, hS⟩ := F.πinv Ach hA hinv hAX
  have hwA : w.R ∈ spec Ach := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties k).chart_mem F.var hAX hwX (fun x hx => hwc.1 (hAR hx))
  obtain ⟨q, hq, hq', hwq, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms k).atPrime (fun x hx => hwc.1 (hAR hx)) hwA
  have hag : AgreeOnHomogeneous F.G w γ := fun l g hg => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussPoint_agree_of_mem_piece H q hq hwq hq' hg
  have hle : ∀ f ∈ Ach, γ.v f ≤ 1 := by
    intro f hf
    rw [hγdef, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussPoint_toFun_of_mem H hf]
    obtain ⟨s, c, hc, hcA⟩ := H.dec f hf
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_eq_sup F.G w hc]
    have : s.sup (fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.nnValue w (c l)) ≤ 1 :=
      Finset.sup_le fun l _ => (show w.v (c l) ≤ 1 from (hwc.2 (c l) (hAR (hcA l))).1)
    exact_mod_cast this
  have hwγ : ∀ f ∈ Ach, w.v f ≤ γ.v f := by
    intro f hf
    rw [hγdef, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussPoint_toFun_of_mem H hf]
    obtain ⟨s, c, hc, hcA⟩ := H.dec f hf
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_eq_sup F.G w hc]
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.nnValue_sum_le w s c (fun l _ => H.sub _ (hcA l))
    rw [← hc.2] at this
    exact_mod_cast this
  have hcenZ : ∀ R' ∈ spec Ach, γ.IsCentredAt R' → (1 : K) ∉ pullback F.X F.π R' := by
    intro R' hR'A hc' h1
    have hR'X : R' ∈ F.X := hAX hR'A
    have hL' : IsLocalSubalgebra R' := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties k).cen_loc hc'
    have hpull : pullback F.X F.π R' ⊆ spanIn R' S := by
      intro f hf
      have key : Submodule.span R' {g | ∃ R0 ∈ F.X, Dominates R' R0 ∧ g ∈ F.π R0} ≤ Submodule.span R' S := by
        refine Submodule.span_le.2 ?_
        rintro g ⟨R0, hR0, hdom, hg⟩
        have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.varietyProperties k).dom_eq F.var hR0 hR'X hL' hdom ⟨le_rfl, subset_rfl⟩
        subst this
        rw [hS R0 hR'A] at hg; exact hg
      exact key hf
    have hAR' : Ach ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.le_of_mem_spec hR'A
    obtain ⟨s, hsS, hsU⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_isUnitIn_of_one_mem_spanIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms k) hL' (fun x hx => hAR' (hSA hx)) (hpull h1)
    obtain ⟨l, hl⟩ := hShom s hsS
    have hγs : γ.v s = 1 := by
      have h2 := hc'.2 s (hAR' (hSA hsS))
      exact le_antisymm h2.1 (not_lt.1 fun hlt => (h2.2.1 hlt) hsU)
    have hws : w.v s = 1 := by rw [← (hag l s hl).2]; exact hγs
    have hsUc : IsUnitIn Rc s := by
      by_contra hn
      have := ((hwc.2 s (hAR (hSA hsS))).2).2 hn
      rw [hws] at this; exact lt_irrefl _ this
    apply hRcZ
    have hsπ : s ∈ F.π Rc := by rw [hS Rc hRcA]; exact Submodule.subset_span hsS
    obtain ⟨-, hs0, hsi⟩ := hsUc
    have h := Submodule.smul_mem (Submodule.span Rc {g | ∃ R0 ∈ F.X, Dominates Rc R0 ∧ g ∈ F.π R0})
      (⟨s⁻¹, hsi⟩ : Rc) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.subset_pullback_of_mem (hAX hRcA) hsπ)
    rw [Subalgebra.smul_def, smul_eq_mul] at h
    have e : ((⟨s⁻¹, hsi⟩ : Rc) : K) * s = 1 := inv_mul_cancel₀ hs0
    rw [e] at h
    exact h
  obtain ⟨R', hR'A, hc'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties k).cen_ex (fun x hx => TorusGaussPoint.le_localizationAt Ach (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussKernel H) hx) hle
  have hgen : ∀ R₁ ∈ spec Ach, w.IsCentredAt R₁ → R₁ ≤ R' := by
    intro R₁ hR₁A hc₁
    obtain ⟨q₁, -, hq₁, hR₁q, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms k).atPrime (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.le_of_mem_spec hR₁A) hR₁A
    obtain ⟨q', -, hq'', hR'q, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms k).atPrime (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.le_of_mem_spec hR'A) hR'A
    rw [hR₁q, hR'q]
    unfold localizationAt
    refine Algebra.adjoin_mono (Set.union_subset_union le_rfl ?_)
    rintro x ⟨b, hb, rfl⟩
    refine ⟨b, fun hb' => hb ?_, rfl⟩
    rw [hq₁]
    have hbR' : ¬ IsUnitIn R' (b : K) := (hq'' b).1 hb'
    have h1 : γ.v b < 1 := ((hc'.2 b (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.le_of_mem_spec hR'A b.2)).2).2 hbR'
    have h2 : w.v b < 1 := lt_of_le_of_lt (hwγ b b.2) h1
    intro hU
    exact (((hc₁.2 b (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.le_of_mem_spec hR₁A b.2)).2).1 h2) hU
  refine ⟨γ, ⟨hAX hγA, ?_, R', ⟨hR'A, hcenZ R' hR'A hc'⟩, hc'⟩, hag,
    fun R₁ hR₁A hc₁ => ⟨R', hR'A, hc', hgen R₁ hR₁A hc₁, hcenZ R' hR'A hc'⟩, fun L fl hfl => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.toFun_le_torusGaussPoint_sum H L fl hfl⟩
  · have h1w : (1 : K) ∈ spanIn w.R S := by rw [← hS w.R hwA]; exact hw1
    obtain ⟨s, hsS, hsU⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.exists_isUnitIn_of_one_mem_spanIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.chartAxioms k) ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundations.valuativePointProperties k).loc w)
      (fun x hx => hwc.1 (hAR (hSA hx))) h1w
    obtain ⟨l, hl⟩ := hShom s hsS
    have hsp : (⟨s, hSA hsS⟩ : Ach) ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussKernel H := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.torusGaussValue_ne_zero_iff_isUnitIn H hl (hSA hsS)).2 hsU
    rw [hS γ.R hγA]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.one_mem_spanIn_of_isUnitIn hsS (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.isUnitIn_localizationAt Ach (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TorusGaussPoint.TorusGaussPoint.gaussKernel H) hsp)

end TorusGaussPoint

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
