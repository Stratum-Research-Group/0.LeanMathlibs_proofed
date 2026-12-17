import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupChartCoverSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizationAffineCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizationAffineCoverSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartCoverOfNormalFinite
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

section

variable {S W B : Scheme.{u}} {b : B ⟶ S} {ν : W ⟶ B} {K : S.IdealSheafData} {U : S.affineOpens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_chart_cover_of_normal_finite [IsFinite ν] (DB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b K U) (hWn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W) (UB : B.Opens)
    (hiso : IsIso (ν ∣_ UB)) (hdense : Dense ((ν ⁻¹ᵁ UB : W.Opens) : Set W))
    [QuasiCompact (ν ≫ b)] [QuasiSeparated (ν ≫ b)] (G : Finset Γ(S, U))
    (hG : Ideal.span (G : Set Γ(S, U)) = K.ideal U) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.toSpecIntegralClosure (ν ≫ b) U) (_root_.Desingularization.Blowup.specIdealSheaf
      (letI := ((ν ≫ b).app U).hom.toAlgebra
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal ((K.ideal U).map (algebraMap Γ(S, U)
        (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) ^ d))) := by
  letI := ((ν ≫ b).app U).hom.toAlgebra
  have hGI : ∀ a ∈ G, a ∈ K.ideal U := fun a ha => hG ▸ Ideal.subset_span ha
  have key : ∀ a : Γ(S, U), ∃ e : ℕ, a ∈ G → _ := fun a => by
    by_cases ha : a ∈ G
    · obtain ⟨-, -, -, e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_integrality_of_normal_finite DB hWn UB hiso hdense a (hGI a ha)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose e he using key
  refine ⟨G.sup e ⊔ 1, fun d hd => ?_⟩
  have hd1 : 0 < d := lt_of_lt_of_le one_pos (le_trans le_sup_right hd)
  have hde : ∀ a ∈ G, e a ≤ d := fun a ha => le_trans (Finset.le_sup ha) (le_trans le_sup_left hd)
  have hspan : Ideal.span ((algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) ''
      (G : Set Γ(S, U))) = (K.ideal U).map (algebraMap Γ(S, U)
        (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens)))) := by
    rw [← hG, Ideal.map_span]
  have hfix := fun a (ha : a ∈ G) => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_integrality_of_normal_finite DB hWn UB hiso hdense a (hGI a ha)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsBlowupChartCover.isBlowupAlongIdealSheaf (O' := (ν ≫ b) ⁻¹ᵁ (U : S.Opens))
    (φ := (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens))).val.toRingHom)
    (s := G) (g := algebraMap Γ(S, U) (integralClosure Γ(S, U) Γ(W, (ν ≫ b) ⁻¹ᵁ (U : S.Opens))))
    (O := fun a => ν ⁻¹ᵁ DB.Bc a) (hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.preimage_chart_le_preimage DB)
    { hd := hd1
      hKJ := by rw [hspan]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal _
      hJ := fun x hx => by rw [hspan]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff _ _).mp hx
      hO := fun a ha => (DB.aff a (hGI a ha)).preimage ν
      hcov := fun x hx => by
        rw [Scheme.Hom.comp_preimage] at hx
        obtain ⟨a, ha, hxa⟩ := DB.cov G hG (ν.base x) hx
        exact ⟨a, ha, hxa⟩
      hα := fun a ha => (hfix a ha).1
      h6 := fun a ha c hc => (hfix a ha).2.1 c (hGI c hc)
      hc1 := fun a ha j hj => ((he a ha).2 d (hde a ha)).1 ⟨j, j.2⟩ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff _ _).mp hj)
      hc2 := fun a ha c => by
        refine Subring.closure_mono ?_ (((he a ha).2 d (hde a ha)).2 c)
        rintro y (⟨r, rfl⟩ | ⟨j, hj, hjy⟩)
        · exact Or.inl ⟨r, rfl⟩
        · exact Or.inr ⟨j, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff _ _).mpr hj, hjy⟩
      h4 := fun a ha r hr => by
        obtain ⟨m, hm⟩ := (hfix a ha).2.2.1 r.1 hr
        refine ⟨m, Subtype.ext ?_⟩
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
        exact hm
      hbo := fun a ha c hc t ht => by
        obtain ⟨tB, htB⟩ := DB.dvd c (hGI c hc) a (hGI a ha)
        have hnzd := (hfix c hc).1
        have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction DB c ((ν ≫ b).app U c) * ν.app (DB.Bc c) tB = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction DB c ((ν ≫ b).app U a) := by
          rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction_app, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction_app, ← map_mul, htB]
        have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction DB c ((ν ≫ b).app U c) * (ν.app (DB.Bc c) tB - t) = 0 := by
          rw [mul_sub, h1]
          have ht' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction DB c ((ν ≫ b).app U c) * t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartRestriction DB c ((ν ≫ b).app U a) := ht
          rw [ht', sub_self]
        have h3 : t = ν.app (DB.Bc c) tB :=
          (sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnzd).1 _ h2)).symm
        rw [h3, ← Scheme.preimage_basicOpen]
        exact ν.preimage_mono (DB.bo2 a (hGI a ha) c (hGI c hc) tB htB) }

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartCoverOfNormalFinite
