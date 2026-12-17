import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.MultiplicativeDirection
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsGaussPointOfBall (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) (T : TaylorMapComputesNorms vk) (D : LogOrderNumericalProperties vk) : ExistsGaussPointOfBall vk := by
  intro K _ _ j F s hPP hs w hw R hCn hGood r hr0 hr1
  classical
  set W := normalizedBlowup F.X s with hWdef
  have hWm : F.IsAdmissibleBlowup W := ⟨s, hs, rfl⟩
  obtain ⟨hWv, -, hMod, hπW, -, hiff⟩ := L.model.var hWm
  have hWo : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => L.var.pt hWv hR⟩
  have hRW : R ∈ W := hCn.1
  have hwR : w.HasCenter R := hCn.2
  obtain ⟨A, hA, hRA, hAW⟩ := L.var.pt hWv hRW
  have hRpt : IsPoint R := ⟨A, hA, hRA⟩
  obtain ⟨hRloc, -⟩ := L.base.pt hRpt
  let c := Classical.choice hGood
  obtain ⟨τ, h0, hτ, hk'⟩ := (L.taylorPt K _ R hRpt c).1 1
  have hk : MapsCoeffsInto τ (R : Set K) := hk' R.one_mem
  have hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.mapsFieldOfDefinitionToPowerSeries_of_isLogTranslation L FC hRpt c τ h0 hτ
  have hgrp := composeExpansions_self_eq_subst_formalGroupLaw L.sepBasis FC.seriesExpansion_exists hRpt c τ h0 hτ
  set ν : K → ℝ := fun g => weightedGaussNorm w.v r (τ g) with hνdef
  have hSNw : IsBoundedMulSeminorm R w.v := FC.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hwR
  have hSN : IsBoundedMulSeminorm R ν := by
    rcases hr1.lt_or_eq with hlt | heq
    · exact isBoundedMulSeminorm_weightedGaussNorm_comp τ hSNw hk hr0 hlt
    · have := FC.gauss.gaussNorm_comp_isBoundedMulSeminorm τ (Or.inl hRpt) hlev hSNw hk
      have e : ν = fun f => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm w.v (τ f) := by funext f; rw [hνdef, heq]; exact weightedGaussNorm_one _
      rw [e]; exact this
  have hv0 : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)
  have hνc : ∀ c : k, algebraMap k K c ∈ R → ν (algebraMap k K c) = w.v (algebraMap k K c) := fun c hc => by
    refine le_antisymm (weightedGaussNorm_le_of_forall_le fun d => ?_) (le_weightedGaussNorm_of_mem hwR h0 hk hr0 hr1 hc)
    have e : τ (algebraMap k K c) = C (algebraMap k K c) := by
      rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    rw [e, coeff_C]
    split_ifs with hd
    · rw [hd]; simp
    · rw [hv0, zero_mul]; exact w.nonneg _
  obtain ⟨η, hηR, hηv, ξ, hξR, hηξ, hU⟩ := FC.gauss.exists_pt hSN (w.triv.imp
    (fun h c hc => (hνc c hc).trans (h c)) (fun h c hc0 hc => (hνc c hc).trans (h c hc0)))
  obtain ⟨hξW, hRξ⟩ := (L.var.gen hWv hRW).1 hξR
  obtain ⟨hηW, hRη⟩ := (L.var.gen hWv hRW).1 hηR
  have hξgood : HasLogCoordinates (pullback F.X F.π) ξ := by
    obtain ⟨hopen, -⟩ := L.standing_hypotheses.go K j F W hWm
    obtain ⟨A', -, hRA', hA'⟩ := hopen.2 R ⟨hRW, hGood⟩
    exact (hA' (L.base.trans hRA' hξR)).2
  have hνge : ∀ g ∈ R, w.v g ≤ ν g := fun g hg => le_weightedGaussNorm_of_mem hwR h0 hk hr0 hr1 hg
  have hπR : pullback F.X F.π R ⊆ R := (L.idls.at_pt hWo hπW.1 hRW).1
  have hwRW : w.R ∈ W := ((hiff w.R).2 ⟨hw.1, hw.2.1⟩).1
  have h1w : (1 : K) ∈ pullback F.X F.π w.R := ((hiff w.R).2 ⟨hw.1, hw.2.1⟩).2
  have hexp : ∃ p ∈ pullback F.X F.π R, w.v p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : pullback F.X F.π R ⊆ nonunitsIn w.R := fun p hp =>
      ⟨hwR.1 (hπR hp), (w.supp p (hwR.1 (hπR hp))).1 (hcon p hp)⟩
    rw [L.idls.gen hWv hπW.1 hRW hwRW hwR.1] at h1w
    have h1n : (1 : K) ∈ span w.R (nonunitsIn w.R) := Submodule.span_mono hsub h1w
    rw [L.base.nonU_add (L.valuation_point.loc w)] at h1n
    exact h1n.2 ⟨w.R.one_mem, one_ne_zero, by simp [w.R.one_mem]⟩
  obtain ⟨p, hpπ, hpv⟩ := hexp
  have hpR : p ∈ R := hπR hpπ
  have hηp : IsUnitIn η.R p := by
    have hpη : p ∈ η.R := hRη hpR
    by_contra hn
    have h0' := (η.supp p hpη).2 hn
    rw [hηv p hpR] at h0'
    exact hpv (le_antisymm (h0' ▸ hνge p hpR) (w.nonneg p))
  have h1η : (1 : K) ∈ pullback F.X F.π η.R := by
    rw [L.idls.gen hWv hπW.1 hRW hηW hRη]
    have hp' : p ∈ span η.R (pullback F.X F.π R) := Submodule.subset_span hpπ
    have h2 := (Submodule.span η.R (pullback F.X F.π R)).smul_mem ⟨p⁻¹, hηp.2.2⟩ hp'
    rw [Subalgebra.smul_def] at h2
    rw [smul_eq_mul, inv_mul_cancel₀ hηp.2.1] at h2
    exact h2
  obtain ⟨R₀, hR₀X, hdom₀⟩ := hMod.1 ξ hξW
  have hηtube : η ∈ F.tube F.X := ⟨((hiff η.R).1 ⟨hηW, h1η⟩).1, ((hiff η.R).1 ⟨hηW, h1η⟩).2, R₀, hR₀X,
    Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm.hasCenter_of_dominates hηξ hdom₀⟩
  have hCnη : IsCenterOnModel F s η ξ := ⟨hξW, hηξ⟩
  have hξeq : r < 1 → ξ = R := by
    intro hlt
    have hkey : ∀ f ∈ R, ν f = 1 → w.v f = 1 := by
      intro f hf h1
      obtain ⟨d₀, hd₀⟩ := exists_weightedGaussNorm_eq_coeff_mul_pow hSNw (hk f hf) hr0 hlt
      by_cases hd : d₀ = 0
      · subst hd
        rw [← h1]
        show w.v f = weightedGaussNorm w.v r (τ f)
        rw [hd₀, coeff_zero_eq_constantCoeff_apply, h0 f, map_zero, pow_zero, mul_one]
      · exfalso
        have hdeg : 1 ≤ d₀.degree :=
          Nat.one_le_iff_ne_zero.2 (fun h => hd ((Finsupp.degree_eq_zero_iff d₀).1 h))
        have hle : ν f ≤ r := by
          show weightedGaussNorm w.v r (τ f) ≤ r
          rw [hd₀]
          exact (coeff_mul_pow_le_pow hSNw (hk f hf) hr0 d₀).trans (by simpa using pow_le_pow_of_le_one hr0 hlt.le hdeg)
        linarith
    have hdom : Dominates ξ R := by
      refine ⟨hRξ, fun f hf => ⟨hRξ hf.1, fun hu => ?_⟩⟩
      have h1 := hkey f hf.1 ((hU f hf.1).1 hu)
      have h2 := ((hwR.2 f hf.1).2).2 hf.2
      linarith
    exact (L.var.dom_eq hWv hRW hξW (L.valuation_point.cen_loc hηξ) hdom ⟨le_rfl, subset_rfl⟩).symm
  have hSNη : IsBoundedMulSeminorm ξ η.v := FC.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hηξ
  have hsg : ∀ f ∈ R, ∀ r', 0 ≤ r' → r' ≤ 1 → weightedGaussNorm η.v r' (τ f) = weightedGaussNorm w.v (max r r') (τ f) := by
    intro f hf r' hr0' hr1'
    rw [← weightedGaussNorm_weightedGaussNorm_eq_max hwR h0 hk isMultiplicativeDirection hgrp hr0 hr1 hr0' hr1' hf]
    unfold weightedGaussNorm; congr 1; funext d; rw [hηv _ (hk f hf d)]; rfl
  refine ⟨η, hηtube, ξ, hCnη, hRξ, hξgood, hξeq, ?_, fun J hJ => ?_⟩
  · intro m hm
    have hmR : m ∈ R := hm.1
    rw [hηv m hmR]
    refine le_antisymm ?_ (hνge m hmR)
    show weightedGaussNorm w.v r (τ m) ≤ w.v m
    have hcm := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.UnitsWithCoefficients.hasCoeffsIn_span_of_mem_monomials FC.seriesExpansion_exists L.monoUnit hRpt c τ h0 hτ hk hm
    apply weightedGaussNorm_le_of_forall_le; intro d
    have hspan := (FC.gauss.span_le hSNw (Set.singleton_subset_iff.2 hmR) (w.nonneg m)
      (fun x hx => by rw [Set.mem_singleton_iff.1 hx])).1 _ (hcm d)
    calc w.v (coeff d (τ m)) * r ^ d.degree ≤ w.v m * 1 :=
          mul_le_mul hspan (pow_le_one₀ hr0 hr1) (pow_nonneg hr0 _) (w.nonneg m)
      _ = w.v m := mul_one _
  have hJW : F.IsAdmissibleIdeal W (pullback F.X J) := L.model.pullbackIdealQuasiCoherent K j F W W J hWm hWo hJ
  obtain ⟨hJR, -, T0, hT0f, ⟨g0, hg0T, -⟩, hT0⟩ := L.idls.at_pt hWo hJW.1 hRW
  have hJξ : pullback F.X J ξ = span ξ (pullback F.X J R) := L.idls.gen hWv hJW.1 hRW hξW hRξ
  have hT0R : T0 ⊆ pullback F.X J R := fun x hx => by rw [hT0]; exact Submodule.subset_span hx
  have hTay := fun ρ (hρ0 : (0 : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1) => (T K j F s J hs hJ w hw R hCn c τ h0 hτ).2 ρ hρ0 hρ1
  have hnorm : idealNorm F.X J η = supNormOnBall F s J r w := by
    rw [← L.valuation_point.norm_pull F.var hWv hMod.1 hJ.1 ⟨ξ, hξW, hηξ⟩]
    have hξT : pullback F.X J ξ = span ξ T0 := by rw [hJξ, hT0, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FormalGroupLawGaussNorm.span_span_of_le hRξ]
    obtain ⟨⟨g, hgT, hg⟩, hle⟩ := L.valuation_point.norm hWv hξW hηξ hT0f ⟨g0, hg0T⟩
      (fun x hx => hRξ (hJR (hT0R hx))) hξT
    apply le_antisymm
    · rw [hg, hηv g (hJR (hT0R hgT))]
      exact weightedGaussNorm_le_of_forall_le ((hTay r hr0 hr1).1 g (hT0R hgT))
    · obtain ⟨f0, hf0, d0, hd0⟩ := (hTay r hr0 hr1).2
      rw [← hd0]
      calc w.v (coeff d0 (τ f0)) * r ^ d0.degree ≤ ν f0 := coeff_mul_pow_le_weightedGaussNorm hSNw (hk f0 (hJR hf0)) hr0 hr1 d0
        _ = η.v f0 := (hηv f0 (hJR hf0)).symm
        _ ≤ _ := hle f0 (by rw [hJξ]; exact Submodule.subset_span hf0)
  refine ⟨hnorm, fun r' hr0' hr1' => ?_⟩
  have hm0 : 0 ≤ max r r' := le_max_of_le_left hr0
  have hm1 : max r r' ≤ 1 := max_le hr1 hr1'
  rcases hr1.lt_or_eq with hlt | heq
  · have hCnηR : IsCenterOnModel F s η R := hξeq hlt ▸ hCnη
    have hTayη := fun ρ (hρ0 : (0 : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1) =>
      (T K j F s J hs hJ η hηtube R hCnηR c τ h0 hτ).2 ρ hρ0 hρ1
    apply le_antisymm
    · obtain ⟨f0, hf0, d0, hd0⟩ := (hTayη r' hr0' hr1').2
      rw [← hd0]
      calc η.v (coeff d0 (τ f0)) * r' ^ d0.degree ≤ weightedGaussNorm η.v r' (τ f0) :=
            coeff_mul_pow_le_weightedGaussNorm (FC.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hCnηR.2) (hk f0 (hJR hf0)) hr0' hr1' d0
        _ = weightedGaussNorm w.v (max r r') (τ f0) := hsg f0 (hJR hf0) r' hr0' hr1'
        _ ≤ _ := weightedGaussNorm_le_of_forall_le ((hTay _ hm0 hm1).1 f0 hf0)
    · obtain ⟨f0, hf0, d0, hd0⟩ := (hTay _ hm0 hm1).2
      rw [← hd0]
      calc w.v (coeff d0 (τ f0)) * (max r r') ^ d0.degree ≤ weightedGaussNorm w.v (max r r') (τ f0) :=
            coeff_mul_pow_le_weightedGaussNorm hSNw (hk f0 (hJR hf0)) hm0 hm1 d0
        _ = weightedGaussNorm η.v r' (τ f0) := (hsg f0 (hJR hf0) r' hr0' hr1').symm
        _ ≤ _ := weightedGaussNorm_le_of_forall_le ((hTayη r' hr0' hr1').1 f0 hf0)
  · have hGdη : HasLogCoordinatesAtCenter F s η := ⟨ξ, hCnη, hξgood⟩
    obtain ⟨-, -, -, -, -, hB0, -, hmono, -⟩ := (D K j F s J hs hJ η hηtube).2 hGdη
    rw [heq, max_eq_left hr1']
    obtain ⟨S, hSf, hSA, -, hSgen⟩ := hπW.1 A hA hAW
    obtain ⟨s₀, hs₀A, hs₀U, a₀, hlog⟩ := L.goodChart K _ A R hA hRA ⟨S, hSf, hSA, hSgen⟩ c
    have haway := L.base.away_chart hA hs₀A hs₀U.2.1
    have hRaway : R ∈ spec (away A s₀) := by rw [haway.2]; exact ⟨hRA, hs₀U⟩
    have hξaway := L.base.trans hRaway hξR
    have hξpt : IsPoint ξ := ⟨away A s₀, haway.1, hξaway⟩
    obtain ⟨c', -, -, -, -, -, -, -, hrep⟩ := L.chartGood K _ (away A s₀) c.r c.c c.d c.e c.monoid c.y c.W a₀ hlog ξ hξaway
    obtain ⟨τ', h0', hτ', hk''⟩ := (L.taylorPt K _ ξ hξpt c').1 1
    have hk2 : MapsCoeffsInto τ' (ξ : Set K) := hk'' ξ.one_mem
    obtain ⟨cc, hccR, hcc⟩ := hrep τ τ' ⟨h0, hτ.1, hτ.2.1, hτ.2.2⟩ ⟨h0', hτ'.1, hτ'.2.1, hτ'.2.2⟩
    have hz : HasCoeffsIn (ξ : Set K) (0 : MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K) := fun d => by
      rw [map_zero]; exact ξ.zero_mem
    obtain ⟨cc', hcc'R, hcc'⟩ := (L.reparam K ξ η hηξ cc 0 hccR.1 hz).2.2 hccR
    have hkξ : MapsCoeffsInto τ (ξ : Set K) := FC.keep.kloc τ h0 hk (L.base.spec_iff.1 hξR).2
    have hτ'eq : ∀ f ∈ ξ, τ' f = subst cc' (τ f) := by
      intro f hf; rw [hcc f]; exact (hcc' _ (hk2 f hf)).symm
    have hJξsub : pullback F.X J ξ ⊆ ξ := (L.idls.at_pt hWo hJW.1 hξW).1
    obtain ⟨f₁, hf₁, d₁, hd₁⟩ := (T K j F s J hs hJ w hw R hCn c τ h0 hτ).2 1 zero_le_one le_rfl |>.2
    have hBnn : 0 ≤ supNormOnBall F s J 1 w := by rw [← hd₁]; exact coeff_mul_pow_nonneg hSNw zero_le_one _ _
    have hgen : ∀ g ∈ pullback F.X J R, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm η.v (τ g) ≤ supNormOnBall F s J 1 w := by
      intro g hg
      have e1 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm η.v (τ g) = weightedGaussNorm w.v (max r 1) (τ g) := by
        rw [← hsg g (hJR hg) 1 zero_le_one le_rfl]; exact (weightedGaussNorm_one _).symm
      rw [e1, heq, max_self]
      exact weightedGaussNorm_le_of_forall_le ((hTay 1 zero_le_one le_rfl).1 g hg)
    have hSNg := FC.gauss.gaussNorm_comp_isBoundedMulSeminorm τ (Or.inl hξpt) hlev hSNη hkξ
    have hall : ∀ f ∈ pullback F.X J ξ, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm η.v (τ f) ≤ supNormOnBall F s J 1 w := by
      rw [hJξ]
      exact (FC.gauss.span_le hSNg (fun x hx => hRξ (hJR hx)) hBnn hgen).1
    have hup : supNormOnBall F s J 1 η ≤ supNormOnBall F s J 1 w := by
      obtain ⟨f₂, hf₂, d₂, hd₂⟩ := (T K j F s J hs hJ η hηtube ξ hCnη c' τ' h0' hτ').2 1 zero_le_one le_rfl |>.2
      rw [← hd₂, one_pow, mul_one]
      have hf₂ξ := hJξsub hf₂
      calc η.v (coeff d₂ (τ' f₂)) ≤ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm η.v (τ' f₂) := (FC.gauss.le_gaussNorm hSNη (hk2 f₂ hf₂ξ)).1 d₂
        _ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (subst cc' (τ f₂)) := by rw [hτ'eq f₂ hf₂ξ]; rfl
        _ ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (τ f₂) := (L.reparam K ξ η hηξ cc' (τ f₂) hcc'R.1 (hkξ f₂ hf₂ξ)).1
        _ = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.gaussNorm η.v (τ f₂) := rfl
        _ ≤ _ := hall f₂ hf₂
    apply le_antisymm
    · exact (hmono r' 1 hr0' hr1' le_rfl).trans hup
    · calc supNormOnBall F s J 1 w = idealNorm F.X J η := by rw [hnorm, heq]
        _ = supNormOnBall F s J 0 η := hB0.symm
        _ ≤ supNormOnBall F s J r' η := hmono 0 r' le_rfl hr0' hr1'

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
