import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.MonomialPullbackConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.MinimalDivisorIndex
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback

theorem invertibleMonomialPullbackIsMonomial {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] :
    InvertibleMonomialPullbackIsMonomial Vp Λ kb := by
  intro _ red mt t KV _ _ _ j F eqv V Tv r₀ FV TD hExistsWittBase _ _ hwin hX hG hπ hp hprime aa hinv
  classical
  obtain ⟨_, _, _, _, _, hBaseProps⟩ := hExistsWittBase
  have : IsNoetherianRing Λ := hBaseProps.noeth
  have hb : ChartAxioms Λ := chartAxioms_of_isNoetherianRing Λ
  have hg : GradingProperties Λ := gradingProperties_of_chartAxioms Λ hb
  have hv : VarietyProperties Λ := varietyProperties_of_gradingProperties Λ hb hg
  have hi : IdealSheafProperties Λ := idealSheafProperties_of_varietyProperties hb hg hv
  have : FaithfulSMul Λ TD.Kh := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have e : algebraMap Λ TD.Kh = TD.ι.toRingHom.comp (algebraMap Λ KV) := by
      ext c; simp
    rw [e]
    exact TD.ι.toRingHom.injective.comp (FaithfulSMul.algebraMap_injective Λ KV)
  obtain ⟨-, -, -, -, -, hα1, hpiX, -, hpiPull, -, -, hAA, -, hTX, -⟩ := TD.clauses
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVW⟩, -, -, -, -, -, -, -⟩ := hwin
  obtain ⟨haaI, -, hgen⟩ := hinv
  have hsepV : ∀ R₁ ∈ V, ∀ R₂ ∈ V, ∀ O : Subalgebra Λ KV, (∀ x : KV, x ∈ O ∨ x⁻¹ ∈ O) →
      Dominates O R₁ → Dominates O R₂ → R₁ = R₂ :=
    fun R₁ h₁ R₂ h₂ => eq_of_dominates_of_mem_normalizedBlowup hb hv hi F.var hJ.1 R₁ (hVW.1 h₁) R₂ (hVW.1 h₂)
  have : IsNoetherianRing TD.AA := (hb.chart hAA).1
  by_cases hne : ∃ R, R ∈ TD.T.F.X
  swap
  · exact ⟨0, fun R hR => absurd ⟨R, hR⟩ hne⟩
  obtain ⟨R1, hR1⟩ := hne
  have hXα : (∏ i, TD.coord i ^ TD.α i) ≠ 0 := by
    intro h0
    have hsub : spec TD.AA ⊆ TD.T.F.X := by rw [hTX]
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := TD.T.F.idl TD.AA hAA hsub
    have hR1' : R1 ∈ spec TD.AA := by rw [← hTX]; exact hR1
    have hfπ : f ∈ TD.T.F.π R1 := by rw [hS R1 hR1']; exact Submodule.subset_span hfS
    have hfp : f ∈ pullback TD.T.F.X TD.T.F.π R1 := Submodule.subset_span ⟨R1, hR1, ⟨le_rfl, le_rfl⟩, hfπ⟩
    rw [hpiX R1 hR1, h0] at hfp
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hfp
    exact hf0 (by rw [← ha, smul_zero])
  have hX0 : ∀ i, TD.coord i ≠ 0 := fun i h =>
    hXα (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; exact zero_pow (by have := hα1 i; omega)))
  have hXA : ∀ i, TD.coord i ∈ TD.AA := fun i => (TD.XA i).2
  have hPr : ∀ i, Prime (⟨TD.coord i, hXA i⟩ : TD.AA) := fun i =>
    (Ideal.span_singleton_prime (fun h => hX0 i (congrArg Subtype.val h))).1
      (hprime i _ (TD.XbA i) rfl rfl).1
  have hPrI : ∀ e, (Ideal.span {(⟨TD.coord e, hXA e⟩ : TD.AA)}).IsPrime := fun e =>
    (Ideal.span_singleton_prime (hPr e).ne_zero).2 (hPr e)
  let Re : Fin TD.r → Subalgebra Λ TD.Kh := fun e => localizationAt TD.AA (Ideal.span {(⟨TD.coord e, hXA e⟩ : TD.AA)})
  have hRval : ∀ e (z : TD.Kh), z ∈ Re e ∨ z⁻¹ ∈ Re e := fun e => mem_localizationAt_span_or_inv_mem hAA.2.1 (hPr e)
  have hOval : ∀ e (x : KV), x ∈ (Re e).comap TD.ι ∨ x⁻¹ ∈ (Re e).comap TD.ι := by
    intro e x
    rcases hRval e (TD.ι x) with h | h
    · exact Or.inl h
    · right
      show TD.ι x⁻¹ ∈ Re e
      rw [map_inv₀]; exact h
  let Pe : Fin TD.r → ℕ → Prop := fun e n => ∃ R₁ ∈ V, ∃ (m₁ : KV) (w : TD.Kh), (∀ x ∈ R₁, TD.ι x ∈ Re e) ∧
    aa R₁ = spanIn R₁ {m₁} ∧ m₁ ≠ 0 ∧ IsUnitIn (Re e) w ∧ TD.ι m₁ = TD.coord e ^ n * w
  obtain ⟨b, hbdef⟩ : ∃ b : Fin TD.r → ℕ, b = fun e => if IsMinimalDivisorIndex TD.AA TD.coord hXA e then
      (if h : ∃ n, Pe e n then Nat.find h else 0) else 0 := ⟨_, rfl⟩
  refine ⟨b, ?_⟩
  intro R hR R₀ hR₀ hup hnon m hm
  have hR₀V : R₀ ∈ V := hX ▸ hR₀
  obtain ⟨m', hm'M, hm'⟩ := hgen R₀ hR₀V
  obtain ⟨hm'R, hm'0, hm'rad⟩ := hm'M
  have hspan : spanIn R₀ {m} = spanIn R₀ {m'} := hm.symm.trans hm'
  have i1 : m ∈ Submodule.span R₀ ({m'} : Set KV) := by
    show m ∈ spanIn R₀ {m'}
    rw [← hspan]; exact Submodule.subset_span (Set.mem_singleton _)
  have i2 : m' ∈ Submodule.span R₀ ({m} : Set KV) := by
    show m' ∈ spanIn R₀ {m}
    rw [hspan]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 i1
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1 i2
  have hm0 : m ≠ 0 := by intro h0; apply hm'0; rw [← hc₂, h0, smul_zero]
  have hmR : m ∈ R₀ := by rw [← hc₁]; exact mul_mem c₁.2 hm'R
  have hιmR : TD.ι m ∈ R := hup m hmR
  have hP0 : pullback FV.X FV.π R₀ = pullback F.X F.π R₀ := by
    rw [hπ, hX]; exact Domination.pullback_pullback_of_mem F.X V F.π hR₀V
  have hT : ∀ g ∈ (TD.ι '' pullback FV.X FV.π R₀), g ∈ R ∧ ∃ n : ℕ, ∃ c ∈ R, g ^ n = c * TD.ι m := by
    rintro _ ⟨f, hf, rfl⟩
    rw [hP0] at hf
    obtain ⟨hfR, n, hn⟩ := hm'rad hf
    have hn' : f ^ n ∈ Submodule.span R₀ ({m'} : Set KV) := hn
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hn'
    refine ⟨hup f hfR, n, TD.ι ((d : KV) * c₂), hup _ (mul_mem d.2 c₂.2), ?_⟩
    rw [← map_pow, ← hd, ← hc₂]
    show TD.ι ((d : KV) * ((c₂ : KV) * m)) = TD.ι ((d : KV) * c₂) * TD.ι m
    rw [← map_mul, mul_assoc]
  have hXαm : (∏ i, TD.coord i ^ TD.α i) ∈ spanIn R (TD.ι '' pullback FV.X FV.π R₀) := by
    rw [← hpiPull R hR R₀ hR₀ hup hnon, hpiX R hR]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨N, c, hcR, hN⟩ := exists_pow_eq_mul_of_mem_spanIn hιmR hT _ hXαm
  have hRspec : R ∈ spec TD.AA := by rw [← hTX]; exact hR
  obtain ⟨u, c', hu, hfac⟩ := exists_isUnitIn_mul_monomial_of_pow_eq_mul hPr hRspec TD.α hιmR hcR hN
  have hAR : TD.AA ≤ R := by obtain ⟨P, -, hRP⟩ := hRspec; rw [hRP]; exact AdjoinInverseChart.le_localizationAt _ _
  obtain ⟨U, C, hU, hfacC, hCrep⟩ := exists_monomial_of_isMinimalDivisorIndex hPr hAR c' hu hfac
  have key : ∀ e, C e = b e ∨ IsUnitIn R (TD.coord e) := by
    intro e
    by_cases hrep : IsMinimalDivisorIndex TD.AA TD.coord hXA e
    swap
    · left; rw [hCrep e hrep, hbdef]; simp only [if_neg hrep]
    by_cases hN : TD.coord e ∈ nonUnitsIn R
    swap
    · right
      by_contra h
      exact hN ⟨hAR (hXA e), h⟩
    left
    obtain ⟨P, hP, hRP⟩ := hRspec
    have hxP : (⟨TD.coord e, hXA e⟩ : TD.AA) ∈ P := by
      by_contra hc
      apply hN.2
      rw [hRP]; exact AdjoinInverseChart.isUnitIn_localizationAt_of_not_mem hc
    have hRRe : R ≤ Re e := by rw [hRP]; exact localizationAt_anti ((Ideal.span_singleton_le_iff_mem _).2 hxP)
    have hoth : ∀ e' ∈ Finset.univ.erase e, IsUnitIn (Re e) (TD.coord e' ^ C e') := by
      intro e' he'
      have hne : e' ≠ e := Finset.ne_of_mem_erase he'
      by_cases hC0 : C e' = 0
      · rw [hC0, pow_zero]; exact isUnitIn_one _
      · have hrep' : IsMinimalDivisorIndex TD.AA TD.coord hXA e' := by by_contra h; exact hC0 (hCrep e' h)
        have hnd : ¬ CoordDvd TD.AA TD.coord hXA e e' := not_coordDvd_of_isMinimalDivisorIndex_of_ne hPr hrep hrep' (Ne.symm hne)
        have hni : (⟨TD.coord e', hXA e'⟩ : TD.AA) ∉ Ideal.span {(⟨TD.coord e, hXA e⟩ : TD.AA)} := by
          rw [Ideal.mem_span_singleton]; exact hnd
        exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_pow (AdjoinInverseChart.isUnitIn_localizationAt_of_not_mem hni) _
    have hU' : IsUnitIn (Re e) (U * ∏ e' ∈ Finset.univ.erase e, TD.coord e' ^ C e') :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mul (isUnitIn_mono hRRe hU) (isUnitIn_prod _ _ hoth)
    have hιm : TD.ι m = TD.coord e ^ C e * (U * ∏ e' ∈ Finset.univ.erase e, TD.coord e' ^ C e') := by
      rw [hfacC, ← Finset.mul_prod_erase Finset.univ (fun e' => TD.coord e' ^ C e') (Finset.mem_univ e)]; ring
    have hle0 : ∀ x ∈ R₀, TD.ι x ∈ Re e := fun x hx => hRRe (hup x hx)
    have hex : ∃ n, Pe e n := ⟨C e, R₀, hR₀V, m, _, hle0, hm, hm0, hU', hιm⟩
    have hbe : b e = Nat.find hex := by rw [hbdef]; simp only [if_pos hrep, dif_pos hex]
    obtain ⟨R₂, hR₂V, m₂, w₂, hle2, hm₂, hm₂0, hw₂, hι2⟩ := Nat.find_spec hex
    have hcmp := isUnitIn_div_of_spanIn_eq_of_dominates hb hsepV hVW.2 haaI (hOval e) hR₀V hR₂V (fun x hx => hle0 x hx) (fun x hx => hle2 x hx)
      hm hm₂ hm0 hm₂0
    have hz : IsUnitIn (Re e) (TD.ι (m / m₂)) :=
      ⟨hcmp.1, (map_ne_zero TD.ι).2 hcmp.2.1, by rw [← map_inv₀]; exact hcmp.2.2⟩
    have hι20 : TD.ι m₂ ≠ 0 := (map_ne_zero TD.ι).2 hm₂0
    have heq : TD.coord e ^ C e * (U * ∏ e' ∈ Finset.univ.erase e, TD.coord e' ^ C e') =
        TD.coord e ^ Nat.find hex * (TD.ι (m / m₂) * w₂) := by
      rw [← hιm, map_div₀]
      rw [show TD.coord e ^ Nat.find hex * (TD.ι m / TD.ι m₂ * w₂) = TD.ι m / TD.ι m₂ * (TD.coord e ^ Nat.find hex * w₂) by
        ring, ← hι2, div_mul_cancel₀ _ hι20]
    have hXNon : TD.coord e ∈ nonUnitsIn (Re e) :=
      ⟨AdjoinInverseChart.le_localizationAt _ _ (hXA e), fun h => (isUnitIn_localizationAt_iff (hPrI e) _).1 h (Ideal.mem_span_singleton_self _)⟩
    rw [hbe]
    exact eq_of_pow_mul_eq_pow_mul hXNon (hX0 e) hU' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mul hz hw₂) heq
  have hvu : ∀ e, IsUnitIn R (TD.coord e ^ C e * (TD.coord e ^ b e)⁻¹) := by
    intro e
    rcases key e with h | h
    · rw [h, mul_inv_cancel₀ (pow_ne_zero _ (hX0 e))]; exact isUnitIn_one _
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_pow h _) (isUnitIn_inv (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_pow h _))
  refine ⟨U * ∏ e, (TD.coord e ^ C e * (TD.coord e ^ b e)⁻¹), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isUnitIn_mul hU (isUnitIn_prod _ _ fun e _ => hvu e), ?_⟩
  rw [hfacC, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (hX0 e)), mul_one]

theorem invertibleMonomialPullbackIsMonomial_of_perfectRing {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] :
    InvertibleMonomialPullbackIsMonomial Vp Λ kb := invertibleMonomialPullbackIsMonomial Vp Λ kb

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
