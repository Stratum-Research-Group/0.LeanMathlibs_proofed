import Desingularization.FunctorialResolution.AffineChartStalk
import Desingularization.FunctorialResolution.BlowupTowerSchemes.IntegralClosureFiniteness
import Desingularization.FunctorialResolution.ColonIdealSheaves.PrincipalColonFactorization
import Desingularization.FunctorialResolution.Composition.EffectiveCartierUnderComposition
import Desingularization.FunctorialResolution.CoverComparison
import Desingularization.FunctorialResolution.EffectiveCartierFromStalks
import Desingularization.FunctorialResolution.FactorizationOfNormalizedBlowups
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.FunctorialResolution.LocalBlowupTower.EffectiveCartierSupport
import Desingularization.FunctorialResolution.LocalBlowupTower.PrincipalCharts
import Desingularization.FunctorialResolution.LocalBlowupTower.SpecStalkPullback
import Desingularization.FunctorialResolution.LocalBlowupTower.Specialization
import Desingularization.FunctorialResolution.LocallyCanonicalTower
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.OpennessOfRegularLocus.FiniteTypeAlgebras
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.CompositionAndGluingConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.TruncatedCounts
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.FirstStage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.first_stage_of_gluing (hG : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ChartTowerGluingExists.{u}) (hCo : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.NormalizedBlowupsCompose.{u}) (hCan : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.PushforwardIdealInvariant.{u}) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.FirstStageExists.{u} := by
  intro k _ _ p _ _ s j R W hW _ w 𝔞 n mc gens par col NC hc
  haveI : IsAffine W.variety.X := hW
  obtain ⟨hgen, hnorm, hn, hmc0, -, hsh1, hsh2, hgens, hstep0, h𝔟S, ⟨N, h𝔟N, hicl⟩, h𝔞X, ⟨eS, heS⟩, hov, -, -,
    hlast, -⟩ := id hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  haveI := W.variety.reduced
  haveI := W.variety.lft
  letI : Algebra k Γ(W.variety.X, ⊤) :=
    ((W.variety.s.appLE ⊤ ⊤ (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
  haveI : Algebra.FiniteType k Γ(W.variety.X, ⊤) :=
    RingHom.finiteType_algebraMap.mp (_root_.Desingularization.FunctorialResolution.OpennessOfRegularLocus.finiteType_sections_of_locallyOfFiniteType W.variety.s (isAffineOpen_top W.variety.X))
  set 𝔟 : Ideal Γ(W.variety.X, ⊤) := Ideal.span {a | algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a ∈ gens 0 0} with h𝔟def
  have h𝔟S' : 𝔟 ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W := h𝔟S
  have h𝔟N' : 𝔟 ≤ 𝔞 ^ N := h𝔟N
  obtain ⟨X, πs, nn, e, q, hG1, hGc, hGs⟩ := hG k Γ(W.variety.X, ⊤) (m + 1) mc gens par (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (fun _ => rfl)
    (fun _ _ => rfl) hn hmc0 hsh1 hsh2 hgens hstep0 hov
  have hGl : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsGluedChartTower (m + 1) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount (m + 1) mc) gens par (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) X πs nn e q := ⟨hG1, hGc, hGs⟩
  obtain ⟨hne, hg00⟩ := hgens 0 hn 0 (by rw [hmc0]; exact Nat.one_pos)
  obtain ⟨g0, hg0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨c0, hc0g⟩ := hstep0 g0 hg0
  have hc0g' : algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) c0 = g0 := hc0g
  have hc0𝔟 : c0 ∈ 𝔟 := Ideal.subset_span (show algebraMap _ _ c0 ∈ gens 0 0 by rw [hc0g']; exact hg0)
  have hc0nzd : c0 ∈ nonZeroDivisors Γ(W.variety.X, ⊤) := by
    have h' : algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) c0 ∈ nonZeroDivisors _ := by
      rw [hc0g']; exact (hg00 g0 hg0).2
    refine mem_nonZeroDivisors_iff_right.2 fun x hx =>
      IsFractionRing.injective Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) ?_
    rw [map_zero]
    exact mem_nonZeroDivisors_iff_right.1 h' _ (by rw [← map_mul, hx, map_zero])
  obtain ⟨Nj, ν, hνfin, hNjn, hU, hμ⟩ := id hnorm
  obtain ⟨U, hUd, hUi, hUp⟩ := hU
  haveI : IsNoetherian W.variety.X := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  haveI : IsProper ((R.tower W).p j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R W j
  haveI : IsLocallyNoetherian ((R.tower W).Y j) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isLocallyNoetherian_stage R W j
  haveI := hνfin
  haveI : IsLocallyNoetherian Nj := LocallyOfFiniteType.isLocallyNoetherian ν
  haveI : CompactSpace Nj := QuasiCompact.compactSpace_of_compactSpace (ν ≫ (R.tower W).p j)
  haveI : IsNoetherian Nj := {}
  haveI : IsReduced Nj := _root_.Desingularization.FunctorialResolution.IntegralClosurePowers.isReduced_of_isNormalScheme hNjn
  have hZcn : IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {c0})).support : Set W.variety.X) :=
    _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isNowhereDense_support_of_isEffectiveCartier (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.isEffectiveCartier_span_nonZeroDivisor W.variety.X _ hc0nzd)
  have hZcc := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {c0})).support.isClosed
  obtain ⟨Rg, -, -, hRg⟩ := R.tower_admissible W
  obtain ⟨-, -, -, -, -, hRd, hRi, -⟩ := hRg j
  have hZY := _root_.Desingularization.FunctorialResolution.NormalizedTower.isNowhereDense_preimage_of_isIso_restrict _ Rg hRd hZcc hZcn
  have hZN := _root_.Desingularization.FunctorialResolution.NormalizedTower.isNowhereDense_preimage_of_isIso_restrict ν U hUp (hZcc.preimage ((R.tower W).p j).continuous) hZY
  have hndNj : ∀ I : Ideal Γ(W.variety.X, ⊤), c0 ∈ I →
      IsNowhereDense (((Scheme.IdealSheafData.ofIdealTop I).comap (ν ≫ (R.tower W).p j)).support : Set Nj) := by
    intro I hI
    refine hZN.mono fun y hy => ?_
    rw [SetLike.mem_coe, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap, Scheme.Hom.comp_apply] at hy
    exact _root_.Desingularization.FunctorialResolution.LocalBlowupTower.support_ofIdeal_top_antitone ((Ideal.span_singleton_le_iff_mem _).2 hI) hy
  have h𝔟nd : IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop 𝔟).support : Set W.variety.X) :=
    hZcn.mono fun y hy => _root_.Desingularization.FunctorialResolution.LocalBlowupTower.support_ofIdeal_top_antitone ((Ideal.span_singleton_le_iff_mem _).2 hc0𝔟) hy
  have hπ₁' : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (q 1 ≫ W.variety.X.isoSpec.inv) (Scheme.IdealSheafData.ofIdealTop 𝔟) := by
    have h1 := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isNormalizedBlowup_comp_iso hG1 W.variety.X.isoSpec.symm
    have h2 := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.spec_ideal_comap_isoSpec W.variety.X 𝔟
    rw [Iso.symm_hom, Iso.symm_inv] at h1
    rw [← h2]
    exact h1
  haveI : IsProper (q 1 ≫ W.variety.X.isoSpec.inv) := _root_.Desingularization.FunctorialResolution.NormalizedBlowupComposition.isProper_of_isNormalizedBlowup hπ₁'
  haveI : LocallyOfFiniteType (q 1 ≫ W.variety.X.isoSpec.inv) := IsProper.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (X 1) := LocallyOfFiniteType.isLocallyNoetherian (q 1 ≫ W.variety.X.isoSpec.inv)
  obtain ⟨hc1o, hc1c, hc1π⟩ := hGc 1 Nat.one_pos (by omega)
  have he₁F : ∀ i (hi : i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount (m + 1) mc 1), e 1 i hi ≫ q 1 ≫ W.variety.X.isoSpec.inv =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) 1 i))) ≫ W.variety.X.isoSpec.inv := fun i hi => by
    rw [← Category.assoc, hc1π i hi]
  have hEC𝔞 : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (q 1 ≫ W.variety.X.isoSpec.inv)) := by
    refine _root_.Desingularization.FunctorialResolution.LocalBlowupTower.isEffectiveCartier_comap_of_stalkwise_principal _root_.Desingularization.FunctorialResolution.isEffectiveCartier_of_stalks _ 𝔞 fun x => ?_
    obtain ⟨i, hi, hxi⟩ := hc1c x
    obtain ⟨Q, hQ⟩ : ∃ Q : Spec (CommRingCat.of ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) 1 i)), (e 1 i hi) Q = x := hxi
    subst hQ
    haveI := hc1o i hi
    have h2 := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.exists_stalk_equiv_of_chart _root_.Desingularization.FunctorialResolution.affineChart_stalk (X := X 1) (Y := W.variety.X) (T := CommRingCat.of ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) 1 i)) (e 1 i hi)
      (q 1 ≫ W.variety.X.isoSpec.inv) (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) 1 i))) (he₁F i hi) Q
    refine Exists.elim h2 (fun ψ hψ => ?_)
    refine Exists.elim (h𝔞X i (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_of_lt_truncatedCount hi)) (fun t ht => ?_)
    have htX : t ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) 1 i := ht.1
    have hI := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.ideal_map_eq_of_span ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) 1 i) 𝔞 {t} (Set.singleton_subset_iff.2 htX) ht.2.2
    have hpre : ((↑) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) 1 i → FractionRing Γ(W.variety.X, ⊤)) ⁻¹' {t} = {⟨t, htX⟩} := by
      ext y; simp [Subtype.ext_iff]
    rw [hpre] at hI
    exact _root_.Desingularization.FunctorialResolution.LocalBlowupTower.principal_of_chart (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) 1 i))) Q _ ψ hψ 𝔞
      (_root_.Desingularization.FunctorialResolution.BlowupTowerSchemes.mem_nonZeroDivisors_subalgebra ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) 1 i) (x := ⟨t, htX⟩) ht.2.1) hI
  obtain ⟨ρ₁, hρ₁, hρ₁nbl⟩ := _root_.Desingularization.FunctorialResolution.normalizedBlowup_factor W.variety.X Nj (X 1) (ν ≫ (R.tower W).p j) (q 1 ≫ W.variety.X.isoSpec.inv)
    (Scheme.IdealSheafData.ofIdealTop 𝔞) (Scheme.IdealSheafData.ofIdealTop 𝔟) hμ hπ₁' h𝔟nd hEC𝔞
  obtain ⟨KK, -, hfac, hKKs⟩ := _root_.Desingularization.FunctorialResolution.principal_colon_factorization Nj W.variety.X (ν ≫ (R.tower W).p j) 𝔞 𝔟 N inferInstance hNjn
    (_root_.Desingularization.FunctorialResolution.Composition.isEffectiveCartier_comap_of_isNormalizedBlowup hμ) (fun x hx => _root_.Desingularization.FunctorialResolution.LocalBlowupTower.mem_integralClosure_of_mem (h𝔟N' hx))
  rw [_root_.Desingularization.FunctorialResolution.LocalBlowupTower.ofIdeal_top_pow, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow] at hfac
  have hKKS : (KK.support : Set Nj) ⊆
      ((Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (ν ≫ (R.tower W).p j)).support := by
    intro y hy
    by_contra hno
    refine hKKs y hy (hicl _ fun hle => hno ?_)
    rw [SetLike.mem_coe, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf _ (isAffineOpen_top W.variety.X) trivial,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top]
    exact hle
  have hq : ∀ t, 0 < t → t < m + 1 →
      πs t ≫ (q t ≫ W.variety.X.isoSpec.inv) = q (t + 1) ≫ W.variety.X.isoSpec.inv := fun t h0 ht => by
    rw [← Category.assoc, (hGs t h0 ht).2.1]
  have hrho := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite_comp X πs ρ₁ (ν ≫ (R.tower W).p j) (fun t => q t ≫ W.variety.X.isoSpec.inv) (m + 1) hρ₁ hq
  have hIS : ∀ t, t + 1 < m + 1 →
      ((Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (ν ≫ (R.tower W).p j)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ₁ t) ^ eS ≤
        nn (t + 1) := by
    intro t ht
    obtain ⟨hco, hcc, hcπ⟩ := hGc (t + 1) (Nat.succ_pos t) ht.le
    obtain ⟨-, -, hnnc, -⟩ := hGs (t + 1) (Nat.succ_pos t) ht
    rw [← Scheme.IdealSheafData.comap_comp, hrho t (by omega)]
    refine _root_.Desingularization.FunctorialResolution.cover_le (X (t + 1)) {i // i < _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.truncatedCount (m + 1) mc (t + 1)} (fun i => CommRingCat.of ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (t + 1) i.1))
      (fun i => e (t + 1) i.1 i.2) (fun i => hco i.1 i.2) ?_ _ _ fun i => ?_
    · rw [Set.eq_univ_iff_forall]
      intro x
      obtain ⟨i, hi, hx⟩ := hcc x
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
    · have hF : e (t + 1) i.1 i.2 ≫ q (t + 1) ≫ W.variety.X.isoSpec.inv =
          Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (t + 1) i.1))) ≫ W.variety.X.isoSpec.inv := by
        rw [← Category.assoc, hcπ i.1 i.2]
      rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp, hF, _root_.Desingularization.FunctorialResolution.LocalBlowupTower.comap_spec_isoSpec,
        hnnc i.1 i.2, ← _root_.Desingularization.FunctorialResolution.LocalBlowupTower.spec_ideal_pow, CommRingCat.hom_ofHom, ← Ideal.map_pow]
      exact _root_.Desingularization.FunctorialResolution.LocalBlowupTower.spec_ideal_mono (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.ideal_map_le_of_span ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (t + 1) i.1) _ _
        (fun g hg => ((hgens (t + 1) ht i.1 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_of_lt_truncatedCount i.2)).2 g hg).1)
        (heS (t + 1) ht (Nat.succ_pos t) i.1 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_of_lt_truncatedCount i.2)))
  have h𝔟IS : (Scheme.IdealSheafData.ofIdealTop 𝔟).comap (ν ≫ (R.tower W).p j) ≤
      (Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (ν ≫ (R.tower W).p j) := by
    refine (Scheme.IdealSheafData.map_gc _).monotone_l ?_
    apply Scheme.IdealSheafData.le_of_isAffine
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top, _root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top]
    exact h𝔟S'
  obtain ⟨d, hK2nbl, n', KK₀, hK2eq, hnM, hKK₀s⟩ := hCo Nj
    ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.tower W).p j))
    ((Scheme.IdealSheafData.ofIdealTop 𝔟).comap (ν ≫ (R.tower W).p j))
    ((Scheme.IdealSheafData.ofIdealTop (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)).comap (ν ≫ (R.tower W).p j)) KK N (m + 1) X πs nn ρ₁ eS hNjn
    (_root_.Desingularization.FunctorialResolution.Composition.isEffectiveCartier_comap_of_isNormalizedBlowup hμ) h𝔟IS (hndNj _ hc0𝔟) hfac hKKS hρ₁nbl hn
    (fun t ht => ⟨(hGs (t + 1) (Nat.succ_pos t) ht).1, hIS t ht⟩)
  have hρiso : ρ₁ ≫ ν ≫ (R.tower W).p j ≫ (@Scheme.isoSpec W.variety.X hW).hom = q 1 := by
    have := congrArg (· ≫ W.variety.X.isoSpec.hom) hρ₁
    simpa using this
  obtain ⟨hco, hcc, hcπ⟩ := hGc (m + 1) hn le_rfl
  have he₃F : ∀ i (hi : i < mc (m + 1)), e (m + 1) i (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_truncatedCount le_rfl hi) ≫ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ₁ m ≫ ν ≫ (R.tower W).p j =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (m + 1) i))) ≫ W.variety.X.isoSpec.inv := by
    intro i hi
    rw [hrho m (by omega), ← Category.assoc, hcπ i _]
  refine ⟨Nj, X (m + 1), ν, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ₁ m, _, KK₀, n', c0, fun i hi => e (m + 1) i (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_truncatedCount le_rfl hi), ⟨hνfin, hNjn, U, hUd, hUi, hUp⟩, hμ,
    hK2nbl, hK2eq, hKK₀s, hc0nzd, fun hn' => ?_, h𝔟S' hc0𝔟, ?_,
    fun t => hCan k p s j R W hW w 𝔞 (m + 1) mc gens par col NC hc X πs nn e q hGl Nj ν hνfin hNjn hμ ρ₁ hρiso d t,
    fun i hi => hco i _, fun z => (hcc z).elim fun i h => h.elim fun hi hz => ⟨i, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_of_lt_truncatedCount hi, hz⟩, he₃F⟩
  · exact Ideal.pow_le_self (Nat.pos_iff_ne_zero.1 (hnM hn')) (h𝔟N' hc0𝔟)
  · intro z hz
    obtain ⟨i, hi, hz'⟩ := hcc z
    obtain ⟨Q, hQ⟩ : ∃ Q : Spec (CommRingCat.of ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (m + 1) i)), (e (m + 1) i hi) Q = z := hz'
    subst hQ
    haveI := hco i hi
    have h2 := _root_.Desingularization.FunctorialResolution.LocalBlowupTower.exists_stalk_equiv_of_chart _root_.Desingularization.FunctorialResolution.affineChart_stalk (X := X (m + 1)) (Y := W.variety.X) (T := CommRingCat.of ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (m + 1) i))
      (e (m + 1) i hi) _ (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (m + 1) i)))
      (he₃F i (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_of_lt_truncatedCount hi)) Q
    refine Exists.elim h2 (fun ψ hψ => ?_)
    have hle : (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal.comap (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (m + 1) i)) ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal := by
      refine _root_.Desingularization.FunctorialResolution.LocalBlowupTower.comap_le_of_specializes (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (m + 1) i))) (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q) w ?_
      have h3 : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.towerComposite X πs ρ₁ m ≫ ν ≫ (R.tower W).p j) (e (m + 1) i hi Q) =
          W.variety.X.isoSpec.inv (Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (m + 1) i))) Q) := by
        rw [← Scheme.Hom.comp_apply, he₃F i (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_of_lt_truncatedCount hi), Scheme.Hom.comp_apply]
      change W.variety.X.isoSpec.inv ((Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par) (m + 1) i)))) Q) ⤳ w
      rw [← h3]
      exact hz
    have hX := hlast i (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.lt_of_lt_truncatedCount hi) (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q).asIdeal hle
    haveI := hX.1
    refine ⟨IsRegularLocalRing.of_ringEquiv ψ, ?_⟩
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.exists_principal_of_localization_subalgebra _ (_root_.Desingularization.FunctorialResolution.LocalBlowupTower.toPrimeSpectrum Q) _ ψ hψ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) hX.2.2.2.1

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.FirstStage
