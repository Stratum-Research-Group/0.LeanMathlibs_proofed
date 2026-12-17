import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TrdegParameterBound
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitRowsGoodLocus
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ExtendedResidueMap
open scoped NNReal BigOperators
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def ExistsLogCoordNonUnitTerms (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → ∀ R ∈ Y, R ≤ ξ → (1 : L.FormField) ∈ φ R →
    ∀ R₀ ∈ A.variety, IsPointDefinedOverForm L R₀ → L.restrictSubalgebra R₀ = R → R₀ ≤ L.baseChangePoint ξ →
    ∃ c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀), ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE c.t, q.1 ≠ 0 →
      (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE c.t → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm c.e q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint ξ)

theorem exists_isUnitIn_minor_of_isUnitIn_radius (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) (hTP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMapExistsUnique g.vE) (hA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties g.vE) (hC : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties g.vE)
    (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hST : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution g.vE) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X} (hm : m ∈ A.c.M) (i : m.ι)
    {R₀ : Subalgebra g.vE.integer A.K} (hR₀X : R₀ ∈ A.variety) (hspec : R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i)) (hTu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ (m.p i).T)
    (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀)) :
    ∃ a : (Fin c.c ⊕ Fin c.d) → (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).σ,
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ (Matrix.det (Matrix.of fun j l => coeff (Finsupp.single (a l) 1) (coordRowSeries c (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).τ j))) := by
  classical
  have hq : m.p i ∈ m.presentationsAt R₀ := ⟨i, rfl, R₀, hspec, le_rfl, subset_rfl⟩
  have hsubm := A.c.unit m hm R₀ hR₀X (m.p i) hq hTu
  have hpt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint R₀ := ⟨m.A i, (m.chart i).1, hspec⟩
  obtain ⟨hloc, -⟩ := hB.pt hpt
  haveI : IsLocalRing R₀ := hB.loc_iff.1 hloc
  obtain ⟨τ₀, hτ₀m, hτ₀T, -⟩ := (hTP A.K (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) R₀ hpt c).1 1
  obtain ⟨τ, hτ, hτm⟩ := hA.word_hom [A.c.tor, m.p i]
  have hmem : ∀ p ∈ [A.c.tor, m.p i], Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsMember A.c R₀ p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨m, hm, hq⟩
  have hkp : ∀ p ∈ [A.c.tor, m.p i], Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ (R₀ : Set A.K) := fun p hp =>
    (hC.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR₀X (hmem p hp)).1
  have hkR : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ (R₀ : Set A.K) := fun f hf => by
    rw [hτ]; exact hA.word_keeps _ R₀.zero_mem hkp f hf
  have hlev : Desingularization.SemistableReduction.TerminalPresentations.MapsFieldOfDefinitionToPowerSeries g.vE ⇑τ := by
    obtain ⟨K₀, hK₀, htor, hfam, -⟩ := A.c.lev
    refine ⟨K₀, hK₀, fun f hf d => ?_⟩
    rw [hτ]
    refine Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNorms.coeff_expansionOfList_mem_subfield K₀ _ (fun p hp => ?_) f hf d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact htor
    · exact (hfam m hm i).2
  have hopen : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun S hS => hVo.pt A.F.var hS⟩
  have hπsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀ ⊆ R₀ := by
    rw [hI.pull_self A.F.var A.F.idl hR₀X]
    exact (hI.at_pt hopen A.F.idl hR₀X).1
  have hne : ∃ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀, f ≠ 0 := by
    obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := c.bdry
    by_contra hn
    push Not at hn
    have hϖR : algebraMap g.Eb A.K ϖ ∈ R₀ := R₀.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : g.vE.integer)
    have hin : algebraMap g.Eb A.K ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀) := by
      rw [hrad]; exact ⟨hϖR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn'⟩ := hin
    have hz : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀), x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hn y hy
      | zero => rfl
      | add x y _ _ h1 h2 => rw [h1, h2, add_zero]
      | smul r x _ h1 => rw [h1, smul_zero]
    have := hz _ hn'
    exact hϖ0 ((map_eq_zero_iff _ (algebraMap g.Eb A.K).injective).1 (pow_eq_zero_iff'.1 this).1)
  have hrad : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀)) (τ f) := by
    have hkr : ∀ p ∈ [A.c.tor, m.p i], Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto p.τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀)) := fun p hp =>
      hK.krad p.τ (hkp p hp) hπsub (((hC.pi A.c (hM.self A.F).1 hopen A.F.inv).2 R₀ hR₀X p (hmem p hp)).1)
    have h0r : (0 : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀) :=
      ⟨R₀.zero_mem, 1, by rw [pow_one]; exact Submodule.zero_mem _⟩
    intro f hf
    rw [hτ]
    exact hA.word_keeps _ h0r hkr f ⟨hπsub hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  obtain ⟨gg, hgg, hsub⟩ := ((hST (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π) R₀ c τ₀ hpt hπsub hne hτ₀m hτ₀T
    (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]) τ hτ hτm hlev hkR hrad).2.2 hsubm).1
  have hyR : ∀ j, c.y j ∈ R₀ := fun j => by
    have : c.y j ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R₀ := by
      rw [c.maxl]; exact Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)
    exact this.1
  have hWR : ∀ j, c.W j ∈ R₀ := fun j => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RegularityOfSemistableCharts.mem_of_isResidueTranscendenceBasis R₀ c.W c.res j
  haveI : Fintype (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).σ := @Fintype.ofFinite _ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [A.c.tor, m.p i]).fin
  have hrow : ∀ n, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R₀ : Set A.K) (coordRowSeries c τ n) := by
    rintro (j | j)
    · exact hkR _ (hyR j)
    · exact hkR _ (hWR j)
  obtain ⟨a, ha⟩ := exists_isUnitIn_det_maximalMinor hA c τ τ₀ hτ₀T gg hgg hsub hrow
  refine ⟨a, ?_⟩
  convert ha using 3
  ext j l
  rcases j with j | j <;> simp [coordRowSeries, hτ]

theorem card_le_trdeg_of_isUnitIn_jacobian_det [Desingularization.PerfectBaseField kk] {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField}
    {K' : Type u} [Field K'] [Algebra kk K'] [Algebra.EssFiniteType kk K'] {ρ : ξ →+* K'} {ρo : L.baseChangePoint ξ →+* K'} (hU : IsResidueMapExtension L ξ ρ ρo)
    {p q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K} {p' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hp : InducesReducedPresentation ρ p p') (hq : InducesReducedPresentation ρ q q')
    {R₀ : Subalgebra g.vE.integer K} (h0 : R₀ ≤ L.baseChangePoint ξ) {N : Type} [Fintype N] [DecidableEq N] (x : N → L.baseChangePoint ξ)
    (a : N → (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [p, q]).σ)
    (hdet : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ (Matrix.det (Matrix.of fun j l => coeff (Finsupp.single (a l) 1) ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [p, q]).τ (x j : K))))) :
    ((Fintype.card N : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg kk K' := by
  obtain ⟨E, HE⟩ := exists_coeff_composeList_pair_eq_of_isInduced (isInducedPresentation_baseChangePoint hU hp) (isInducedPresentation_baseChangePoint hU hq)
  choose Gx hGx1 hGx2 using fun j => HE (x j)
  let Mξ : Matrix N N (L.baseChangePoint ξ) := Matrix.of fun j l => coeff (Finsupp.single (a l) 1) (Gx j)
  have hdetv : ((Matrix.det Mξ : L.baseChangePoint ξ) : K) = Matrix.det (Matrix.of fun j l => coeff (Finsupp.single (a l) 1)
      ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.expansionOfList [p, q]).τ (x j : K))) := by
    rw [show ((Matrix.det Mξ : L.baseChangePoint ξ) : K) = (L.baseChangePoint ξ).val.toRingHom (Matrix.det Mξ) from rfl, RingHom.map_det]
    congr 1
    ext j l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Mξ]
    rw [← coeff_map, hGx1 j]
    rfl
  have hne : ρo (Matrix.det Mξ) ≠ 0 := by
    rw [← hdetv] at hdet
    have h1 : Matrix.det Mξ * (⟨_, h0 hdet.2.2⟩ : L.baseChangePoint ξ) = 1 := Subtype.ext (mul_inv_cancel₀ hdet.2.1)
    intro hz
    have h2 := congrArg ρo h1
    rw [map_mul, hz, zero_mul, map_one] at h2
    exact zero_ne_one h2
  obtain ⟨τ', hτ', hτ'm⟩ := (ChartAxioms.coeffSpanProperties kk).word_hom [p', q']
  have hmv : ∀ f, constantCoeff (τ' f) = f := hτ'm
  refine card_le_trdeg_of_det_ne_zero (fun l => linearCoeffDerivation τ' hmv (E.symm (a l))) (fun j => ρo (x j)) ?_
  convert hne using 1
  rw [RingHom.map_det]
  congr 1
  ext j l
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Mξ]
  rw [taylorDerivation_apply, hτ', hGx2 j, Finsupp.equivMapDomain_single, Equiv.apply_symm_apply]

theorem unitRadiusIntegralPointExists_of_logCoord_nonunits [Desingularization.PerfectBaseField kk] (hN : IsMaximalIdealOfLocalForm.{u}) (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hVo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hI : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties g.vE)
    (hM : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties g.vE) (hTP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMapExistsUnique g.vE) (hA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties g.vE) (hC : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties g.vE)
    (hK : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties g.vE) (hST : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveTaylorSubstitution g.vE) (hCut : ExistsLogCoordNonUnitTerms g) : UnitRadiusIntegralPointExists g := by
  classical
  intro A L 𝔰 G Y ξ φ K' _ _ ρ ρo F' tor' m m' h hρ hU hX hπ hti hm hr R' hR' q' hq' R i hb hle hi hu
  obtain ⟨hRY, hRξ, hdom⟩ := hb
  obtain ⟨-, -, ⟨t, ht, hT⟩, -⟩ := id hi
  have hTA : L.incl (t : L.FormField) ∈ m.A i := by rw [ht]; exact (m.chart i).2.2.1.1
  have htR : (t : L.FormField) ∈ R := hle hTA
  have htU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (t : L.FormField) := isUnitIn_of_residue_isUnitIn hρ (isLocalRing_of_mem_openSubspace h.op hRY) hRξ hdom t htR (hT ▸ hu)
  have h1 : (1 : L.FormField) ∈ φ R := by
    by_contra hn
    exact h.radius_not_isUnit_on_boundary R hRY hRξ hn m hm i hle (t : L.FormField) ht htU
  obtain ⟨hRG, -⟩ := h.mem_good_and_cut_of_one_mem_boundary R hRY hRξ h1
  have hv : IsInClosedFiber L ξ := h.str.1
  have hvR : IsInClosedFiber L R :=
    ⟨R.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer), fun hu' => hv.2 ⟨hRξ hu'.1, hu'.2.1, hRξ hu'.2.2⟩⟩
  obtain ⟨R₀, hR₀X, hgood, hPt, hdn⟩ := h.gok.good R hRG hvR
  obtain ⟨hlocP, -, hvert, -⟩ := baseChangePoint_isLocal_and_vertical hN hBo hρ hv
  obtain ⟨ρo', hU', hz⟩ := exists_isResidueMapExtension hN hBo hρ hv
  have e := extendedResidueMap_unique hU hU'
  subst e
  have hnz : ∀ x : L.baseChangePoint ξ, (x : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.baseChangePoint ξ) → ρo x = 0 := by
    have : IsLocalRing (L.baseChangePoint ξ) := hBo.loc_iff.1 hlocP
    exact fun x hx => hz x (by rw [← hBo.isU_iff]; exact hx.2)
  have hR₀eq : R₀ = L.baseChangePoint R := by rw [← hdn]; exact hPt
  have hkey := exists_residueMap_mem_of_dominates hBo hU hlocP hvert hnz hRξ hdom
  have hle0 : R₀ ≤ L.baseChangePoint ξ := fun x hx => (hkey x (hR₀eq ▸ hx)).1
  have hspec : R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i) := by
    have hch : IsChartDefinedOverForm L (m.A i) := (h.ok.pres m hm i).1
    have hAR : m.A i ≤ R₀ := by
      rw [hch, hR₀eq]
      exact (baseChangeSubalgebra_mono hle).trans (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    exact hVo.chart_mem A.F.var (m.chart i).2.1 hR₀X hAR
  have hTu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ (m.p i).T := by
    rw [← ht]
    have h2 : (t : L.FormField) ∈ L.restrictSubalgebra R₀ := hdn ▸ htR
    have h3 : (t : L.FormField)⁻¹ ∈ L.restrictSubalgebra R₀ := hdn ▸ htU.2.2
    refine ⟨h2, (map_ne_zero L.incl).2 htU.2.1, ?_⟩
    rw [← map_inv₀]
    exact h3
  refine ⟨R₀, hR₀X, hle0, fun f hf => ?_, hspec, hTu, ?_⟩
  · obtain ⟨hx, e⟩ := hkey f (hR₀eq ▸ hf)
    exact e
  obtain ⟨c, hc⟩ := hCut A L 𝔰 G Y ξ φ h R hRY hRξ h1 R₀ hR₀X hPt hdn hle0
  obtain ⟨Ac, hAc, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem F'.var hR'
  haveI : Algebra.EssFiniteType kk K' := essFiniteType_of_fg_of_fraction Ac hAc.1 hAc.2.1
  refine ⟨c, le_antisymm ?_ ?_⟩
  · obtain ⟨R₁, hR₁X, -, hPt₁, hdn₁⟩ := h.gok.good ξ h.memG hv
    have hR₁eq : R₁ = L.baseChangePoint ξ := by
      have := hPt₁
      rw [IsPointDefinedOverForm, hdn₁] at this
      exact this
    have hξspec : L.baseChangePoint ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec R₀ := (hVo.gen A.F.var hR₀X).2 ⟨hR₁eq ▸ hR₁X, hle0⟩
    have hm0 : c.m ≠ 0 := by
      intro h0m
      have hall := (c.hor h0m).2 (g.π)⁻¹
      refine hvert.2 ⟨hvert.1, (map_ne_zero _).2 g.π_ne, ?_⟩
      rw [← map_inv₀]
      exact hle0 hall
    have hsurj : Function.Surjective ρo := by
      intro z
      obtain ⟨f, rfl⟩ := hρ.surj z
      exact ⟨toBaseChangePoint L ξ f, hU.ext f _⟩
    exact trdeg_le_numFreeParameters_add_numResidueLifts hBo hle0 hξspec ⟨m.A i, (m.chart i).1, hspec⟩ ρo hsurj hU.const hnz c hm0 hc
  · obtain ⟨a, ha⟩ := exists_isUnitIn_minor_of_isUnitIn_radius hBo hVo hI hM hTP hA hC hK hST A hm i hR₀X hspec hTu c
    have hlow := card_le_trdeg_of_isUnitIn_jacobian_det hU hti hi hle0 (N := Fin c.c ⊕ Fin c.d)
      (Sum.elim (fun j => ⟨c.y j, hle0 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.freeParameters_mem c j)⟩) (fun j => ⟨c.W j, hle0 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.residueLifts_mem c j)⟩)) a (by
        convert ha using 3
        ext j l
        rcases j with j | j <;> rfl)
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hlow

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
