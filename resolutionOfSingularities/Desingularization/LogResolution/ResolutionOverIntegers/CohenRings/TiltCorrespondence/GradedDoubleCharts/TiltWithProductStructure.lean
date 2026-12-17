import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DoubleChartCoverOfZariskiCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TiltDoubleChartFamily
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ValuationUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.IntegralityAtCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.BoundaryTowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.NonHomogeneousTowerRetract
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PrimeBoundaryComponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NoetherianAffineReplacement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryConnectedAscent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SurjectiveWithBoundaryPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SurjectiveOverWithBoundaryPullback
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX torusWeight extendWeight IsBoundaryConnected HasHomogeneousPrincipalNeighbourhoods adjoinInverse)
universe u
namespace GradedHomogeneity
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)
theorem algebraMap_mem_piece_zero (x : k) : algebraMap k K x ∈ G.pc 0 := by
  rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem x G.one

theorem mul_mem_iSup_piece_inf {A : Subalgebra k K} {x y : K}
    (hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) (hy : y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) :
    x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := by
  induction hx using Submodule.iSup_induction' with
  | mem l a ha =>
    induction hy using Submodule.iSup_induction' with
    | mem l' b hb =>
      exact Submodule.mem_iSup_of_mem (l + l') ⟨G.mul _ _ _ _ ha.1 hb.1, A.mul_mem ha.2 hb.2⟩
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb

theorem isHomogeneous_adjoin (S : Set K) (hS : ∀ s ∈ S, ∃ l, s ∈ G.pc l) : G.IsHomogeneous (Algebra.adjoin k S) := by
  suffices key : ∀ x, x ∈ Algebra.adjoin k S → x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k S) from
    fun x hx => key x hx
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem s hs =>
    obtain ⟨l, hl⟩ := hS s hs
    exact Submodule.mem_iSup_of_mem l ⟨hl, Algebra.subset_adjoin hs⟩
  | algebraMap r =>
    exact Submodule.mem_iSup_of_mem 0 ⟨algebraMap_mem_piece_zero G r, Subalgebra.algebraMap_mem _ r⟩
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem_iSup_piece_inf G ha hb
end

theorem isHomogeneous_of_surjective_mvPolynomial {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ} (G : TorusGrading Λ K j) {σ : Type*}
    {A : Subalgebra Λ K} (ψ : MvPolynomial σ Λ →ₐ[Λ] A) (hs : Function.Surjective ψ) (w : σ → Fin j → ℤ)
    (hw : ∀ v, ((ψ (MvPolynomial.X v) : A) : K) ∈ G.pc (w v)) : G.IsHomogeneous A := by
  have hcomp : A.val.comp ψ = MvPolynomial.aeval (fun v => ((ψ (MvPolynomial.X v) : A) : K)) :=
    MvPolynomial.algHom_ext (fun v => by simp)
  have hA : A = Algebra.adjoin Λ (Set.range fun v => ((ψ (MvPolynomial.X v) : A) : K)) := by
    refine le_antisymm (fun a ha => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨P, hP⟩ := hs ⟨a, ha⟩
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine ⟨P, ?_⟩
      rw [← hcomp]
      simp [hP]
    · rintro _ ⟨v, rfl⟩
      exact (ψ (MvPolynomial.X v)).2
  rw [hA]
  exact isHomogeneous_adjoin G _ (by rintro _ ⟨v, rfl⟩; exact ⟨w v, hw v⟩)

theorem isOpenSubspace_self {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) :
    IsOpenSubspace F.X F.X :=
  ⟨le_refl _, fun R hR => by
    obtain ⟨A, hA, -, hRA, hs⟩ := F.inv R hR
    exact ⟨A, hA, hRA, hs⟩⟩

noncomputable def extendWeightAddHom (jj r : ℕ) : (Fin jj → ℤ) →+ (Fin (jj + r) → ℤ) where
  toFun := extendWeight jj r
  map_zero' := by funext l; simp [extendWeight]
  map_add' a b := by funext l; simp only [extendWeight, Pi.add_apply]; split_ifs <;> simp

theorem extendWeightAddHom_injective (jj r : ℕ) : Function.Injective (extendWeightAddHom jj r) := by
  intro a b h
  funext i
  have := congrFun h (Fin.castAdd r i)
  simpa [extendWeightAddHom, extendWeight] using this

theorem boundaryContainsParameters_of_isSurjectiveOverWithBoundaryPullback {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K'] [FaithfulSMul Λ K]
    [FaithfulSMul Λ K'] (hI : ∀ {L : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] {W : PointSpace Λ L} {J : IdealSheaf Λ L} {R},
      IsNormalVariety W → IsCoherentIdeal W J → R ∈ W → pullback W J R = J R) {j j' m : ℕ} {t : Fin m → Λ} {ι : K →ₐ[Λ] K'}
    {F : EquivariantBoundaryVariety Λ K j} {F' : EquivariantBoundaryVariety Λ K' j'} (hO : IsSurjectiveOverWithBoundaryPullback ι F F') (h : BoundaryContainsParameters F t) : BoundaryContainsParameters F' t := by
  intro R' hR' i
  obtain ⟨R, hR, hd⟩ := hO.1 R' hR'
  rw [← hI F'.var F'.idl hR', hO.2.2 R' hR' R hR hd]
  exact Submodule.subset_span ⟨_, by rw [hI F.var F.idl hR]; exact h R hR i, ι.commutes _⟩
end GradedHomogeneity
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart.GradedHomogeneity

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem existsTiltWithProductStructure_of_finiteNormalization (V : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u}
    [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (hAC : MonicPolynomialsHaveRoots V)
    (hJ : NoetherianAffineReplacement Λ) (hT : ExistsTorusTorsorWithLogCharts Λ hB) (hS : ExistsGradedPresentationFreeConormal Λ hB) (hF : ExistsGradedTiltOfChart Λ hB)
    (hHN : HasHomogeneousPrincipalNeighbourhoods.{u} Λ) (hHNb : HasHomogeneousPrincipalNeighbourhoods.{u} κ) (hD : ExistsGradedDoubleChartFromZariskiChart Λ hB) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartOfNatCastNeZero Λ)
    (hProductDoubleChart : ProductDoubleChartOfProductZariskiChart (p := p) Λ κ) (h2 : ExistsAdaptedProductChart (p := p) Λ t) (h5 : IsLocallyMixedLaurentWithGenericFibersOfTowers (p := p) Λ t)
    (h6 : TowerRetractOverNonHomogeneous (p := p) Λ t) (h7 : PullbackMonomialIdealIsPower (p := p) Λ t) (h8 : BoundaryComponentsPrime Λ hB) : ExistsTiltWithProductStructure V Λ hB := by
  intro K _ _ _ jj F hpF hsc hQP hsnc hZ0 hconn
  have hI := @Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.pullback_self_eq Λ _ (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB)
  obtain ⟨K₁, _, _, _, _, _, F₁, A₁, hchA, hX1, hon1, hlt1, hp1, hπ1, hgr1, hsnc1⟩ := hJ K jj F hQP hsnc
  have hO1 := isSurjectiveOverWithBoundaryPullback_comp (isSurjectiveOverWithBoundaryPullback_id F) hon1 hπ1
  have hZ1 := exists_one_notMem_pullback_of_isSurjectiveOver hO1 hZ0
  have hC1 := boundaryConnectedAscends Λ K K₁ jj jj F F₁ hon1 hlt1 hπ1 hconn
  obtain ⟨K₂, _, _, _, _, _, r, F₂, AA₀, α, X, hch, hX2, hon2, hlt2, hp2, hπ2, hα, hπX, hprime, hdist, hgr2, hXw,
    hsnc2, hXC, hTO⟩ := hT K₁ jj F₁ A₁ hchA hX1 (hp1.trans hpF) (boundaryContainsParameters_of_isSurjectiveOverWithBoundaryPullback hI hO1 hsc) hsnc1 hZ1
  have hO2 := isSurjectiveOverWithBoundaryPullback_comp hO1 hon2 hπ2
  have hZ2 := exists_one_notMem_pullback_of_isSurjectiveOver (isSurjectiveOverWithBoundaryPullback_comp (isSurjectiveOverWithBoundaryPullback_id F₁) hon2 hπ2) hZ1
  have hC2 := boundaryConnectedAscends Λ K₁ K₂ jj (jj + r) F₁ F₂ hon2 hlt2 hπ2 hC1
  have hp2' : F₂.p = p := hp2.trans (hp1.trans hpF)
  obtain ⟨K₃, _, _, _, _, _, F₃, AA, hch3, hX3, hon3, hlt3, hp3, hπ3, hgr3, hsnc3, N, w, ψ, g₀, h, G, c, f, δ₁, hψs, hψX,
    hwX, hψw, hkerG, hGh, hg₀, hFF, hh, hreg, hpr3, hdi3, hTP⟩ :=
    hS K₂ jj r F₂ AA₀ α X hch hX2 hα hsnc2 hπX hprime hdist hXw hp2' (boundaryContainsParameters_of_isSurjectiveOverWithBoundaryPullback hI hO2 hsc)
  have hTow : IsBoundaryTower (p := p) t F F₁ A₁ F₂ AA₀ α X F₃ AA :=
    ⟨⟨hpF, hsc, hQP, hsnc, hZ0, hconn⟩, ⟨hchA, hX1, hon1, hlt1, hp1, hπ1, hgr1, hsnc1⟩,
      ⟨hch, hX2, hon2, hlt2, hp2, hπ2, hα, hπX, hprime, hdist, hgr2, hXw, hsnc2, hXC, hTO⟩,
      ⟨hch3, hX3, hon3, hlt3, hp3, hπ3, hgr3, hsnc3, N, w, ψ, g₀, h, G, c, f, δ₁, hψs, hψX, hwX, hψw, hkerG, hGh, hg₀, hFF,
        hh, hreg, hTP⟩⟩
  set ι : K →ₐ[Λ] K₃ := (IsScalarTower.toAlgHom Λ K₂ K₃).comp
    ((IsScalarTower.toAlgHom Λ K₁ K₂).comp ((IsScalarTower.toAlgHom Λ K K₁).comp (AlgHom.id Λ K))) with hι
  have hιeq : ∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x)) := fun x => rfl
  have hO3 : IsSurjectiveOverWithBoundaryPullback ι F F₃ := isSurjectiveOverWithBoundaryPullback_comp hO2 hon3 hπ3
  have hC3 : IsBoundaryConnected F₃ := boundaryConnectedAscends Λ K₂ K₃ (jj + r) (jj + r) F₂ F₃ hon3 hlt3 hπ3 hC2
  have hZ3 := exists_one_notMem_pullback_of_isSurjectiveOver (isSurjectiveOverWithBoundaryPullback_comp (isSurjectiveOverWithBoundaryPullback_id F₂) hon3 hπ3) hZ2
  have hp3' : F₃.p = p := hp3.trans hp2'
  have hsc3 : BoundaryContainsParameters F₃ t := boundaryContainsParameters_of_isSurjectiveOverWithBoundaryPullback hI hO3 hsc
  obtain ⟨Xa, hXa⟩ : ∃ Xa : Fin r → AA, Xa = fun i => ψ (MvPolynomial.X (Sum.inl i)) := ⟨_, rfl⟩
  have hXi : ∀ i, ψ (MvPolynomial.X (Sum.inl i)) = Xa i := fun i => by rw [hXa]
  simp only [hXi] at hψX hpr3 hdi3
  have hreg' : ∀ I : Finset (Fin r), I.Nonempty → ∀ P : Ideal (AA ⧸ Ideal.span ((fun i => Xa i) '' (I : Set (Fin r)))),
      ∀ _ : P.IsPrime, IsRegularLocalRing (Localization.AtPrime P) := by subst hXa; exact hreg
  have hπ3X : ∀ R ∈ F₃.X, pullback F₃.X F₃.π R = spanIn R {∏ i, ((Xa i : AA) : K₃) ^ α i} := by
    intro R hR
    rw [pullback_eq_spanIn_of_pullToExtension_principal hon3 hπ3 hπX R hR, map_prod]
    simp only [map_pow, hψX]
  have hInv : F₃.G.IsHomogeneous AA := isHomogeneous_of_surjective_mvPolynomial F₃.G ψ hψs w hψw
  have hXw3 : ∀ i, ((Xa i : AA) : K₃) ∈ F₃.G.pc (torusWeight jj r i) := fun i => by
    have := hψw (Sum.inl i); rwa [hwX i, hXi] at this
  rw [hp2'] at hFF hTP
  obtain ⟨Kb, _, _, _, Fb, AAb, Xb, eκ, hchb, hXb, hpb, hInvb, hsncb, hπb, hwb, hZb, heX, hred, hg1, hg2⟩ :=
    hF K₃ jj r F₃ AA α Xa N c w ψ g₀ h f δ₁ hch3 hX3 hp3' hsc3 hInv hsnc3 hα hπ3X hXw3 hpr3 hdi3 hψs hXi hwX hψw hg₀ hFF
      hh hTP hreg' hC3 hZ3
  have hprimes := h8 K K₁ K₂ K₃ jj r F F₁ A₁ F₂ AA₀ α X F₃ AA Xa Kb Fb AAb Xb eκ hTow hψX hchb hXb hpb hInvb hsncb hπb
    hwb hZb heX hred hg1 hg2
  have hIn : IsTiltedAffinePair (p := p) red t F₃ Fb AA AAb α Xa Xb eκ :=
    ⟨hch3, hX3, hp3', hsc3, hInv, hsnc3, hα, hπ3X, hXw3, hchb, hXb, hpb, hInvb, hsncb, hπb, hwb, heX, hred, hg1, hg2⟩
  set ZC : Set (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F₃.X F₃.π) F₃.X) :=
    {zh | IsAdaptedZariskiChart F₃ AA α (fun i => ((Xa i : AA) : K₃)) zh ∧
      ∃ zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X, IsHomogeneousZariskiChart F zc ∧
        IsProductZariskiChartOver F F₃ ι (fun i => ((Xa i : AA) : K₃)) α zc zh} with hZC
  have hp0 : (p : K) ≠ 0 := by
    haveI := hB.charZero
    rw [← map_natCast (algebraMap Λ K), map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective Λ K)]
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpinv : ∀ R ∈ F.X, IsPrincipalAt F.π R := fun R hR => by
    obtain ⟨g, hg⟩ := (hsnc R hR).2
    exact ⟨g, by rw [← hI F.var F.idl hR, hg]⟩
  have hAC' : IsAdaptedBoundaryCover F₃ AA α (fun i => ((Xa i : AA) : K₃)) ZC := by
    refine ⟨fun zh hz => hz.1, fun R hR h1 => ?_⟩
    obtain ⟨R₀, hR₀, hd⟩ := hO3.1 R hR
    have h10 : (1 : K) ∉ pullback F.X F.π R₀ := fun h => h1 (by
      rw [hO3.2.2 R hR R₀ hR₀ hd]; exact Submodule.subset_span ⟨1, h, map_one ι⟩)
    obtain ⟨zc, hR0c, hIv, -, 𝒢, q1, q2, q3⟩ := hZ p κ red e m s t φ hB K jj ⟨F, hpF, hsc, hpinv⟩ F.X F.X R₀ hp0
      (BlowupFoundationsOfFrobeniusLift.baseIsModel Λ hB hFN K jj F) (isOpenSubspace_self F) F.inv hR₀ (hsnc R₀ hR₀) h10
    obtain ⟨zh, hRz, -, hzA, hPZ⟩ := h2 K K₁ K₂ K₃ jj r F F₁ A₁ F₂ AA₀ α X F₃ AA ι _ hTow hιeq hψX R hR h1 zc R₀
      ⟨hIv, 𝒢, q1, q2, q3⟩ hR0c ((dominates_comap_iff ι).1 hd).1 ((dominates_comap_iff ι).1 hd).2
    exact ⟨zh, ⟨hzA, zc, ⟨hIv, 𝒢, q1, q2, q3⟩, hPZ⟩, hRz⟩
  obtain ⟨cU, cB⟩ := exists_doubleChart_cover_of_isAdaptedBoundaryCover Λ hB hHN hHNb hD hIn ZC hAC'
  have hLoc := isClosedUnderLocalization_setOf_isDoubleChartOfTilt t V AA AAb α Xa Xb eκ (fun D => ∃ zh ∈ ZC, D.IsFromZariskiChart zh ∧ zh.A ≤ D.R)
    (fun D D' θ h g gb hg L ⟨zh, hz, H⟩ => ⟨zh, hz, L.isFromZariskiChart hg H⟩)
  have covU : ∀ R ∈ F₃.X, (1 : K₃) ∉ pullback F₃.X F₃.π R → ∀ O' : PointSpace Λ K₃, IsOpenSubspace O' F₃.X → F₃.G.IsCoveredByHomogeneousCharts O' →
      R ∈ O' → ∃ D ∈ {D | IsDoubleChartOfTilt AA AAb α Xa Xb eκ D ∧ ∃ zh ∈ ZC, D.IsFromZariskiChart zh ∧ zh.A ≤ D.R}, R ∈ spec D.R ∧
        spec D.R ⊆ O' ∧ IsGradedDoubleChartOfTilt F₃ Fb AA AAb α Xa Xb eκ D := fun R hR h1 O' a b c => by
    obtain ⟨zh, hz, hRz⟩ := hAC'.2 R hR h1
    obtain ⟨D, H, x, y, z⟩ := cU zh hz R hRz h1 O' a b c
    exact ⟨D, ⟨z.2.1, zh, hz, H⟩, x, y, z⟩
  have covB : ∀ R ∈ Fb.X, (1 : Kb) ∉ pullback Fb.X Fb.π R → ∀ O' : PointSpace κ Kb, IsOpenSubspace O' Fb.X → Fb.G.IsCoveredByHomogeneousCharts O' →
      R ∈ O' → ∃ D ∈ {D | IsDoubleChartOfTilt AA AAb α Xa Xb eκ D ∧ ∃ zh ∈ ZC, D.IsFromZariskiChart zh ∧ zh.A ≤ D.R}, R ∈ spec D.Rb ∧
        spec D.Rb ⊆ O' ∧ IsGradedDoubleChartOfTilt F₃ Fb AA AAb α Xa Xb eκ D := fun R hR h1 O' a b c => by
    obtain ⟨zh, hz, D, H, x, y, z⟩ := cB R hR h1 O' a b c
    exact ⟨D, ⟨z.2.1, zh, hz, H⟩, x, y, z⟩
  obtain ⟨T, hTiltFst, hTFb, hTch, hTred⟩ := exists_tiltPairWithChartBasis t V AA AAb α Xa Xb eκ F₃ Fb _ red hB.red_surj hch3 hX3 hchb
    hXb hsnc3 hsncb hπ3X hπb hred (by intro D hD'; exact hD'.1) hLoc
    (fun R hR h1 => (covU R hR h1 _ (isOpenSubspace_self _) F₃.inv hR).imp fun D hD' => ⟨hD'.1, hD'.2.1⟩)
    (fun R hR h1 => (covB R hR h1 _ (isOpenSubspace_self _) Fb.inv hR).imp fun D hD' => ⟨hD'.1, hD'.2.1⟩)
  subst hTiltFst hTFb
  have hTie : ∀ D ∈ T.ch, IsDoubleChartOfTilt AA AAb α Xa Xb eκ D := fun D hD' => (hTch ▸ hD').1
  have hprod : ∀ (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K₃ κ Kb) zc zh, IsDoubleChartOfTilt AA AAb α Xa Xb eκ D → D.IsFromZariskiChart zh →
      IsProductZariskiChartOver F T.F ι (fun i => ((Xa i : AA) : K₃)) α zc zh →
      IsProductDoubleChartOver F T.F.G ι (fun i => ((Xa i : AA) : K₃)) D zc := fun D zc zh hT' hFr hPZ => by
    obtain ⟨g, -, hg0, -, hDR, -⟩ := hT'.1
    exact hProductDoubleChart K K₃ Kb jj r F T.F ι _ α AA g D zc zh hch3 hX3 g.2 hg0 hDR hFr hPZ
  let alg : Algebra K K₃ := ι.toRingHom.toAlgebra
  have hst : IsScalarTower Λ K K₃ := IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  have hL := h5 K K₁ K₂ K₃ jj r F F₁ A₁ F₂ AA₀ α X T.F AA ι _ hTow hιeq hψX alg hst (fun x => rfl)
  refine ⟨K₃, inferInstance, inferInstance, inferInstance, Kb, inferInstance, inferInstance, inferInstance, ι, alg, hst,
    r, α, T, AA, AAb, Xa, Xb, eκ, fun x => rfl, hTred, hsc3, ?_, ?_, hα, hπ3X, hπb, ?_,
    fun l x hx => hgr3 _ _ (hgr2 _ _ (hgr1 l x hx)), fun i => ⟨hXw3 i, hwb i⟩, hch3, hInv, hX3, hchb, hInvb, hXb, hprimes,
    heX, hred, hg1, hg2, hTie, hTch ▸ covU, hTch ▸ covB, ?_, ?_,
    h7 K K₁ K₂ K₃ jj r F F₁ A₁ F₂ AA₀ α X T.F AA ι _ hTow hιeq hψX, hL.1, hL.2,
    ⟨extendWeightAddHom jj r, extendWeightAddHom_injective jj r, fun l => rfl⟩, h6 K K₁ K₂ K₃ jj r F F₁ A₁ F₂ AA₀ α X T.F AA ι _ hTow hιeq hψX,
    TiltIntegrality.isChartLift_iff_isChartForm T AA AAb α Xa Xb eκ hB hAC hTie,
    TiltIntegrality.exists_chart_subset_of_existsBasicOpenAtCenters T AA AAb α Xa Xb eκ hTie (hTch ▸ hLoc)
      fun D hD' => TiltIntegrality.existsBasicOpenAtCenters_of_isDoubleChartOfTilt T.F T.Fb AA AAb α Xa Xb eκ D hch3 hchb hX3 hXb (hTie D hD')⟩
  · intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hO3.1 R hR
    exact ⟨R₀, hR₀, (dominates_comap_iff ι).1 hd⟩
  · intro R₀ hR₀
    obtain ⟨R, hR, hd⟩ := hO3.2.1 R₀ hR₀
    exact ⟨R, hR, (dominates_comap_iff ι).1 hd⟩
  · intro R hR R₀ hR₀ h1 h2
    exact hO3.2.2 R hR R₀ hR₀ ((dominates_comap_iff ι).2 ⟨h1, h2⟩)
  · intro D hD'
    obtain ⟨hT', zh, ⟨-, zc, hzc, hPZ⟩, hFr, -⟩ := hTch ▸ hD'
    exact ⟨zc, hzc, hprod D zc zh hT' hFr hPZ⟩
  · intro R hR h1 R₀ hR₀ hd1 hd2 zc hzc hR0 O' hO' hOinv hRO
    obtain ⟨zh, hRz, -, hzA, hPZ⟩ := h2 K K₁ K₂ K₃ jj r F F₁ A₁ F₂ AA₀ α X T.F AA ι _ hTow hιeq hψX R hR h1 zc R₀
      hzc hR0 hd1 hd2
    obtain ⟨D, H, x, y, z⟩ := cU zh ⟨hzA, zc, hzc, hPZ⟩ R hRz h1 O' hO' hOinv hRO
    exact ⟨D, hTch ▸ ⟨z.2.1, zh, ⟨hzA, zc, hzc, hPZ⟩, H⟩, x, y, z, hprod D zc zh z.2.1 H.1 hPZ⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
