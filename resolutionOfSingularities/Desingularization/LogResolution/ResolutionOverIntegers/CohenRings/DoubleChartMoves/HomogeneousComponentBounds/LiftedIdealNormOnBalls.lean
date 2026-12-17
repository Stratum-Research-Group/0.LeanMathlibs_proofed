import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.LiftIdealSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoherentLiftIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.IdealNormUnderTiltCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RadiusElementBoundingPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftedIdealNormBallConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ZariskiChartsOfWindows
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StableIdealOfComponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.PulledCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem chartDistance_lt_of_inOpenPolydiscUntilt {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j j' : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hl : IsLift Vp C j τ₀) {ρ : ℝ} (h : InOpenPolydiscUntilt (V := Vp) C j j' (fun _ => ρ)) :
    (chartDistance Vp C j j' : ℝ) < ρ := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have := hl.2.2
      simp at this
    · exact hn
  have hterm : ∀ i, (untiltNorm Vp (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) : ℝ) <
      ρ * untiltNorm Vp (j' (C.definingEquation p)) (j (C.logFactor i)) := h.2
  have hρ : 0 < ρ := by
    have h0 := hterm ⟨0, hn⟩
    have hx : (0 : ℝ) ≤ (untiltNorm Vp (j' (C.definingEquation p)) (j' (C.coord ⟨0, hn⟩) - j (C.coord ⟨0, hn⟩)) : ℝ) :=
      NNReal.coe_nonneg _
    have hy : (0 : ℝ) ≤ (untiltNorm Vp (j' (C.definingEquation p)) (j (C.logFactor ⟨0, hn⟩)) : ℝ) := NNReal.coe_nonneg _
    by_contra hc
    push Not at hc
    nlinarith
  rw [← Real.lt_toNNReal_iff_coe_lt]
  unfold chartDistance
  rw [Finset.sup_lt_iff (by simpa using hρ)]
  intro i _
  have hi := hterm i
  set x := untiltNorm Vp (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i))
  set y := untiltNorm Vp (j' (C.definingEquation p)) (j (C.logFactor i))
  rcases eq_or_ne y 0 with hy | hy
  · exfalso
    rw [hy, NNReal.coe_zero, mul_zero] at hi
    exact absurd hi (not_lt.2 (NNReal.coe_nonneg x))
  · rw [div_lt_iff₀ (pos_iff_ne_zero.2 hy), ← NNReal.coe_lt_coe, NNReal.coe_mul,
      Real.coe_toNNReal _ hρ.le]
    exact hi

theorem untiltFieldNorm_congr_heq {a b : WittVector p O} (h : a = b) {x : UntiltField Vp a} {y : UntiltField Vp b} (hxy : HEq x y) :
    untiltFieldNorm Vp a x = untiltFieldNorm Vp b y := by
  subst h
  rw [eq_of_heq hxy]

theorem untiltIdealNorm_congr {k K : Type u} [CommRing k] [Field K] [Algebra k K] {mt : ℕ} {t : Fin mt → k}
    {P₁ P₂ : UntiltPoint Vp k K t} (hR : P₁.R = P₂.R) (hv : ∀ f, P₁.seminorm f = P₂.seminorm f) (W : PointSpace k K) (J : IdealSheaf k K) :
    untiltIdealNorm W J P₁ = untiltIdealNorm W J P₂ := by
  have hc : ∀ R, IsCenter P₁ R ↔ IsCenter P₂ R := fun R => by
    unfold IsCenter
    rw [hR]
    simp only [hv]
  unfold untiltIdealNorm
  congr 1
  ext t
  simp only [hc, hv]

theorem isCenter_of_liesOver {k K : Type u} [CommRing k] [Field K] [Algebra k K] {mt : ℕ} {t : Fin mt → k}
    {P : UntiltPoint Vp k K t} {w : LocalSeminorm k K} (h : P.LiesOver w) {R : Subalgebra k K} (hc : w.IsCentredAt R) :
    IsCenter P R := by
  unfold IsCenter
  unfold LocalSeminorm.IsCentredAt at hc
  rw [h.1] at hc
  simp only [h.2] at hc
  exact hc

section
variable {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [Field kb]
  [Field Kb] [Algebra kb Kb]

def changeSpace {π₁ : IdealSheaf Λ K} {U₁ : PointSpace Λ K} (π : IdealSheaf Λ K) (V : PointSpace Λ K) (zc : ZariskiChart p π₁ U₁)
    (hU : ∀ R ∈ spec zc.A, R ∈ V) (hpi : ∀ R ∈ spec zc.A, π R = π₁ R) : ZariskiChart p π V :=
  { zc with sub := fun R hR => hU R hR, pi := fun R hR => (hpi R hR).trans (zc.pi R hR) }

theorem nonempty_productIndexData_of_card_logCoords_eq {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)} {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh}
    {D : DoubleChart p Λ Kh kb Kb} {zc : ZariskiChart p (pullback F.X F.π) F.X} (H : ProductDoubleChartOverData F FGh ι X D zc)
    (hcard : D.C.xs.card = r) : Nonempty (ProductIndexData zc ι D) := by
  classical
  have hA : ∀ a ∈ zc.A, ι a ∈ D.R := fun a ha => by
    show ι a ∈ (D.R : Subalgebra Λ Kh)
    rw [H.hR]
    refine Algebra.subset_adjoin (Set.mem_union_left _ ?_)
    show ι a ∈ (H.B₀ : Set Kh)
    rw [H.hB₀]
    exact Algebra.subset_adjoin
      (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩)))
  have hx : ∀ l, D.ι ⟨_, hA _ (zc.xA l).2⟩ = Ideal.Quotient.mk _ (H.Φ (zc.C.coord l)) := fun l =>
    H.hΦ (zc.xA l) _ _ rfl (zc.hx l)
  have hXi := fun i => H.hσX (H.σ.symm (Sum.inl i)) i (H.σ.apply_symm_apply _)
  have hL := fun i => H.hσlam (H.σ.symm (Sum.inr (Sum.inr (Sum.inl i)))) i (H.σ.apply_symm_apply _)
  have hY := fun l => H.hσy (H.σ.symm (Sum.inr (Sum.inl l))) l (H.σ.apply_symm_apply _)
  refine ⟨⟨hA, H.Φ, H.hΦ, H.J, H.hJ,
    fun l => if h : l ∈ H.J then H.σ.symm (Sum.inl (H.μ.symm ⟨l, h⟩).1) else H.σ.symm (Sum.inr (Sum.inl ⟨l, h⟩)),
    fun l => if h : l ∈ H.J then H.σ.symm (Sum.inr (Sum.inr (Sum.inl (H.μ.symm ⟨l, h⟩)))) else
      H.σ.symm (Sum.inr (Sum.inl ⟨l, h⟩)), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l hl
    rw [dif_neg hl]
    exact hY ⟨l, hl⟩
  · intro l hxs hl
    obtain ⟨u, hu, hu'⟩ := H.unitJ l hxs hl
    rw [dif_neg hl, ← hY ⟨l, hl⟩, ← hx l, show (⟨_, hA _ (zc.xA l).2⟩ : D.R) = u from Subtype.ext hu'.symm]
    exact hu.map D.ι
  · intro l hl
    rw [dif_pos hl]
    exact (hXi _).2
  · intro l hl
    rw [dif_pos hl, ← hL]
    exact (H.hlam _ (H.μ.symm ⟨l, hl⟩).2).1.map D.ι
  · intro l hl
    obtain ⟨hlu, hXl, -⟩ := H.hlam _ (H.μ.symm ⟨l, hl⟩).2
    have hμ : (H.μ ⟨(H.μ.symm ⟨l, hl⟩).1, (H.μ.symm ⟨l, hl⟩).2⟩).1 = l := by
      rw [Subtype.coe_eta, Equiv.apply_symm_apply]
    rw [hμ] at hXl
    have hne : ((H.lam (H.μ.symm ⟨l, hl⟩).1 : D.R) : Kh) ≠ 0 := (hlu.map D.R.val).ne_zero
    rw [dif_pos hl, dif_pos hl, map_mul, ← hL, ← D.hX _ (hXi _).2]
    rw [← hx l]
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    rw [MulMemClass.coe_mul, (hXi _).1]
    change ι (zc.xA l) * _ = _
    rw [hXl, div_mul_cancel₀ _ hne]
  · intro m hm
    have himg : Finset.univ.image (fun i => H.σ.symm (Sum.inl i)) = D.C.xs :=
      Finset.eq_of_subset_of_card_le (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hXi i).2) (by
        rw [hcard, Finset.card_image_of_injective _
          (fun a b h => Sum.inl_injective (H.σ.symm.injective h))]
        simp)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (himg ▸ hm)
    by_cases hi : i ∈ H.I
    · refine Or.inl ⟨(H.μ ⟨i, hi⟩).1, (H.μ ⟨i, hi⟩).2, ?_⟩
      rw [dif_pos (H.μ ⟨i, hi⟩).2]
      simp
    · obtain ⟨x, hx1, hx2⟩ := H.unitX i hi
      rw [← D.hX _ hm, show D.XR _ = x from Subtype.ext ((hXi i).1.trans hx1.symm)]
      exact Or.inr (hx2.map D.ι)
end

variable {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb}
  {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om omD : UntiltPointRel Vp Λ KV t}

theorem exists_isCenter_of_isChartLift (hC : UntiltFieldIsValued Vp) (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD)
    {D : DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb}
    (hD : D ∈ yy.tiltData.T.ch) {P : UntiltPoint Vp Λ yy.tiltData.Kh t} {jl : D.S →+* WittVector p O} (hP : D.IsChartLift Vp P jl) :
    ∃ R' ∈ yy.tiltData.T.F.X, IsCenter P R' := by
  obtain ⟨R', hR'D, hc', -⟩ := LiftedIdealNormBounds.exists_mem_spec_isCenter_inv_mem hC P D.R
    fun a ha => ⟨hP.1 ⟨a, ha⟩, seminorm_le_one_of_isChartLift hC hP ⟨a, ha⟩⟩
  exact ⟨R', (yy.tiltData.T.chR D hD).2.1 hR'D, hc'⟩

theorem exists_boundaryPoints_isNear_of_isChartLift (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD) (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD)
    {Dc : DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb} (hDc : Dc ∈ yy.tiltData.T.ch) {P Q : UntiltPoint Vp Λ yy.tiltData.Kh t}
    {jP jQ : Dc.S →+* WittVector p O} (hP : Dc.IsChartLift Vp P jP) (hQ : Dc.IsChartLift Vp Q jQ)
    (hS : IsNear Vp Dc.C jP jQ) :
    ∃ P₀ ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∃ Q₀ ∈ boundaryPoints (Vp := Vp) (t := t) F V,
      (∃ (c : ZariskiChart p (pullback F.X F.π) V) (jz jz' : c.S →+* WittVector p O) (τ τ' : Fin c.n → O),
        IsChartLift c (AlgHom.id Λ KV) P₀ jz τ ∧ IsChartLift c (AlgHom.id Λ KV) Q₀ jz' τ' ∧ IsNear Vp c.C jz jz' ∧
        chartDistance Vp c.C jz jz' ≤ chartDistance Vp Dc.C jP jQ) ∧
      ∀ J : IdealSheaf Λ KV, IsCoherentIdeal V J → untiltIdealNorm V J P₀ = untiltIdealNorm V J (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.restrictUntiltPoint yy.tiltData.ι P) ∧
        untiltIdealNorm V J Q₀ = untiltIdealNorm V J (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.restrictUntiltPoint yy.tiltData.ι Q) := by
  have hC : UntiltFieldIsValued Vp := hstd.2.2.1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hch, -, -, hPC, -⟩ := yy.tiltData.clauses
  obtain ⟨zc, -, hPO⟩ := hPC Dc hDc
  obtain ⟨-, ⟨e', hxs, -⟩, -⟩ := hch Dc hDc
  obtain ⟨H⟩ := productChart_exists _ _ _ _ _ _ hPO
  have hU : ∀ R ∈ spec zc.A, R ∈ V := fun R hR => yy.FV_X ▸ zc.sub hR
  have hpi : ∀ R ∈ spec zc.A, pullback F.X F.π R = pullback yy.FV.X yy.FV.π R := fun R hR => by
    rw [yy.FV_π, TiltChartMixedData.pullback_pullback_of_mem _ _ _ (zc.sub hR)]
  obtain ⟨i0⟩ := nonempty_productIndexData_of_card_logCoords_eq H (by rw [hxs]; simp)
  let ix : ProductIndexData (changeSpace _ V zc hU hpi) yy.tiltData.ι Dc :=
    ⟨i0.hA, i0.Φ, i0.hΦ, i0.J, i0.hJ, i0.m1, i0.m2, i0.ho, i0.hu, i0.hX, i0.hlam, i0.hXlam, i0.hrest⟩
  obtain ⟨jz, jz', τ, τ', h1, h2, h3, hd⟩ := exists_isChartLift_isNear_chartDistance_le Vp ix hP hQ hS
  obtain ⟨⟨W, ⟨J0, hJ0, rfl⟩, hVW⟩, -⟩ := hstd.2.2.2.2.2.2.2.1
  have hVar : IsNormalVariety V := yy.FV_X ▸ yy.FV.var
  have can : ∀ {P : UntiltPoint Vp Λ yy.tiltData.Kh t} {jz τ}, IsChartLift (changeSpace _ V zc hU hpi) yy.tiltData.ι P jz τ →
      IsChartLift (changeSpace _ V zc hU hpi) (AlgHom.id Λ KV) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.restrictUntiltPoint yy.tiltData.ι P) jz τ := fun {P _ _} h1 =>
    ⟨fun a ha => ⟨(h1.1 a ha).1, by
      show (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.restrictUntiltPoint yy.tiltData.ι P).seminorm a ≤ 1
      rw [LiftedIdealNormBounds.seminorm_eq_of_isRestriction (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι P) a]
      exact (h1.1 a ha).2⟩, h1.2.1, fun a s hs => h1.2.2 a s hs⟩
  obtain ⟨P₀, hP₀, hl₀, hn₀⟩ := exists_mem_boundaryPoints_untiltIdealNorm_eq hC F hVar hJ0 hVW.1 _ _ jz τ (can h1)
  obtain ⟨Q₀, hQ₀, hm₀, hq₀⟩ := exists_mem_boundaryPoints_untiltIdealNorm_eq hC F hVar hJ0 hVW.1 _ _ jz' τ' (can h2)
  exact ⟨P₀, hP₀, Q₀, hQ₀, ⟨_, jz, jz', τ, τ', hl₀, hm₀, h3, hd⟩, fun J hJ => ⟨hn₀ J hJ, hq₀ J hJ⟩⟩

theorem two_le_of_tiltStandingHypotheses (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD) : 2 ≤ r₀ := by
  obtain ⟨⟨e, s, φ, hB⟩, hsc, -, hp, -, -, -, hW, ⟨⟨R, hR, h1⟩, -⟩, -⟩ := hstd
  obtain ⟨c, hRc, hδ⟩ := InvertibleBoundaryChart.exists_zariskiChart_of_windowHypotheses hB (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p kb Λ red e mt s t φ hB)
    (CompletedCoordinateChart.existsStrictChartWithDimension Λ) F hp hsc hW hR h1
  have := hW.2.2.2.2.2.2.2 R hR h1 _ (hδ R hRc h1)
  obtain ⟨i, -⟩ := @StrictLogChart.xs_ne _ _ _ c.instCommRing c.C
  have := i.pos
  omega

theorem liftedIdealNormConstOnClosedBalls (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb]
    [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : LiftedIdealNormBounds.LiftedIdealNormConstOnClosedBalls p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J ⟨hI, _, _, hball⟩ P' Q' r
    ⟨D, hD, jP, hjP, hr⟩ ⟨D', hD', jP', jQ', hjP', hjQ', hS, hdr⟩
  have hC : UntiltFieldIsValued Vp := hstd.2.2.1.1
  obtain ⟨e, s, φ, hB⟩ := hstd.1
  obtain ⟨P₀, hP₀, Q₀, hQ₀, ⟨c, jz, jz', τ, τ', h1, h2, h3, hd⟩, hN⟩ := exists_boundaryPoints_isNear_of_isChartLift hstd yy hD' hjP' hjQ' hS
  have hcP := exists_isCenter_of_isChartLift hC yy hD hjP
  rw [LiftedIdealNormBounds.untiltIdealNorm_liftIdeal_eq (FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB) hC yy J hI Q' _
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι Q') (exists_isCenter_of_isChartLift hC yy hD' hjQ'),
    LiftedIdealNormBounds.untiltIdealNorm_liftIdeal_eq (FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB) hC yy J hI P' _
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι P') hcP, ← (hN J hI).2, ← (hN J hI).1]
  refine hball P₀ hP₀ Q₀ hQ₀ ⟨c, jz, jz', τ, τ', h1, h2, h3, ?_⟩
  have hr2 := two_le_of_tiltStandingHypotheses hstd
  have hIM := hstd.2.2.2.2.2.2.2.1.2.2.2.2.2.1
  have e1 : untiltIdealNorm V Tv P₀ = untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy Tv) P' := by
    rw [(hN Tv hIM.1).1, LiftedIdealNormBounds.untiltIdealNorm_liftIdeal_eq (FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB) hC yy Tv hIM.1 P' _
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι P') hcP]
  have hpow := untiltIdealNorm_liftIdeal_pow_eq_untiltNorm_prod hstd yy hD hjP
  obtain ⟨-, ⟨τ₀, hl⟩, hdist, -⟩ := id hjP
  rw [← hr] at hpow
  have hr1 : r < 1 := by
    have := hl.2.2
    rw [hr, MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.untiltNorm_map_prod_coord_pow hdist D.C hl]
    exact_mod_cast this
  have hr0 : 0 < r := by
    rw [hr, MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.untiltNorm_map_prod_coord_pow hdist D.C hl]
    have h0 : Vp.v (∏ i, τ₀ i ^ D.C.α i) ≠ 0 := fun h => hl.2.1 (Vp.eq_zero _ h)
    exact_mod_cast pos_iff_ne_zero.2 h0
  set T := untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy Tv) P' with hT
  have hT0 : 0 ≤ T := Real.sSup_nonneg (by
    rintro t ⟨R, -, -, f, -, rfl⟩
    exact MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P' f)
  have hT1 : T < 1 := by
    by_contra hc
    push Not at hc
    have : (1 : ℝ) ≤ T ^ r₀ := one_le_pow₀ hc
    linarith [hpow]
  have hTr : r < T := by
    have hTpos : 0 < T := by
      rcases hT0.lt_or_eq with h | h
      · exact h
      · rw [← h, zero_pow (by omega)] at hpow
        linarith
    rw [← hpow]
    calc T ^ r₀ ≤ T ^ 2 := pow_le_pow_of_le_one hT0 hT1.le hr2
      _ < T := by nlinarith
  rw [if_pos rfl, Real.lt_toNNReal_iff_coe_lt, e1]
  calc (chartDistance Vp c.C jz jz' : ℝ) ≤ chartDistance Vp D'.C jP' jQ' := NNReal.coe_le_coe.2 hd
    _ ≤ r := hdr
    _ < T := hTr

theorem extendedPowersBoundedOfRadiusElement (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb]
    [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : LiftedIdealNormBounds.ExtendedPowersBoundedOfRadiusElement p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy Th hTh I hIdealSpec Dd hDd
  have hC : UntiltFieldIsValued Vp := hstd.2.2.1.1
  obtain ⟨e, s, φ, hB⟩ := hstd.1
  have hXvar : IsNormalVariety yy.tiltData.T.F.X := yy.tiltData.T.F.var
  have hIidl := LiftedIdealNormBounds.isCoherentIdeal_liftIdeal (FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB) yy I hIdealSpec.1
  have red1 : ∀ {P : UntiltPoint Vp Λ yy.tiltData.Kh t} {w}, P.LiesOver w → (∃ R' ∈ yy.tiltData.T.F.X, IsCenter P R') →
      idealNorm yy.tiltData.T.F.X (idealPow (liftIdeal yy I) Dd) w = untiltIdealNorm V I (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.restrictUntiltPoint yy.tiltData.ι P) ^ Dd := fun {P w} hw hc => by
    rw [← LiftedIdealNormBounds.untiltIdealNorm_eq_idealNorm_of_liesOver hw, BoundaryComponentGluing.untiltIdealNorm_idealPow hC (FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hB) hXvar hIidl hc Dd,
      LiftedIdealNormBounds.untiltIdealNorm_liftIdeal_eq (FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB) hC yy I hIdealSpec.1 P _
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι P) hc]
  refine ⟨fun Dc hDc P Q jP jQ w w' hP hQ hPw hQw' _ hpoly => ?_,
    fun P Q w w' hξ hsupp hη hPw hQw' hw hw' => ?_⟩
  · have hTv : IsCoherentIdeal V Tv := hstd.2.2.2.2.2.2.2.1.2.2.2.2.2.1.1
    have hcP := exists_isCenter_of_isChartLift hC yy hDc hP
    rw [red1 hQw' (exists_isCenter_of_isChartLift hC yy hDc hQ), red1 hPw hcP]
    congr 1
    obtain ⟨P₀, hP₀, Q₀, hQ₀, ⟨c, jz, jz', τ, τ', h1, h2, h3, hd⟩, hN⟩ := exists_boundaryPoints_isNear_of_isChartLift hstd yy hDc hP hQ hpoly.1
    rw [← (hN I hIdealSpec.1).1, ← (hN I hIdealSpec.1).2]
    have e1 : untiltIdealNorm V Tv P₀ = untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy Tv) P := by
      rw [(hN Tv hTv).1, LiftedIdealNormBounds.untiltIdealNorm_liftIdeal_eq (FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB) (FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hB) (FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB) hC yy Tv hTv P _
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι P) hcP]
    obtain ⟨-, ⟨τ₀, hl⟩, -⟩ := id hP
    have hlt := chartDistance_lt_of_inOpenPolydiscUntilt hl hpoly
    obtain ⟨zc, x, γ, -, -, hr, -, hx, hα, u, hu, hTe⟩ := hTh Dc hDc
    have hle := seminorm_le_untiltIdealNorm_liftIdeal hC yy Th hr x γ hx hα u hu hTe hP (untiltIdealNorm_liftIdeal_pow_eq_untiltNorm_prod hstd yy hDc hP)
    refine hIdealSpec.2.2.2 P₀ hP₀ Q₀ ⟨Or.inr ⟨c, jz, jz', τ, τ', h1, h2, h3, ?_⟩, hQ₀⟩
    rw [if_pos rfl, Real.lt_toNNReal_iff_coe_lt, e1]
    exact lt_of_le_of_lt (NNReal.coe_le_coe.2 hd) (lt_of_lt_of_le hlt hle)
  · obtain ⟨-, -, R, ⟨hRX, -⟩, hwc⟩ := hw
    obtain ⟨-, -, R', ⟨hR'X, -⟩, hwc'⟩ := hw'
    rw [red1 hQw' ⟨R', hR'X, isCenter_of_liesOver hQw' hwc'⟩, red1 hPw ⟨R, hRX, isCenter_of_liesOver hPw hwc⟩]
    congr 1
    apply untiltIdealNorm_congr
    · ext x
      exact (hsupp x).symm
    · intro f
      rw [LiftedIdealNormBounds.seminorm_eq_of_isRestriction (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι Q), LiftedIdealNormBounds.seminorm_eq_of_isRestriction (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.LiftConstOnBlowupTransfer.isRestriction_restrictPoint yy.tiltData.ι P)]
      unfold UntiltPoint.seminorm
      by_cases hf : yy.tiltData.ι f ∈ P.R
      · have hf' : yy.tiltData.ι f ∈ Q.R := (hsupp f).1 hf
        rw [dif_pos hf, dif_pos hf']
        exact_mod_cast (untiltFieldNorm_congr_heq hξ (hη f hf hf')).symm
      · have hf' : yy.tiltData.ι f ∉ Q.R := fun h => hf ((hsupp f).2 h)
        rw [dif_neg hf, dif_neg hf']
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.PulledCoordinates
