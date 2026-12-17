import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.DominationPullback
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.RestrictionInTube

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] {mt : ℕ} {t : Fin mt → Λ}

theorem seminorm_eq_untiltNorm_of_isChartLift (hC : UntiltFieldIsValued Vp) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t} {j : D.S →+* WittVector p O}
    (hL : D.IsChartLift Vp P j) (x : D.R) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ι x) :
    P.seminorm (x : K) = untiltNorm Vp P.ξ (j s) := by
  obtain ⟨h, -, -, -, hη⟩ := hL
  have e := hη x s hs
  unfold UntiltPoint.seminorm
  rw [dif_pos (h x), e, (hC P.ξ P.dist).2.2.2.2.2.1, (hC P.ξ P.dist).1]

theorem mem_support_and_seminorm_le_one_of_isChartLift (hC : UntiltFieldIsValued Vp) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t} {j : D.S →+* WittVector p O}
    (hL : D.IsChartLift Vp P j) : ∀ x ∈ D.R, x ∈ P.R ∧ P.seminorm x ≤ 1 := by
  intro x hx
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨x, hx⟩)
  refine ⟨hL.1 ⟨x, hx⟩, ?_⟩
  have := seminorm_eq_untiltNorm_of_isChartLift hC hL ⟨x, hx⟩ s hs
  simp only at this
  rw [this]
  exact_mod_cast (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist).2.2.2.2.2.1 _

theorem seminorm_uniformizer_ne_zero_and_lt_one (hC : UntiltFieldIsValued Vp) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {P : UntiltPoint Vp Λ K t} {j : D.S →+* WittVector p O}
    (hL : D.IsChartLift Vp P j) : P.seminorm ((D.πR : D.R) : K) ≠ 0 ∧ P.seminorm ((D.πR : D.R) : K) < 1 := by
  obtain ⟨τ₀, hτ⟩ := hL.2.1
  have e := seminorm_eq_untiltNorm_of_isChartLift hC hL D.πR _ D.hπ.symm
  rw [e, StrictLogChart.monomial, ReductionModUniformizer.norm_prod_pow_eq_v P.dist D.C hτ]
  exact ⟨NNReal.coe_ne_zero.2 (fun h0 => hτ.2.1 (Vp.eq_zero _ h0)), by exact_mod_cast hτ.2.2⟩

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t}

theorem uniformizer_eq_prod_coord_pow (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb) (hD : D ∈ TD.T.ch) :
    ((D.πR : D.R) : TD.Kh) = ∏ i, TD.coord i ^ TD.α i := by
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.uniformizer_eq_prod_coord_pow hD

theorem seminorm_eq_seminorm_map_of_restriction {P : UntiltPoint Vp Λ KV t} {Ph : UntiltPoint Vp Λ TD.Kh t} (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.IsRestriction TD.ι Ph P) {x : KV}
    (hx : x ∈ P.R) : P.seminorm x = Ph.seminorm (TD.ι x) := by
  obtain ⟨h, hmem, hη⟩ := hR
  unfold UntiltPoint.seminorm
  rw [dif_pos hx, dif_pos (hmem x hx), hη x hx (hmem x hx), untiltFieldNorm_cast h]

theorem seminorm_le_one_and_monomial_eq (hC : UntiltFieldIsValued Vp) (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) {Ph : UntiltPoint Vp Λ TD.Kh t} {j : CD.D.S →+* WittVector p O}
    (hL : CD.D.IsChartLift Vp Ph j) {P : UntiltPoint Vp Λ KV t} (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.IsRestriction TD.ι Ph P)
    (hzc : ∀ a ∈ CD.zc.A, a ∈ P.R) :
    (∀ a ∈ CD.zc.A, P.seminorm a ≤ 1) ∧
    P.seminorm ((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A) : KV) = Ph.seminorm (∏ i, TD.coord i ^ TD.α i) := by
  obtain ⟨-, -, -, -, -, -, h6, -, h8, -, -, -, -, h15, -⟩ := TD.clauses
  set g : KV := ((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A) : KV) with hg
  have hD := mem_support_and_seminorm_le_one_of_isChartLift hC hL
  have hAle : ∀ a ∈ CD.zc.A, P.seminorm a ≤ 1 := fun a ha => by
    rw [seminorm_eq_seminorm_map_of_restriction hR (hzc a ha)]; exact (hD _ (ReductionModUniformizer.embedding_coe_mem CD ⟨a, ha⟩)).2
  refine ⟨hAle, ?_⟩
  obtain ⟨R₁, hR₁, c₁, -⟩ := exists_isCenter_mem_spec hC P CD.zc.A (fun a ha => ⟨hzc a ha, hAle a ha⟩)
  have hAD : ∀ a ∈ TD.AA, a ∈ CD.D.R := fun a ha => by rw [CD.hR]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.le_adjoinInverse _ _ ha
  have hgi : (CD.g : TD.Kh)⁻¹ ∈ CD.D.R := by rw [CD.hR]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.inv_mem_adjoinInverse _ _
  obtain ⟨Rh, hRh, ch, hinv0⟩ := exists_isCenter_mem_spec hC Ph TD.AA fun a ha => hD a (hAD a ha)
  have hR₁X : R₁ ∈ FV.X := CD.zc.sub hR₁
  have hRhX : Rh ∈ TD.T.F.X := by rw [h15]; exact hRh
  have hg1 : Ph.seminorm (CD.g : TD.Kh) = 1 := by
    have h1 := seminorm_mul hC Ph (hD _ (hAD _ CD.g.2)).1 (hD _ hgi).1
    rw [mul_inv_cancel₀ CD.g_ne, seminorm_one hC] at h1
    have ha := (hD _ (hAD _ CD.g.2)).2
    have hb := (hD _ hgi).2
    nlinarith [seminorm_nonneg hC Ph (CD.g : TD.Kh), seminorm_nonneg hC Ph ((CD.g : TD.Kh)⁻¹)]
  have hDRh : ∀ x ∈ CD.D.R, x ∈ Rh := fun x hx => by
    rw [CD.hR] at hx
    refine (Algebra.adjoin_le ?_) hx
    rintro z (hz | hz)
    · exact le_of_mem_spec hRh hz
    · rw [Set.mem_singleton_iff.1 hz]; exact hinv0 _ CD.g.2 hg1
  have hinv : ∀ b ∈ CD.D.R, Ph.seminorm b = 1 → b⁻¹ ∈ Rh := fun b hb h1 => by
    by_contra hn
    have := (ch.2 b (hDRh b hb)).2.2 fun hu => hn hu.2.2
    rw [h1] at this; exact lt_irrefl _ this
  have hle : R₁ ≤ Subalgebra.comap TD.ι Rh := by
    obtain ⟨q, hq, rfl⟩ := hR₁
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hDRh _ (ReductionModUniformizer.embedding_coe_mem CD ⟨x, hx⟩)
    · have hbU : IsUnitIn (localizationAt CD.zc.A q) (b : KV) :=
        ⟨Algebra.subset_adjoin (Or.inl b.2), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb,
          Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt CD.zc.A q hb⟩
      have hb1 : P.seminorm (b : KV) = 1 := by
        have h2 := c₁.2 (b : KV) (Algebra.subset_adjoin (Or.inl b.2))
        exact le_antisymm h2.1 (not_lt.1 fun h => h2.2.1 h hbU)
      rw [seminorm_eq_seminorm_map_of_restriction hR (hzc _ b.2)] at hb1
      show TD.ι ((b : KV)⁻¹) ∈ Rh
      rw [map_inv₀]
      exact hinv _ (ReductionModUniformizer.embedding_coe_mem CD b) hb1
  have hle' : ∀ x ∈ R₁, TD.ι x ∈ Rh := fun x hx => hle hx
  have hnon : ∀ x ∈ nonUnitsIn R₁, TD.ι x ∈ nonUnitsIn Rh := by
    rintro x ⟨hx, hnu⟩
    have hlt := (c₁.2 x hx).2.2 hnu
    rw [seminorm_eq_seminorm_map_of_restriction hR (c₁.1 hx)] at hlt
    exact ⟨hle' x hx, fun hu => (ch.2 _ (hle' x hx)).2.1 hlt hu⟩
  have E := (h6 Rh hRhX).symm.trans (h8 Rh hRhX R₁ hR₁X hle' hnon)
  rw [CD.zc.pi R₁ hR₁] at E
  set mX : TD.Kh := ∏ i, TD.coord i ^ TD.α i with hmX
  have hPi : mX = ((CD.D.πR : CD.D.R) : TD.Kh) := (uniformizer_eq_prod_coord_pow CD.D CD.mem).symm
  have hPiR : mX ∈ Rh := hPi ▸ hDRh _ CD.D.πR.2
  have hgR : TD.ι g ∈ Rh := hle' _ (le_of_mem_spec hR₁ (∏ i, CD.zc.xA i ^ CD.zc.C.α i).2)
  have hRhP := ch.1
  have hRh1 : ∀ f ∈ Rh, Ph.seminorm f ≤ 1 := fun f hf => (ch.2 f hf).1
  have b1 : Ph.seminorm (TD.ι g) ≤ Ph.seminorm mX := by
    have hm : TD.ι g ∈ spanIn Rh {mX} := by
      rw [E]; exact Submodule.subset_span ⟨g, Submodule.subset_span rfl, rfl⟩
    exact seminorm_le_of_mem_spanIn hC Ph hRhP hRh1 (Set.singleton_subset_iff.2 (hRhP hPiR)) (seminorm_nonneg hC Ph _)
      (fun t ht => by rw [ht]) _ hm
  have b2 : Ph.seminorm mX ≤ Ph.seminorm (TD.ι g) := by
    have hm : mX ∈ spanIn Rh (TD.ι '' spanIn R₁ {g}) := by rw [← E]; exact Submodule.subset_span rfl
    refine seminorm_le_of_mem_spanIn hC Ph hRhP hRh1 ?_ (seminorm_nonneg hC Ph _) ?_ _ hm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      exact mul_mem (hRhP (hle' _ a.2)) (hRhP hgR)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, seminorm_mul hC Ph (hRhP (hle' _ a.2)) (hRhP hgR)]
      exact mul_le_of_le_one_left (seminorm_nonneg hC Ph _) (hRh1 _ (hle' _ a.2))
  have hgP : g ∈ P.R := hzc _ (∏ i, CD.zc.xA i ^ CD.zc.C.α i).2
  rw [seminorm_eq_seminorm_map_of_restriction hR hgP, le_antisymm b1 b2]

theorem seminorm_le_one_and_monomial_ne_zero_and_lt_one (hC : UntiltFieldIsValued Vp) (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) {Ph : UntiltPoint Vp Λ TD.Kh t} {j : CD.D.S →+* WittVector p O}
    (hL : CD.D.IsChartLift Vp Ph j) {P : UntiltPoint Vp Λ KV t} (hR : IsRestriction TD.ι Ph P) (hzc : ∀ a ∈ CD.zc.A, a ∈ P.R) :
    (∀ a ∈ CD.zc.A, P.seminorm a ≤ 1) ∧ P.seminorm ((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A) : KV) ≠ 0 ∧
      P.seminorm ((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A) : KV) < 1 := by
  obtain ⟨h1, h2⟩ := seminorm_le_one_and_monomial_eq hC CD hL hR hzc
  rw [h2, ← uniformizer_eq_prod_coord_pow CD.D CD.mem]
  exact ⟨h1, seminorm_uniformizer_ne_zero_and_lt_one hC hL⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.RestrictionInTube
