import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SectionLiftConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CompatibleSectionLifts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

theorem mk_eq_mk_of_sub_mul_unit_pow_eq_mul {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY] {R : Subalgebra kb KY} (πR z w h c : R)
    (n : ℕ) (hu : IsUnit h) (e : (z - w) * h ^ n = πR * c) :
    Ideal.Quotient.mk (Ideal.span {πR}) z = Ideal.Quotient.mk _ w := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  obtain ⟨v, hv⟩ := hu.pow n
  refine ⟨c * ↑v⁻¹, ?_⟩
  calc z - w = (z - w) * h ^ n * ↑v⁻¹ := by rw [← hv, mul_assoc, Units.mul_inv, mul_one]
    _ = πR * (c * ↑v⁻¹) := by rw [e, mul_assoc]

section
variable {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh]
    [Field kb] [Field Kb] [Algebra kb Kb] {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)}
    {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {p : ℕ} [Fact p.Prime] {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb}
    {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}

theorem componentLabel_of_mem_matchedSet (P : ProductDoubleChartOverData F FGh ι X D zc) (k : Fin r) (hk : k ∈ P.I) : P.componentLabel k = Sum.inl (P.μ ⟨k, hk⟩) := by
  simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl, hk]

theorem componentLabel_of_not_mem_matchedSet (P : ProductDoubleChartOverData F FGh ι X D zc) (k : Fin r) (hk : k ∉ P.I) :
    P.componentLabel k = Sum.inr (Fintype.equivFin _ ⟨k, hk⟩) := by
  simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl, hk]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j} {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t j FV}

theorem exists_sub_mul_pow_eq_of_correspondModUniformizer (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus Vp Λ kb) {g : TD.AA} {hb : TD.AAb}
    (hκ : TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb) (hb0 : (hb : TD.Kb) ≠ 0) (g0 : (g : TD.Kh) ≠ 0)
    {x₁ x₂ y₁ y₂ : TD.Kh} {a₁ a₂ b₁ b₂ : TD.Kb} (h1 : CorrespondModUniformizer TD g hb x₁ a₁) (h2 : CorrespondModUniformizer TD g hb x₂ a₂)
    (h3 : CorrespondModUniformizer TD g hb y₁ b₁) (h4 : CorrespondModUniformizer TD g hb y₂ b₂) (he : x₁ * x₂ = y₁ * y₂) :
    ∃ (n : ℕ) (c : TD.AAb), (a₁ * a₂ - b₁ * b₂) * (hb : TD.Kb) ^ n = (∏ i, TD.tiltCoord i ^ TD.α i) * (c : TD.Kb) := by
  obtain ⟨hmul, -, -, huniq, -⟩ := hK red t FV TD g g hb hb hκ hκ hb0 g0
  have c1 := hmul _ _ _ _ h1 h2
  rw [he] at c1
  exact huniq _ _ _ c1 (hmul _ _ _ _ h3 h4)

theorem correspondModUniformizer_mul_right (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus Vp Λ kb) {g g' : TD.AA} {hb hb' : TD.AAb}
    (hκ : TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb)
    (hκ' : TD.residueEquiv (Ideal.Quotient.mk _ g') = Ideal.Quotient.mk _ hb') (hb0 : (hb : TD.Kb) ≠ 0) (g0 : (g : TD.Kh) ≠ 0)
    {x : TD.Kh} {xb : TD.Kb} (h : CorrespondModUniformizer TD g hb x xb) : CorrespondModUniformizer TD (g * g') (hb * hb') x xb :=
  (hK red t FV TD g g' hb hb' hκ hκ' hb0 g0).2.1 x xb h

theorem correspondModUniformizer_mul_left (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus Vp Λ kb) {g g' : TD.AA} {hb hb' : TD.AAb}
    (hκ : TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb)
    (hκ' : TD.residueEquiv (Ideal.Quotient.mk _ g') = Ideal.Quotient.mk _ hb') (hb0' : (hb' : TD.Kb) ≠ 0)
    (g0' : (g' : TD.Kh) ≠ 0) {x : TD.Kh} {xb : TD.Kb} (h : CorrespondModUniformizer TD g' hb' x xb) : CorrespondModUniformizer TD (g * g') (hb * hb') x xb := by
  rw [mul_comm g, mul_comm hb]
  exact (hK red t FV TD g' g hb' hb hκ' hκ hb0' g0').2.1 x xb h

theorem residueEquiv_mk_mul {g g' : TD.AA} {hb hb' : TD.AAb}
    (hκ : TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb)
    (hκ' : TD.residueEquiv (Ideal.Quotient.mk _ g') = Ideal.Quotient.mk _ hb') :
    TD.residueEquiv (Ideal.Quotient.mk _ (g * g')) = Ideal.Quotient.mk _ (hb * hb') := by
  rw [map_mul, map_mul, hκ, hκ', map_mul]

theorem tiltCoord_mem_tiltChartAlgebra (k : Fin TD.r) : TD.tiltCoord k ∈ TD.AAb :=
  (TD.XbA k).2
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j} {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t j FV}
  {ek : IsSurjectiveReductionWithKernel p red t} (CD : TiltChart TD ek)

theorem embedding_mem_affineRing (a : CD.zc.A) : TD.ι (a : KV) ∈ CD.D.R := by
  have hB : TD.ι (a : KV) ∈ CD.P.B₀ := by
    rw [CD.P.hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, trivial, rfl⟩)))
  rw [CD.P.hR]; exact Algebra.subset_adjoin (Or.inl hB)

theorem exists_correspondModUniformizer (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus Vp Λ kb) {x : TD.Kh} (hx : x ∈ CD.D.R) :
    ∃ xb : CD.D.Rb, CorrespondModUniformizer TD CD.g CD.hb x xb := by
  have hx' : x ∈ adjoinInverse TD.AA (CD.g : TD.Kh) := by rw [← CD.hR]; exact hx
  obtain ⟨xb, hxb, hc⟩ := (hK red t FV TD CD.g CD.g CD.hb CD.hb CD.hκ CD.hκ CD.hb_ne CD.g_ne).2.2.1 x hx'
  have hxb' : xb ∈ CD.D.Rb := by rw [CD.hRb]; exact hxb
  exact ⟨⟨xb, hxb'⟩, hc⟩

theorem coe_mem_tiltAffineRing (c : TD.AAb) : (c : TD.Kb) ∈ CD.D.Rb := by
  rw [CD.hRb]; exact Algebra.subset_adjoin (Or.inl c.2)

theorem inv_tiltDenominator_mem_tiltAffineRing : (CD.hb : TD.Kb)⁻¹ ∈ CD.D.Rb := by
  rw [CD.hRb]; exact Algebra.subset_adjoin (Or.inr rfl)

theorem exists_correspondModUniformizer_componentEquation_mul (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus Vp Λ kb) (k : Fin TD.r) :
    ∃ (Lk : TD.Kh) (Lb : CD.D.Rb), CorrespondModUniformizer TD CD.g CD.hb Lk Lb ∧
      TD.ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation CD.zc CD.P.J CD.P.componentLabel k) * Lk = TD.coord k ∧
      CD.q (torsorVar p CD.zc.C CD.P.J CD.P.numUnmatched (CD.P.componentLabel k)) = Ideal.Quotient.mk _ Lb := by
  by_cases hk : k ∈ CD.P.I
  · obtain ⟨xb, hc⟩ := exists_correspondModUniformizer CD hK (CD.P.lam k).2
    refine ⟨_, xb, hc, ?_, ?_⟩
    · have hne : ((CD.P.lam k : CD.D.R) : TD.Kh) ≠ 0 := by
        intro h
        exact (CD.P.hlam k hk).1.ne_zero (by exact_mod_cast h)
      have hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation CD.zc CD.P.J CD.P.componentLabel k = (CD.zc.xA (CD.P.μ ⟨k, hk⟩).1 : KV) := by
        simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation, componentLabel_of_mem_matchedSet CD.P k hk]
      rw [hx, (CD.P.hlam k hk).2.1, div_mul_cancel₀ _ hne]
    · rw [componentLabel_of_mem_matchedSet CD.P k hk]; exact CD.q_lam k hk xb hc
  · have hc := (hK red t FV TD CD.g CD.g CD.hb CD.hb CD.hκ CD.hκ CD.hb_ne CD.g_ne).2.2.2.2 k
    refine ⟨TD.coord k, ⟨TD.tiltCoord k, coe_mem_tiltAffineRing CD ⟨_, tiltCoord_mem_tiltChartAlgebra k⟩⟩, hc, ?_, ?_⟩
    · have hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation CD.zc CD.P.J CD.P.componentLabel k = 1 := by simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation, componentLabel_of_not_mem_matchedSet CD.P k hk]
      rw [hx, map_one, one_mul]
    · rw [componentLabel_of_not_mem_matchedSet CD.P k hk]; exact CD.q_X k hk _ rfl

theorem coord_ne_zero (TD : TiltProductData Vp Λ kb red KV t j FV) (i : Fin TD.r) : TD.coord i ≠ 0 := by
  obtain ⟨-, -, -, -, -, h5, h6, -, -, -, -, h13, -, h15, -⟩ := TD.clauses
  intro hX
  have hsub : spec TD.AA ⊆ TD.T.F.X := h15 ▸ le_rfl
  obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hS⟩ := TD.T.F.idl TD.AA h13 hsub
  have hR0 : localizationAt TD.AA ⊥ ∈ spec TD.AA := ⟨⊥, Ideal.isPrime_bot, rfl⟩
  have h1 : f ∈ TD.T.F.π (localizationAt TD.AA ⊥) := by
    rw [hS _ hR0]; exact Submodule.subset_span hfS
  have h2 : f ∈ pullback TD.T.F.X TD.T.F.π (localizationAt TD.AA ⊥) :=
    Submodule.subset_span ⟨_, hsub hR0, ⟨le_rfl, subset_rfl⟩, h1⟩
  rw [h6 _ (hsub hR0)] at h2
  have h0 : ∏ i, TD.coord i ^ TD.α i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hX]; exact zero_pow (by have := h5 i; omega))
  rw [h0] at h2
  change f ∈ (Submodule.span _ {(0 : TD.Kh)} : Set TD.Kh) at h2
  rw [Submodule.span_singleton_eq_bot.2 rfl] at h2
  exact hf0 h2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CompatibleSectionLifts
