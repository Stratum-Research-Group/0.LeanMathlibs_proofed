import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TwoChartsCommonLocalization
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem coord_ne_zero (TD : TiltProductData Vp Λ kb red KV t j FV) (i : Fin TD.r) : TD.coord i ≠ 0 := by
  obtain ⟨-, -, -, -, -, h5, h6, -, -, -, -, h13, -, h15, -⟩ := TD.clauses
  intro hX
  have hsub : spec TD.AA ⊆ TD.T.F.X := h15 ▸ le_rfl
  obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hS⟩ := TD.T.F.idl TD.AA h13 hsub
  have hb : (⊥ : Ideal TD.AA).IsPrime := Ideal.isPrime_bot
  have hR0 : localizationAt TD.AA ⊥ ∈ spec TD.AA := ⟨⊥, hb, rfl⟩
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

variable {C₁ C₂ : TiltChart TD ek} {R : Subalgebra kb TD.Kb} {T : R}

noncomputable def torsorCoord (C : TiltChart TD ek) (k : Fin TD.r) : TD.Kh :=
  if k ∈ C.P.I then ((C.P.lam k : C.D.R) : TD.Kh) else TD.coord k

theorem coordFactor_mem_commonLocalization (C : TiltChart TD ek) (hle : C.D.R ≤ commonLocalization C₁ C₂) (k : Fin TD.r) : torsorCoord C k ∈ commonLocalization C₁ C₂ := by
  unfold torsorCoord; split_ifs
  · exact hle (C.P.lam k).2
  · exact chartAlgebra_le_commonLocalization C₁ C₂ (coord_mem_and_tiltCoord_mem TD k).1

theorem label_of_mem_matchedSet (C : TiltChart TD ek) (k : Fin TD.r) (hk : k ∈ C.P.I) : C.P.componentLabel k = Sum.inl (C.P.μ ⟨k, hk⟩) := by
  simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_pos hk]

theorem label_of_not_mem_matchedSet (C : TiltChart TD ek) (k : Fin TD.r) (hk : k ∉ C.P.I) :
    C.P.componentLabel k = Sum.inr (Fintype.equivFin _ ⟨k, hk⟩) := by
  simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_neg hk]

theorem torsorAlgebraToResidueQuotient_label (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) (hle : C.D.R ≤ commonLocalization C₁ C₂) (k : Fin TD.r) :
    torsorAlgebraToResidueQuotient H C hC (torsorVar p C.zc.C C.P.J C.P.numUnmatched (C.P.componentLabel k)) = awayProductToQuotient H ⟨torsorCoord C k, coordFactor_mem_commonLocalization C hle k⟩ := by
  by_cases hk : k ∈ C.P.I
  · rw [label_of_mem_matchedSet C k hk, torsorAlgebraToResidueQuotient_matched H C hC hle k hk]
    congr 1; exact Subtype.ext (by simp [torsorCoord, hk])
  · rw [label_of_not_mem_matchedSet C k hk, torsorAlgebraToResidueQuotient_unmatched H C hC k hk]
    congr 1; exact Subtype.ext (by simp [torsorCoord, hk])

theorem embedding_mul_coordFactor (C : TiltChart TD ek) (k : Fin TD.r) : TD.ι (componentEquation C.zc C.P.J C.P.componentLabel k) * torsorCoord C k = TD.coord k := by
  by_cases hk : k ∈ C.P.I
  · have e : componentEquation C.zc C.P.J C.P.componentLabel k = ((C.zc.xA (C.P.μ ⟨k, hk⟩).1 : C.zc.A) : KV) := by
      unfold componentEquation; rw [label_of_mem_matchedSet C k hk]
    obtain ⟨hu, hx, -⟩ := C.P.hlam k hk
    have hne : ((C.P.lam k : C.D.R) : TD.Kh) ≠ 0 := fun h0 => by
      have := hu.map (C.D.R.val); simp [h0] at this
    rw [e, hx, torsorCoord, if_pos hk, div_mul_cancel₀ _ hne]
  · have e : componentEquation C.zc C.P.J C.P.componentLabel k = 1 := by
      unfold componentEquation; rw [label_of_not_mem_matchedSet C k hk]
    rw [e, map_one, one_mul, torsorCoord, if_neg hk]

theorem torsorAlgebraToResidueQuotient_ofSubalgebra_mul_eq (H : TwoChartsAtPoint C₁ C₂ R T) : ∀ s₁ d₁ s₂ d₂, chartElement C₁.zc s₁ * chartElement C₂.zc d₂ = chartElement C₂.zc s₂ * chartElement C₁.zc d₁ →
    torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (ofChartAlgebra p C₁.zc C₁.P.J C₁.P.numUnmatched s₁) * torsorAlgebraToResidueQuotient H C₂ H.tiltAffineRing_right_le (ofChartAlgebra p C₂.zc C₂.P.J C₂.P.numUnmatched d₂) =
      torsorAlgebraToResidueQuotient H C₂ H.tiltAffineRing_right_le (ofChartAlgebra p C₂.zc C₂.P.J C₂.P.numUnmatched s₂) * torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (ofChartAlgebra p C₁.zc C₁.P.J C₁.P.numUnmatched d₁) := by
  intro s₁ d₁ s₂ d₂ h
  rw [torsorAlgebraToResidueQuotient_ofSubalgebra H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂), torsorAlgebraToResidueQuotient_ofSubalgebra H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂), torsorAlgebraToResidueQuotient_ofSubalgebra H C₂ H.tiltAffineRing_right_le (affineRing_right_le_commonLocalization C₁ C₂),
    torsorAlgebraToResidueQuotient_ofSubalgebra H C₂ H.tiltAffineRing_right_le (affineRing_right_le_commonLocalization C₁ C₂), ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [MulMemClass.coe_mul]
  rw [← map_mul, ← map_mul]
  exact congrArg TD.ι h

theorem torsorAlgebraToResidueQuotient_label_mul_eq (H : TwoChartsAtPoint C₁ C₂ R T) : ∀ k s₁ d₁, chartElement C₁.zc s₁ * componentEquation C₂.zc C₂.P.J C₂.P.componentLabel k = componentEquation C₁.zc C₁.P.J C₁.P.componentLabel k * chartElement C₁.zc d₁ →
    torsorAlgebraToResidueQuotient H C₂ H.tiltAffineRing_right_le (torsorVar p C₂.zc.C C₂.P.J C₂.P.numUnmatched (C₂.P.componentLabel k)) * torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (ofChartAlgebra p C₁.zc C₁.P.J C₁.P.numUnmatched d₁) =
      torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (torsorVar p C₁.zc.C C₁.P.J C₁.P.numUnmatched (C₁.P.componentLabel k)) * torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (ofChartAlgebra p C₁.zc C₁.P.J C₁.P.numUnmatched s₁) := by
  intro k s₁ d₁ h
  rw [torsorAlgebraToResidueQuotient_label H C₂ H.tiltAffineRing_right_le (affineRing_right_le_commonLocalization C₁ C₂), torsorAlgebraToResidueQuotient_label H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂), torsorAlgebraToResidueQuotient_ofSubalgebra H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂),
    torsorAlgebraToResidueQuotient_ofSubalgebra H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂), ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [MulMemClass.coe_mul]
  have e := congrArg TD.ι h
  simp only [map_mul] at e
  have h1 := embedding_mul_coordFactor C₁ k
  have h2 := embedding_mul_coordFactor C₂ k
  apply mul_left_cancel₀ (coord_ne_zero TD k)
  unfold chartElement at e
  linear_combination (-(torsorCoord C₂ k * TD.ι (d₁ : KV))) * h1 +
    (torsorCoord C₁ k * TD.ι (s₁ : KV)) * h2 - torsorCoord C₁ k * torsorCoord C₂ k * e

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization
