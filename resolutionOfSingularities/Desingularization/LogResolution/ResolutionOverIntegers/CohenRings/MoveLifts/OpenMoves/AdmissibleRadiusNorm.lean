import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ValueProduct

theorem hasValue_unique (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    {f : K} {c c' : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c') : c = c' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  apply IsFractionRing.injective O (FractionRing O)
  rw [← hm, ← hm']

theorem hasValue_prod (Vp : PerfectCompleteValuation p O) {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    {ι : Type*} [Fintype ι] (f : ι → K) (c : ι → O) (n : ι → ℕ) (h : ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (f a) (c a)) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (∏ a, f a ^ n a) (∏ a, c a ^ n a) := by
  choose hm hv using h
  let g : ι → ζ.R := fun a => ⟨f a, hm a⟩
  have hg : ((∏ a, g a ^ n a : ζ.R) : K) = ∏ a, f a ^ n a := by
    simp [g]
  refine ⟨hg ▸ (∏ a, g a ^ n a).2, ?_⟩
  have : (⟨∏ a, f a ^ n a, hg ▸ (∏ a, g a ^ n a).2⟩ : ζ.R) = ∏ a, g a ^ n a := Subtype.ext hg.symm
  rw [this, map_prod, map_prod]
  simp only [map_pow]
  exact Finset.prod_congr rfl (fun a _ => by rw [hv a])

end ValueProduct

theorem radiusNormPowEqVarpiOfAdmissible (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : RadiusNormPowEqVarpiOfAdmissible Vp Λ kb := by
  intro red mt tl KV _ _ j F V Tv r₀ om I i ζ ξ ξe t P j' τ₀ hlift hAdm hX hoff hξe hT
  obtain ⟨γ, hγ, hTe⟩ := I.prod.T_eq
  set c : Fin I.D.r → O := fun a => Sum.elim (fun l => ξ l.1) ξe (I.lab i a) with hc
  have hT' : I.D.T = ∏ b : Fin I.tiltData.r, I.D.X (Fin.cast I.prod.r_eq.symm b) ^ γ b := by
    rw [hTe, map_prod]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    rw [map_pow, I.prod.X_eq]
    simp
  have hv : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 I.D.T (∏ b : Fin I.tiltData.r, c (Fin.cast I.prod.r_eq.symm b) ^ γ b) := by
    rw [hT']
    exact ValueProduct.hasValue_prod Vp ζ.1 _ _ _ (fun b => hX _)
  have ht : t = ∏ b : Fin I.tiltData.r, c (Fin.cast I.prod.r_eq.symm b) ^ γ b := ValueProduct.hasValue_unique Vp ζ.1 hT hv
  have h1 : Vp.v t ^ r₀ = ∏ a : Fin I.D.r, Vp.v (c a) ^ I.tiltData.α (Fin.cast I.prod.r_eq a) := by
    rw [ht, map_prod, ← Finset.prod_pow]
    refine Fintype.prod_equiv (finCongr I.prod.r_eq.symm) _ _ (fun b => ?_)
    simp only [map_pow, ← pow_mul, finCongr_apply, hγ, I.r₀_eq]
    simp [mul_comm]
  rw [h1, Fintype.prod_equiv (I.lab i) _ (fun s => Vp.v (Sum.elim (fun l => ξ l.1) ξe s) ^
      I.tiltData.α (Fin.cast I.prod.r_eq ((I.lab i).symm s))) (fun a => by simp [hc]),
    Fintype.prod_sum_type]
  have hR : ∏ e : Fin (I.r' i), Vp.v (Sum.elim (fun l : ↥(I.J i) => ξ l.1) ξe (Sum.inr e)) ^
      I.tiltData.α (Fin.cast I.prod.r_eq ((I.lab i).symm (Sum.inr e))) = 1 :=
    Finset.prod_eq_one (fun e _ => by simp [hξe e])
  rw [hR, mul_one, admissibleMonomial, map_prod]
  have hsub : ∏ l, Vp.v (ξ l ^ (I.zc i).C.α l) = ∏ l ∈ I.J i, Vp.v (ξ l ^ (I.zc i).C.α l) := by
    refine (Finset.prod_subset (Finset.subset_univ _) (fun l _ hl => ?_)).symm
    simp [hoff l hl]
  rw [hsub, ← Finset.prod_coe_sort (I.J i) (fun l => Vp.v (ξ l ^ (I.zc i).C.α l))]
  refine Finset.prod_congr rfl (fun l _ => ?_)
  by_cases hl1 : Vp.v (τ₀ l.1) < 1
  · rw [map_pow, I.αJ' i l.1 l.2 P j' τ₀ hlift hl1]
    simp
  · have h1 : Vp.v (ξ l.1) = 1 := by
      rw [hAdm l.1 (I.hJ i l.2)]
      exact le_antisymm (Vp.le_one _) (not_lt.mp hl1)
    simp [h1]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
