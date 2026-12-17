import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ComapOfLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {Λ Kh : Type u} [CommRing Λ] [Field Kh] [Algebra Λ Kh]

theorem exists_mul_pow_mem_of_mem_adjoin {L : Subalgebra Λ Kh} {D : Kh} (hD : D ∈ L) {S : Set Kh}
    (hS : ∀ s ∈ S, ∃ N : ℕ, s * D ^ N ∈ L) {y : Kh} (hy : y ∈ Algebra.adjoin Λ S) : ∃ N : ℕ, y * D ^ N ∈ L := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact L.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      have e : (x + y) * D ^ (a + b) = (x * D ^ a) * D ^ b + (y * D ^ b) * D ^ a := by ring
      rw [e]
      exact L.add_mem (L.mul_mem ha (L.pow_mem hD b)) (L.mul_mem hb (L.pow_mem hD a))
  | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      have e : (x * y) * D ^ (a + b) = (x * D ^ a) * (y * D ^ b) := by ring
      rw [e]
      exact L.mul_mem ha hb

end

section
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh]

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct in
theorem comapBase_mem_of_isZariskiLocallyProduct {X : PointSpace Λ K} {X' : PointSpace Λ Kh} (hLocallyProduct : IsZariskiLocallyProduct X X') :
    ∀ R' ∈ X', (comapBase R' : Subalgebra Λ K) ∈ X := by
  classical
  intro R' hR'
  obtain ⟨Ach, e₁, e₂, z, h, -, hAX, hz, hh, hh0, hR'B, -⟩ := hLocallyProduct R' hR'
  apply hAX
  set S0 : Set Kh := (mapToExtensionField (K' := Kh) Ach : Set Kh) ∪ Set.range z ∪
    {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} with hS0
  set B' : Subalgebra Λ Kh := Algebra.adjoin Λ (S0 ∪ {h⁻¹}) with hB'
  obtain ⟨Q, hQ, rfl⟩ := hR'B
  have hzL : ∀ i, z i ∈ adjoinCoords Ach z := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hz0 : ∀ i, z i ≠ 0 := fun i => hz.ne_zero i
  set M : Kh := ∏ i : Fin e₁, z (Fin.castAdd e₂ i) with hM
  have hML : M ∈ adjoinCoords Ach z := prod_mem fun i _ => hzL _
  have hZinv : ∀ i : Fin e₁, (z (Fin.castAdd e₂ i))⁻¹ * M ∈ adjoinCoords Ach z := by
    intro i
    rw [hM, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), inv_mul_cancel_left₀ (hz0 _)]
    exact prod_mem fun j _ => hzL _
  have hupL : ∀ s ∈ (mapToExtensionField (K' := Kh) Ach : Set Kh), s ∈ adjoinCoords Ach z := fun s hs => Algebra.subset_adjoin (Or.inl hs)
  obtain ⟨N₀, hN₀⟩ := exists_mul_pow_mem_of_mem_adjoin hML (S := S0) (by
    rintro s ((hs | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hupL s hs⟩
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hzL i⟩
    · exact ⟨1, by rw [pow_one]; exact hZinv i⟩) hh
  set D : Kh := h * M ^ N₀ * M with hDdef
  have hDL : D ∈ adjoinCoords Ach z := (adjoinCoords Ach z).mul_mem hN₀ hML
  have hrepB : ∀ y ∈ B', ∃ N : ℕ, y * D ^ N ∈ adjoinCoords Ach z := by
    intro y hy
    refine exists_mul_pow_mem_of_mem_adjoin hDL ?_ hy
    rintro s (((hs | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hs)
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hupL s hs⟩
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hzL i⟩
    · refine ⟨1, ?_⟩
      have e : (z (Fin.castAdd e₂ i))⁻¹ * D ^ 1 = ((z (Fin.castAdd e₂ i))⁻¹ * M) * (h * M ^ N₀) := by
        rw [hDdef]; ring
      rw [e]; exact (adjoinCoords Ach z).mul_mem (hZinv i) hN₀
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      refine ⟨1, ?_⟩
      have e : h⁻¹ * D ^ 1 = M ^ N₀ * M := by rw [hDdef]; field_simp
      rw [e]; exact (adjoinCoords Ach z).mul_mem ((adjoinCoords Ach z).pow_mem hML _) hML
  have hAdjoinLe : adjoinCoords Ach z ≤ B' := Algebra.adjoin_mono (fun s hs => Or.inl (Or.inl hs))
  have hS0B : Algebra.adjoin Λ S0 ≤ B' := Algebra.adjoin_mono (fun s hs => Or.inl hs)
  have hU : ∀ x : Kh, x ∈ B' → x ≠ 0 → x⁻¹ ∈ B' → IsUnitIn (localizationAt B' Q) x := fun x h1 h2 h3 =>
    ⟨le_localizationAt B' Q h1, h2, le_localizationAt B' Q h3⟩
  have hhU : IsUnitIn (localizationAt B' Q) h :=
    hU h (hS0B hh) hh0 (Algebra.subset_adjoin (Or.inr rfl))
  have hzU : ∀ i : Fin e₁, IsUnitIn (localizationAt B' Q) (z (Fin.castAdd e₂ i)) := fun i =>
    hU _ (hAdjoinLe (hzL _)) (hz0 _) (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hMUnit : IsUnitIn (localizationAt B' Q) M := by
    rw [hM]
    induction (Finset.univ : Finset (Fin e₁)) using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact ⟨(localizationAt B' Q).one_mem, one_ne_zero, by rw [inv_one]; exact (localizationAt B' Q).one_mem⟩
    | insert a s ha ih => rw [Finset.prod_insert ha]; exact isUnitIn_mul (hzU a) ih
  have hDU : IsUnitIn (localizationAt B' Q) D := isUnitIn_mul (isUnitIn_mul hhU (isUnitIn_pow hMUnit _)) hMUnit
  refine comapBase_localizationAt_mem_spec Ach z hz hQ hAdjoinLe (fun f hf => ?_)
  obtain ⟨β, σ, hσ, rfl⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hQ).1 hf
  obtain ⟨N1, h1⟩ := hrepB β β.2
  obtain ⟨N2, h2⟩ := hrepB σ σ.2
  have hb' : (β : Kh) * D ^ (N1 + N2) ∈ adjoinCoords Ach z := by
    rw [pow_add, ← mul_assoc]; exact (adjoinCoords Ach z).mul_mem h1 ((adjoinCoords Ach z).pow_mem hDL _)
  have hc' : (σ : Kh) * D ^ (N1 + N2) ∈ adjoinCoords Ach z := by
    rw [pow_add, mul_comm (D ^ N1), ← mul_assoc]; exact (adjoinCoords Ach z).mul_mem h2 ((adjoinCoords Ach z).pow_mem hDL _)
  obtain ⟨mb, hmb⟩ := exists_mvPolynomialEvalCoords_eq_of_mem Ach z hb'
  obtain ⟨mc, hmc⟩ := exists_mvPolynomialEvalCoords_eq_of_mem Ach z hc'
  have hσ0 : (σ : Kh) ≠ 0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hσ
  refine ⟨mb, mc, ?_, ?_⟩
  · rw [hmb, hmc]; field_simp
  · rw [hmc]; exact isUnitIn_mul (NormalizedBlowupLocalization.isUnitIn_localizationAt hσ) (isUnitIn_pow hDU _)

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
