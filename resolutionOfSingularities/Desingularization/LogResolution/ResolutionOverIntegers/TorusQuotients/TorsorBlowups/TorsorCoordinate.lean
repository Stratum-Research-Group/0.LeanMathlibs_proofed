import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.RadicalGenerators
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

variable {k : Type u} [CommRing k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W Vt : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'} {F' : EquivariantBoundaryVariety k K' (j + 1)}
  {mp : IdealSheaf k K'}

theorem torsorCoordinate_mem_boundaryMonoid (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hS : IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp)
    {R' : Subalgebra k K'} (hR' : R' ∈ normalizedBlowup F'.X mp) (hTR : T ∈ R') : T ∈ boundaryMonoid (pullback F'.X F'.π) R' := by
  obtain ⟨m₁, m₂, u, h1, -, -, hA2, hU, -, he⟩ := exists_radicalIn_generators_of_mem_normalizedBlowup hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR'
  have hr : 0 < r := hS.2.2.2.2.2.1
  have hT0 : T ≠ 0 := fun h => hS.2.2.2.2.2.2.2.1.1 (h ▸ isAlgebraic_zero)
  refine ⟨hTR, hT0, h1.trans (radicalIn_subset_of_mem_spanIn (mem_spanIn_singleton.2 ⟨algebraMap K K' m₂ * T ^ (r - 1) * u⁻¹, ?_, ?_⟩))⟩
  · exact mul_mem (mul_mem hA2 (pow_mem hTR _)) hU.2.2
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [he, Nat.add_sub_cancel, pow_succ]; ring

theorem isUnitIn_of_one_mem_radicalIn {L : Type u} [Field L] [Algebra k L] {R : Subalgebra k L} {x : L} (hx : x ∈ R)
    (h : (1 : L) ∈ radicalIn R {x}) : IsUnitIn R x := by
  obtain ⟨-, n, hn⟩ := h
  obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton.1 hn
  rw [one_pow] at hce
  have hx0 : x ≠ 0 := by rintro rfl; rw [mul_zero] at hce; exact one_ne_zero hce
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = c := (eq_inv_of_mul_eq_one_left hce.symm).symm
  rw [this]; exact hc

theorem isUnitIn_torsorCoordinate_of_one_mem_pullback [IsNoetherianRing k] (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k)
    (hS : IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp) {R' : Subalgebra k K'} (hR' : R' ∈ normalizedBlowup F'.X mp)
    (h1 : (1 : K') ∈ pullback F'.X F'.π R') : IsUnitIn R' T := by
  obtain ⟨-, hPt, -⟩ := exists_radiusTorsorChartData_of_mem_normalizedBlowup hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR'
  obtain ⟨m₁, m₂, u, hr1, hr2, hA1, hA2, hU, -, he⟩ := exists_radicalIn_generators_of_mem_normalizedBlowup hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR'
  have hr : 0 < r := hS.2.2.2.2.2.1
  have hT0 : T ≠ 0 := fun h => hS.2.2.2.2.2.2.2.1.1 (h ▸ isAlgebraic_zero)
  have hU1 := isUnitIn_of_one_mem_radicalIn hA1 (hr1 h1)
  have hU2 := isUnitIn_of_one_mem_radicalIn hA2 (hr2 h1)
  have hTr : T ^ r = algebraMap K K' m₁ * u * (algebraMap K K' m₂)⁻¹ := by
    rw [he]; field_simp [hU.2.1, hU2.2.1]
  have hTrU : IsUnitIn R' (T ^ r) := by rw [hTr]; exact NormalAffineChart.IsUnitIn.mul (NormalAffineChart.IsUnitIn.mul hU1 hU) (NormalAffineChart.IsUnitIn.inv hU2)
  have hN := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hPt).2.1
  have hint : ∀ y : K', IsUnitIn R' (y ^ r) → y ∈ R' := fun y hy =>
    hN y (IsIntegral.of_pow hr (isIntegral_algebraMap (R := R') (A := K') (x := ⟨y ^ r, hy.1⟩)))
  refine ⟨hint T hTrU, hT0, hint T⁻¹ ?_⟩
  rw [inv_pow]; exact NormalAffineChart.IsUnitIn.inv hTrU

theorem isLocalToricForm_of_eq_unit_mul {π' : IdealSheaf k K'} {R₀ : Subalgebra k K} {R' : Subalgebra k K'} (hle : mapToExtensionField (K' := K') R₀ ≤ R')
    {M Gh : Set K} (hM : ∀ m ∈ M, ∃ w h, IsUnitIn R₀ w ∧ h ∈ Gh ∧ m = w * h)
    (hML : IsLocalToricForm (mapToExtensionField (K' := K') R₀) ((algebraMap K K') '' M ∪ {T}) π' R') :
    IsLocalToricForm (mapToExtensionField (K' := K') R₀) ((algebraMap K K') '' Gh ∪ {T}) π' R' := by
  have hB : ∀ w : K, w ∈ R₀ → algebraMap K K' w ∈ mapToExtensionField (K' := K') R₀ := fun w hw =>
    Subalgebra.mem_map.2 ⟨w, hw, rfl⟩
  have hUp : ∀ w : K, IsUnitIn R₀ w → IsUnitIn R' (algebraMap K K' w) := fun w hw =>
    ⟨hle (hB w hw.1), (map_ne_zero _).2 hw.2.1, by rw [← map_inv₀]; exact hle (hB _ hw.2.2)⟩
  have hC : ∀ x ∈ Submonoid.closure ((algebraMap K K') '' M ∪ {T}), ∃ w : K, IsUnitIn R₀ w ∧
      ∃ y ∈ Submonoid.closure ((algebraMap K K') '' Gh ∪ {T}), x = algebraMap K K' w * y := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨m, hm, rfl⟩ | hx
      · obtain ⟨w, h, hw, hh, rfl⟩ := hM m hm
        exact ⟨w, hw, _, Submonoid.subset_closure (Or.inl ⟨h, hh, rfl⟩), map_mul _ _ _⟩
      · exact ⟨1, NormalAffineChart.isUnitIn_one _, x, Submonoid.subset_closure (Or.inr hx), by rw [map_one, one_mul]⟩
    | one => exact ⟨1, NormalAffineChart.isUnitIn_one _, 1, one_mem _, by rw [map_one, one_mul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w, hw, a, ha, rfl⟩ := hx
      obtain ⟨w', hw', b, hb, rfl⟩ := hy
      exact ⟨w * w', NormalAffineChart.IsUnitIn.mul hw hw', a * b, mul_mem ha hb, by rw [map_mul]; ring⟩
  have hL : ∀ χ ∈ laurentMonomials ((algebraMap K K') '' M ∪ {T}), ∃ w : K, IsUnitIn R₀ w ∧
      ∃ χ' ∈ laurentMonomials ((algebraMap K K') '' Gh ∪ {T}), χ = algebraMap K K' w * χ' := by
    rintro χ ⟨n, hn, d, hd, hd0, rfl⟩
    obtain ⟨w, hw, a, ha, rfl⟩ := hC n hn
    obtain ⟨w', hw', b, hb, rfl⟩ := hC d hd
    have hb0 : b ≠ 0 := fun h => hd0 (by rw [h, mul_zero])
    refine ⟨w * w'⁻¹, NormalAffineChart.IsUnitIn.mul hw (NormalAffineChart.IsUnitIn.inv hw'), a / b, ⟨a, ha, b, hb, hb0, rfl⟩, ?_⟩
    have hw0 : algebraMap K K' w' ≠ 0 := (map_ne_zero _).2 hw'.2.1
    rw [map_mul, map_inv₀]; field_simp
  have hG : adjoinLaurentMonomials (mapToExtensionField (K' := K') R₀) ((algebraMap K K') '' M ∪ {T}) R' ≤
      adjoinLaurentMonomials (mapToExtensionField (K' := K') R₀) ((algebraMap K K') '' Gh ∪ {T}) R' := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨hxL, hxR⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · obtain ⟨w, hw, χ', hχ', rfl⟩ := hL x hxL
      have hχR : χ' ∈ R' := by
        have : χ' = algebraMap K K' w⁻¹ * (algebraMap K K' w * χ') := by
          rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hw.2.1), one_mul]
        rw [this]; exact mul_mem (hle (hB _ hw.2.2)) hxR
      exact mul_mem (Algebra.subset_adjoin (Or.inl (hB w hw.1))) (Algebra.subset_adjoin (Or.inr ⟨hχ', hχR⟩))
  refine ⟨fun f hf => ?_, fun m hm => ?_⟩
  · obtain ⟨s, hs, t, ht, htU, rfl⟩ := hML.1 f hf
    exact ⟨s, hG hs, t, hG ht, htU, rfl⟩
  · obtain ⟨u, χ, hu, hχ, rfl⟩ := hML.2 m hm
    obtain ⟨w, hw, χ', hχ', rfl⟩ := hL χ hχ
    exact ⟨u * algebraMap K K' w, χ', NormalAffineChart.IsUnitIn.mul hu (hUp w hw), hχ', by ring⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
