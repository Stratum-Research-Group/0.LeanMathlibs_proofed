import Desingularization.FunctorialResolution.PluckerQuotient.WeightTorus
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.PluckerCoordinates Desingularization.FunctorialResolution.OrbitSeparation Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r n dl : ℕ}
  {ρW : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k)}
  {Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)} {N : ℕ} {a : R}

abbrev translatedKernel (ρW : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k))
    (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)) {D : Type u} [CommRing D] [Algebra k D]
    (σ : R →ₐ[k] D) (g : GL (Fin r) D) : Matrix (Fin n) (Fin dl) D :=
  evaluateRepresentation ρW g⁻¹ 1 * (kernelAtIdentity Kmat).map σ

lemma map_rowMinor_algHom {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (A : Matrix (Fin n) (Fin dl) R)
    (s : Fin dl → Fin n) : σ (rowMinor A s) = rowMinor (A.map σ) s := by
  exact map_rowMinor σ.toRingHom A s

lemma columnSpan_mul {D : Type u} [CommRing D] (M : Matrix (Fin n) (Fin n) D) (A : Matrix (Fin n) (Fin dl) D) :
    OrbitSeparation.columnSpan (M * A) = (OrbitSeparation.columnSpan A).map M.mulVecLin := by
  unfold OrbitSeparation.columnSpan
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

def IsColumnSpanEquivariant (ρW : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k))
    (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)) (N : ℕ) (a : R) : Prop :=
  ∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g₀ : GL (Fin r) D), IsUnit (σ a) →
    OrbitSeparation.columnSpan (evaluateTwisted Kmat N σ (g * g₀⁻¹)) = (OrbitSeparation.columnSpan (evaluateTwisted Kmat N σ g)).map (evaluateRepresentation ρW g₀ 1).mulVecLin

def HasLeftInverse (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)) (N : ℕ) (a : R) (k : Type u) [Field k]
    [Algebra k R] : Prop :=
  ∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D), IsUnit (σ a) →
    ∃ Linv : Matrix (Fin dl) (Fin n) D, Linv * evaluateTwisted Kmat N σ g = 1

lemma columnSpan_evaluateTwisted (h3 : IsColumnSpanEquivariant ρW Kmat N a) {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D)
    (ha : IsUnit (σ a)) (g : GL (Fin r) D) : OrbitSeparation.columnSpan (evaluateTwisted Kmat N σ g) = OrbitSeparation.columnSpan (translatedKernel ρW Kmat σ g) := by
  have h := h3 D σ 1 g⁻¹ ha
  rw [one_mul, inv_inv, evaluateTwisted_one] at h
  rw [h]
  exact (columnSpan_mul _ _).symm

lemma evaluateRepresentation_mul_inv (hW : IsDiagonalPreservingRepresentation ρW) {D : Type u} [CommRing D] [Algebra k D] (g : GL (Fin r) D) (u : Dˣ) :
    evaluateRepresentation ρW g u * evaluateRepresentation ρW g⁻¹ u⁻¹ = 1 := by
  obtain ⟨h1, hmul, -⟩ := hW D
  rw [← hmul, mul_inv_cancel, mul_inv_cancel, h1]

lemma exists_left_inverse_translatedKernel (hW : IsDiagonalPreservingRepresentation ρW) (h1 : HasLeftInverse Kmat N a k) {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D)
    (ha : IsUnit (σ a)) (g : GL (Fin r) D) : ∃ B : Matrix (Fin dl) (Fin n) D, B * translatedKernel ρW Kmat σ g = 1 := by
  obtain ⟨L, hL⟩ := h1 D σ 1 ha
  rw [evaluateTwisted_one] at hL
  refine ⟨L * evaluateRepresentation ρW g 1, ?_⟩
  have hg := evaluateRepresentation_mul_inv hW g 1
  rw [inv_one] at hg
  show L * evaluateRepresentation ρW g 1 * (evaluateRepresentation ρW g⁻¹ 1 * (kernelAtIdentity Kmat).map σ) = 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (evaluateRepresentation ρW g 1), hg, Matrix.one_mul, hL]

lemma exists_arrow_of_pluckerPoint_proportional (hW : IsDiagonalPreservingRepresentation ρW) (h1 : HasLeftInverse Kmat N a k) (h3 : IsColumnSpanEquivariant ρW Kmat N a) {I : Ideal (FrameGroupoidRing k R r)}
    (h2 : ∀ (D : Type u) [CommRing D] [Algebra k D] (σ σ' : R →ₐ[k] D) (g g' : GL (Fin r) D),
        IsUnit (σ a) → IsUnit (σ' a) →
        (OrbitSeparation.columnSpan (evaluateTwisted Kmat N σ g) = OrbitSeparation.columnSpan (evaluateTwisted Kmat N σ' g') ↔
          ∃ x : FrameGroupoidRing k R r →ₐ[k] D, IsPointOf (separablePart k R r I) x.toRingHom ∧ pointSource x.toRingHom = σ.toRingHom ∧
            pointTarget x.toRingHom = σ'.toRingHom ∧ pointMatrix x.toRingHom = ((g' * g⁻¹ : GL (Fin r) D) : Matrix _ _ D)))
    {D : Type u} [CommRing D] [Algebra k D] (σ σ' : R →ₐ[k] D) (g g' : GL (Fin r) D) (l l' : Dˣ)
    (ha : IsUnit (σ a)) (ha' : IsUnit (σ' a)) (h : ∀ s, (l : D) * pluckerPoint ρW Kmat σ g s = l' * pluckerPoint ρW Kmat σ' g' s) :
    ∃ x : FrameGroupoidRing k R r →ₐ[k] D, IsPointOf (separablePart k R r I) x.toRingHom ∧ pointSource x.toRingHom = σ.toRingHom ∧
      pointTarget x.toRingHom = σ'.toRingHom ∧ pointMatrix x.toRingHom = ((g' * g⁻¹ : GL (Fin r) D) : Matrix _ _ D) := by
  have e1 := columnSpan_evaluateTwisted h3 σ ha g
  have e2 := columnSpan_evaluateTwisted h3 σ' ha' g'
  apply (h2 D σ σ' g g' ha ha').mp
  rw [e1, e2]
  exact columnSpan_eq_of_rowMinor_relation (exists_left_inverse_translatedKernel hW h1 σ ha g)
    (exists_left_inverse_translatedKernel hW h1 σ' ha' g') ⟨l, l', h⟩

lemma pluckerPoint_proportional_of_columnSpan_eq (hW : IsDiagonalPreservingRepresentation ρW) (h1 : HasLeftInverse Kmat N a k) (h3 : IsColumnSpanEquivariant ρW Kmat N a) {D : Type u} [CommRing D] [Algebra k D]
    (σ σ' : R →ₐ[k] D) (g g' : GL (Fin r) D) (ha : IsUnit (σ a)) (ha' : IsUnit (σ' a))
    (hcs : OrbitSeparation.columnSpan (evaluateTwisted Kmat N σ g) = OrbitSeparation.columnSpan (evaluateTwisted Kmat N σ' g')) :
    ∃ c : Dˣ, ∀ s, pluckerPoint ρW Kmat σ' g' s = c * pluckerPoint ρW Kmat σ g s := by
  have e1 := columnSpan_evaluateTwisted h3 σ ha g
  have e2 := columnSpan_evaluateTwisted h3 σ' ha' g'
  have e : OrbitSeparation.columnSpan (translatedKernel ρW Kmat σ g) =
      OrbitSeparation.columnSpan (translatedKernel ρW Kmat σ' g') := by
    rw [← e1, ← e2]; exact hcs
  obtain ⟨c, hc⟩ := exists_unit_rowMinor_eq_of_range_eq (exists_left_inverse_translatedKernel hW h1 σ ha g)
    (exists_left_inverse_translatedKernel hW h1 σ' ha' g') e
  exact ⟨c, hc⟩

lemma pluckerPoint_mul_inv (hW : IsDiagonalPreservingRepresentation ρW) {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g₀ : GL (Fin r) D) :
    pluckerPoint ρW Kmat σ (g * g₀⁻¹) = exteriorPowerMatrix dl (evaluateRepresentation ρW g₀ 1) *ᵥ pluckerPoint ρW Kmat σ g := by
  obtain ⟨-, hmul, -⟩ := hW D
  have hm := hmul g₀ g⁻¹ 1 1
  simp only [mul_one] at hm
  unfold pluckerPoint
  rw [_root_.mul_inv_rev, inv_inv, hm, Matrix.mul_assoc, pluckerVector_mul]

lemma diag_mulVec_apply {D : Type u} [CommRing D] {T : Matrix (Fin dl ↪o Fin n) (Fin dl ↪o Fin n) D} (hT : T.IsDiag)
    (p : (Fin dl ↪o Fin n) → D) (s : Fin dl ↪o Fin n) : (T *ᵥ p) s = T s s * p s := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single s]
  · intro t _ hts
    rw [hT (Ne.symm hts), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ s) h

lemma pluckerPoint_weightTorus_mul (hW : IsDiagonalPreservingRepresentation ρW) (h1 : HasLeftInverse Kmat N a k) (h3 : IsColumnSpanEquivariant ρW Kmat N a) (e' : Fin r → ℕ)
    (h3u : ∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g' : GL (Fin r) D) (u : Dˣ), IsUnit (σ a) →
      (g' : Matrix (Fin r) (Fin r) D) = Matrix.diagonal (fun i => (u : D) ^ e' i) * g →
      OrbitSeparation.columnSpan (evaluateTwisted Kmat N σ g') = (OrbitSeparation.columnSpan (evaluateTwisted Kmat N σ g)).map (evaluateRepresentation ρW 1 u).mulVecLin)
    (j₀ : Fin dl ↪o Fin n) {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (ha : IsUnit (σ a))
    (hv : IsUnit (σ (rowMinor (kernelAtIdentity Kmat) j₀))) (u : Dˣ) (g : GL (Fin r) D) :
    pluckerPoint ρW Kmat σ (weightTorus e' u * g) = pluckerMultiplier ρW e' j₀ u • (exteriorPowerMatrix dl (evaluateRepresentation ρW 1 u) *ᵥ pluckerPoint ρW Kmat σ g) := by
  obtain ⟨-, hmul, hdiag⟩ := hW D
  unfold pluckerPoint
  set E := evaluateRepresentation ρW (1 : GL (Fin r) D) u with hE
  set T := evaluateRepresentation ρW (weightTorus e' u)⁻¹ u⁻¹ with hT
  set Einv := evaluateRepresentation ρW (1 : GL (Fin r) D)⁻¹ u⁻¹ with hEi
  set K0 := (kernelAtIdentity Kmat).map σ with hK0
  have hA : evaluateRepresentation ρW (weightTorus e' u)⁻¹ 1 = E * T := by
    have h0 := hmul 1 (weightTorus e' u)⁻¹ u u⁻¹
    rwa [one_mul, mul_inv_cancel] at h0
  have hB : ∀ h : GL (Fin r) D, evaluateRepresentation ρW h 1 * E = E * evaluateRepresentation ρW h 1 := by
    intro h
    have h0 := hmul h 1 1 u
    have h0' := hmul 1 h u 1
    simp only [mul_one, one_mul] at h0 h0'
    rw [← h0, ← h0']
  have hEinv : Einv * E = 1 := by
    have h0 := evaluateRepresentation_mul_inv hW (1 : GL (Fin r) D)⁻¹ u⁻¹
    rwa [inv_inv, inv_inv] at h0
  have hspan : OrbitSeparation.columnSpan (E * (T * K0)) = OrbitSeparation.columnSpan (E * K0) := by
    have h0 := h3u D σ 1 (weightTorus e' u) u ha (by rw [coe_weightTorus]; simp)
    rw [columnSpan_evaluateTwisted h3 σ ha, evaluateTwisted_one, ← columnSpan_mul] at h0
    rw [← Matrix.mul_assoc, ← hA]
    exact h0
  have hLA' : ∃ B : Matrix (Fin dl) (Fin n) D, B * (E * (T * K0)) = 1 := by
    obtain ⟨B, hB'⟩ := exists_left_inverse_translatedKernel hW h1 σ ha (weightTorus e' u)
    refine ⟨B, ?_⟩
    rw [← Matrix.mul_assoc E, ← hA]
    exact hB'
  have hLA : ∃ B : Matrix (Fin dl) (Fin n) D, B * (E * K0) = 1 := by
    obtain ⟨L, hL⟩ := h1 D σ 1 ha
    rw [evaluateTwisted_one] at hL
    refine ⟨L * Einv, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Einv, hEinv, Matrix.one_mul, hL]
  obtain ⟨c, hc⟩ := exists_unit_rowMinor_eq_of_range_eq hLA hLA' hspan.symm
  have hc' : exteriorPowerMatrix dl E *ᵥ (exteriorPowerMatrix dl T *ᵥ pluckerVector K0) =
      (c : D) • (exteriorPowerMatrix dl E *ᵥ pluckerVector K0) := by
    simp only [← pluckerVector_mul]
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, pluckerVector]
    exact hc s
  have hEE : exteriorPowerMatrix dl Einv * exteriorPowerMatrix dl E = 1 := by
    rw [← exteriorPowerMatrix_mul, hEinv, exteriorPowerMatrix_one]
  have hc2 : exteriorPowerMatrix dl T *ᵥ pluckerVector K0 = (c : D) • pluckerVector K0 := by
    calc exteriorPowerMatrix dl T *ᵥ pluckerVector K0
        = (exteriorPowerMatrix dl Einv * exteriorPowerMatrix dl E) *ᵥ (exteriorPowerMatrix dl T *ᵥ pluckerVector K0) := by
          rw [hEE, Matrix.one_mulVec]
      _ = exteriorPowerMatrix dl Einv *ᵥ (exteriorPowerMatrix dl E *ᵥ (exteriorPowerMatrix dl T *ᵥ pluckerVector K0)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = exteriorPowerMatrix dl Einv *ᵥ ((c : D) • (exteriorPowerMatrix dl E *ᵥ pluckerVector K0)) := by rw [hc']
      _ = (c : D) • ((exteriorPowerMatrix dl Einv * exteriorPowerMatrix dl E) *ᵥ pluckerVector K0) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = (c : D) • pluckerVector K0 := by rw [hEE, Matrix.one_mulVec]
  have hj : (c : D) = pluckerMultiplier ρW e' j₀ u := by
    have hTd : (exteriorPowerMatrix dl T).IsDiag :=
      exteriorPowerMatrix_isDiag (hdiag _ _ (by rw [coe_weightTorus_inv]; exact isDiag_diagonal _))
    have h0 := congrFun hc2 j₀
    rw [diag_mulVec_apply hTd, Pi.smul_apply, smul_eq_mul] at h0
    have hu : IsUnit (pluckerVector K0 j₀) := by
      show IsUnit (rowMinor ((kernelAtIdentity Kmat).map σ) j₀)
      rw [← map_rowMinor_algHom]
      exact hv
    exact (hu.mul_left_inj.mp h0).symm
  have hD : evaluateRepresentation ρW (weightTorus e' u * g)⁻¹ 1 = E * (evaluateRepresentation ρW g⁻¹ 1 * T) := by
    rw [_root_.mul_inv_rev]
    have h0 := hmul g⁻¹ (weightTorus e' u)⁻¹ 1 1
    simp only [mul_one] at h0
    rw [h0, hA, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  rw [hD, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [pluckerVector_mul]
  rw [hc2, hj, Matrix.mulVec_smul, Matrix.mulVec_smul]

lemma exists_rowMinor_ne_zero (h1 : HasLeftInverse Kmat N a k) (ha : a ≠ 0) : ∃ j₀ : Fin dl ↪o Fin n, rowMinor (kernelAtIdentity Kmat) j₀ ≠ 0 := by
  by_contra hne
  simp only [not_exists, ne_eq, not_not] at hne
  let σ : R →ₐ[k] FractionRing R := IsScalarTower.toAlgHom k R (FractionRing R)
  have ha' : IsUnit (σ a) := by
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    apply ha
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_zero]
    exact h0
  obtain ⟨L, hL⟩ := h1 (FractionRing R) σ 1 ha'
  rw [evaluateTwisted_one] at hL
  obtain ⟨b, hb⟩ := exists_sorted_rowMinor_combination_eq_one ⟨L, hL⟩
  have h0 : ∀ s : Fin dl ↪o Fin n, rowMinor ((kernelAtIdentity Kmat).map σ) s = 0 := fun s => by
    rw [← map_rowMinor_algHom, hne s, map_zero]
  simp [h0] at hb

end

end Desingularization.FunctorialResolution.PluckerQuotient
