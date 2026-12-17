import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.MonomialCharacter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  [IsDomain O] {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
  {π : IdealSheaf kb K} {R : Subalgebra kb K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R)) {z : TiltPoint Vp kb K} (hRz : R ≤ z.R)
  (ψ : R →+* FractionRing O)

theorem fractionNorm_inv {y : FractionRing O} (hy : y ≠ 0) : fractionNorm Vp y⁻¹ = (fractionNorm Vp y)⁻¹ := by
  have h := NormFunctionTransfer.fractionNorm_mul Vp y y⁻¹
  rw [mul_inv_cancel₀ hy, fractionNorm_one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem fractionNorm_zero : fractionNorm Vp (0 : FractionRing O) = 0 := by
  rw [← map_zero (algebraMap O (FractionRing O)), ExistsChartFormOfTiltPoint.norm_algebraMap, map_zero]

section
variable (hψ : IsUnitBallPoint Vp π R z ψ) (hmz : ∀ m ∈ boundaryMonoid π R, z.seminorm m ≠ 0) (hπR : π R ⊆ (R : Set K))

include hmz hπR in
theorem residueMap_laurentMonomial_ne_zero {q : Fin C.r → ℤ} (hq : q ∈ C.Q) : z.η ⟨laurentMonomial C q, hRz (laurentMonomial_mem C hq)⟩ ≠ 0 := by
  intro h
  apply hmz _ (laurentMonomial_mem_boundaryMonoid C hπR hq)
  rw [seminorm_eq_fractionNorm_of_mem Vp _ (hRz (laurentMonomial_mem C hq)), h, fractionNorm_zero]; rfl

include hψ hmz hπR in
theorem isOneUnit_monomialCharacter {q : Fin C.r → ℤ} (hq : q ∈ C.Q) : IsOneUnit Vp (monomialCharacter Vp C hRz ψ q) := by
  have hne := residueMap_laurentMonomial_ne_zero Vp C hRz hmz hπR hq
  have hm := (IsUnitBallPoint.fractionNorm_sub_lt_seminorm_of_mem_boundaryMonoid Vp hψ) ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ (laurentMonomial_mem_boundaryMonoid C hπR hq)
  rw [seminorm_eq_fractionNorm_of_mem Vp _ (hRz (laurentMonomial_mem C hq))] at hm
  have hm' : fractionNorm Vp (ψ ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ - z.η ⟨laurentMonomial C q, hRz (laurentMonomial_mem C hq)⟩) <
      fractionNorm Vp (z.η ⟨laurentMonomial C q, hRz (laurentMonomial_mem C hq)⟩) := by exact_mod_cast hm
  unfold IsOneUnit
  rw [monomialCharacter_eq_div Vp C hRz ψ hq, div_sub_one hne, div_eq_mul_inv, NormFunctionTransfer.fractionNorm_mul, fractionNorm_inv Vp hne]
  have hpos : fractionNorm Vp (z.η ⟨laurentMonomial C q, hRz (laurentMonomial_mem C hq)⟩) ≠ 0 := by
    rw [Ne, NormFunctionTransfer.fractionNorm_eq_zero_iff]; exact hne
  rw [← div_eq_mul_inv]
  exact (div_lt_one (pos_iff_ne_zero.2 hpos)).2 hm'

noncomputable def monoidDiffFst (v : Fin C.r → ℤ) : Fin C.r → ℤ := (exists_eq_sub_of_mem_monoid C v).choose
noncomputable def monoidDiffSnd (v : Fin C.r → ℤ) : Fin C.r → ℤ := (exists_eq_sub_of_mem_monoid C v).choose_spec.2.choose
theorem monoidDiffFst_mem (v : Fin C.r → ℤ) : monoidDiffFst C v ∈ C.Q := (exists_eq_sub_of_mem_monoid C v).choose_spec.1
theorem monoidDiffSnd_mem (v : Fin C.r → ℤ) : monoidDiffSnd C v ∈ C.Q := (exists_eq_sub_of_mem_monoid C v).choose_spec.2.choose_spec.1
theorem eq_monoidDiffFst_sub_monoidDiffSnd (v : Fin C.r → ℤ) : v = monoidDiffFst C v - monoidDiffSnd C v := (exists_eq_sub_of_mem_monoid C v).choose_spec.2.choose_spec.2

noncomputable def extendedCharacter (v : Fin C.r → ℤ) : FractionRing O := monomialCharacter Vp C hRz ψ (monoidDiffFst C v) / monomialCharacter Vp C hRz ψ (monoidDiffSnd C v)

include hψ hmz hπR in
theorem extendedCharacter_eq_div (v : Fin C.r → ℤ) {p1 p2 : Fin C.r → ℤ} (hp1 : p1 ∈ C.Q) (hp2 : p2 ∈ C.Q) (h : v = p1 - p2) :
    extendedCharacter Vp C hRz ψ v = monomialCharacter Vp C hRz ψ p1 / monomialCharacter Vp C hRz ψ p2 := by
  have e : monoidDiffFst C v + p2 = p1 + monoidDiffSnd C v := by
    rw [← sub_eq_sub_iff_add_eq_add, ← eq_monoidDiffFst_sub_monoidDiffSnd, ← h]
  have e2 := congrArg (monomialCharacter Vp C hRz ψ) e
  rw [monomialCharacter_add Vp C hRz ψ (monoidDiffFst_mem C v) hp2, monomialCharacter_add Vp C hRz ψ hp1 (monoidDiffSnd_mem C v)] at e2
  unfold extendedCharacter
  rw [div_eq_div_iff (isOneUnit_monomialCharacter Vp C hRz ψ hψ hmz hπR (monoidDiffSnd_mem C v)).ne_zero (isOneUnit_monomialCharacter Vp C hRz ψ hψ hmz hπR hp2).ne_zero]
  exact e2

include hψ hmz hπR in
theorem extendedCharacter_add (v w : Fin C.r → ℤ) :
    extendedCharacter Vp C hRz ψ (v + w) = extendedCharacter Vp C hRz ψ v * extendedCharacter Vp C hRz ψ w := by
  rw [extendedCharacter_eq_div Vp C hRz ψ hψ hmz hπR (v + w) (C.Q.add_mem (monoidDiffFst_mem C v) (monoidDiffFst_mem C w))
    (C.Q.add_mem (monoidDiffSnd_mem C v) (monoidDiffSnd_mem C w)) (by
      ext i
      have h1 := congrFun (eq_monoidDiffFst_sub_monoidDiffSnd C v) i
      have h2 := congrFun (eq_monoidDiffFst_sub_monoidDiffSnd C w) i
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
      omega),
    monomialCharacter_add Vp C hRz ψ (monoidDiffFst_mem C v) (monoidDiffFst_mem C w), monomialCharacter_add Vp C hRz ψ (monoidDiffSnd_mem C v) (monoidDiffSnd_mem C w),
    mul_div_mul_comm]
  rfl

include hψ hmz hπR in
theorem isOneUnit_extendedCharacter (v : Fin C.r → ℤ) : IsOneUnit Vp (extendedCharacter Vp C hRz ψ v) := by
  unfold extendedCharacter; rw [div_eq_mul_inv]
  exact (isOneUnit_monomialCharacter Vp C hRz ψ hψ hmz hπR (monoidDiffFst_mem C v)).mul Vp (isOneUnit_monomialCharacter Vp C hRz ψ hψ hmz hπR (monoidDiffSnd_mem C v)).inv

include hψ hmz hπR in
theorem extendedCharacter_eq_monomialCharacter {q : Fin C.r → ℤ} (hq : q ∈ C.Q) : extendedCharacter Vp C hRz ψ q = monomialCharacter Vp C hRz ψ q := by
  rw [extendedCharacter_eq_div Vp C hRz ψ hψ hmz hπR q hq C.Q.zero_mem (by simp), monomialCharacter_zero, div_one]

end

end ResidueExpansion

namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  [IsDomain O] {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
  {π : IdealSheaf kb K} {R : Subalgebra kb K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R)) {z : TiltPoint Vp kb K} (hRz : R ≤ z.R)
  (ψ : R →+* FractionRing O) (hψ : IsUnitBallPoint Vp π R z ψ) (hmz : ∀ m ∈ boundaryMonoid π R, z.seminorm m ≠ 0)
  (hπR : π R ⊆ (R : Set K))

noncomputable def extendedCharacterHom : Multiplicative (Fin C.r → ℤ) →* (FractionRing O)ˣ :=
  MonoidHom.mk' (fun v => Units.mk0 (extendedCharacter Vp C hRz ψ (Multiplicative.toAdd v))
    (isOneUnit_extendedCharacter Vp C hRz ψ hψ hmz hπR _).ne_zero) (fun v w => Units.ext (by
      simp only [Units.val_mul, Units.val_mk0, toAdd_mul]; exact extendedCharacter_add Vp C hRz ψ hψ hmz hπR _ _))

include hψ hmz hπR in
theorem extendedCharacter_eq_prod (q : Fin C.r → ℤ) :
    extendedCharacter Vp C hRz ψ q = ∏ i, extendedCharacter Vp C hRz ψ (Pi.single i 1) ^ q i := by
  have hval : ∀ v, ((extendedCharacterHom Vp C hRz ψ hψ hmz hπR v : (FractionRing O)ˣ) : FractionRing O) =
      extendedCharacter Vp C hRz ψ (Multiplicative.toAdd v) := fun v => rfl
  have hq : q = ∑ i, q i • (Pi.single i 1 : Fin C.r → ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have key : extendedCharacterHom Vp C hRz ψ hψ hmz hπR (Multiplicative.ofAdd q) =
      ∏ i, extendedCharacterHom Vp C hRz ψ hψ hmz hπR (Multiplicative.ofAdd (Pi.single i 1)) ^ q i := by
    conv_lhs => rw [hq]
    rw [ofAdd_sum, map_prod]
    congr 1; funext i; rw [ofAdd_zsmul, map_zpow]
  have := congrArg Units.val key
  rw [Units.coe_prod] at this
  simp only [Units.val_zpow_eq_zpow_val, hval, toAdd_ofAdd] at this
  exact this

include hψ hmz hπR in
theorem apply_laurentMonomial_eq_residueMap_mul_prod {q : Fin C.r → ℤ} (hq : q ∈ C.Q) :
    ψ ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ = z.η ⟨laurentMonomial C q, hRz (laurentMonomial_mem C hq)⟩ * ∏ i, extendedCharacter Vp C hRz ψ (Pi.single i 1) ^ q i := by
  rw [← extendedCharacter_eq_prod Vp C hRz ψ hψ hmz hπR, extendedCharacter_eq_monomialCharacter Vp C hRz ψ hψ hmz hπR hq, monomialCharacter_eq_div Vp C hRz ψ hq]
  have hne := residueMap_laurentMonomial_ne_zero Vp C hRz hmz hπR hq
  field_simp

include hψ hmz hπR in
theorem exists_algebraMap_eq_extendedCharacter_single_sub_one (i : Fin C.r) : ∃ c : O, algebraMap O (FractionRing O) c = extendedCharacter Vp C hRz ψ (Pi.single i 1) - 1 ∧
    Vp.v c < 1 := by
  have h := isOneUnit_extendedCharacter Vp C hRz ψ hψ hmz hπR (Pi.single i 1)
  unfold IsOneUnit at h
  obtain ⟨c, hc⟩ := ExistsChartFormOfTiltPoint.exists_algebraMap_eq_of_norm_le_one Vp _ h.le
  refine ⟨c, hc, ?_⟩
  rw [← ExistsChartFormOfTiltPoint.norm_algebraMap Vp, hc]; exact h

end ResidueExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
