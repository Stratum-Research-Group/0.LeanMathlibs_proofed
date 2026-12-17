import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealNormAsSupremumOfCoeffValues
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

variable {Λ Kh : Type u} [CommRing Λ] [Field Kh] [Algebra Λ Kh] [FaithfulSMul Λ Kh]

theorem isIntegral_of_le {B C : Subalgebra Λ Kh} (h : B ≤ C) {x : Kh} (hx : IsIntegral B x) : IsIntegral C x := by
  obtain ⟨P, hP, hPx⟩ := hx
  refine ⟨P.map (Subalgebra.inclusion h).toRingHom, hP.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hPx

theorem isNormalAffineChart_of_spec_subset (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) {X : PointSpace Λ Kh} (hX : IsNormalVariety X) {C : Subalgebra Λ Kh}
    (hFG : C.FG) (hne : (spec C).Nonempty) (hsub : spec C ⊆ X) : IsNormalAffineChart C := by
  obtain ⟨R, hR⟩ := hne
  have hpt : ∀ R ∈ spec C, IsChartPoint R := fun R hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVar.pt hX (hsub hR); exact ⟨A, hA, hRA⟩
  refine ⟨hFG, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨-, -, hfr, -⟩ := hB.pt (hpt R hR)
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
    obtain ⟨-, hCR, hloc⟩ := (hB.spec_iff (A := C) (R := R)).mp hR
    obtain ⟨a1, ha1, a2, ha2, hu2, rfl⟩ := hloc a ha
    obtain ⟨b1, hb1, b2, hb2, hu2', rfl⟩ := hloc b hb
    have hb10 : b1 ≠ 0 := by intro h; apply hb0; rw [h, zero_div]
    refine ⟨a1 * b2, C.mul_mem ha1 hb2, a2 * b1, C.mul_mem ha2 hb1, mul_ne_zero hu2.2.1 hb10, ?_⟩
    field_simp [hu2.2.1, hu2'.2.1]
  · rw [hB.mem_local (A := C)]
    intro R hR
    have hCR : C ≤ R := ((hB.spec_iff (A := C) (R := R)).mp hR).2.1
    exact (hB.pt (hpt R hR)).2.1 x (isIntegral_of_le hCR hx)

theorem inv_self_mem_away (B : Subalgebra Λ Kh) (D : Kh) : D⁻¹ ∈ away B D := Algebra.subset_adjoin (Or.inr rfl)

theorem le_away (B : Subalgebra Λ Kh) (D : Kh) : B ≤ away B D := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem spec_away_subset (hB : ChartAxioms Λ) {B : Subalgebra Λ Kh} {f : Kh} (hf : f ∈ B) (hf0 : f ≠ 0) :
    spec (away B f) ⊆ spec B := by
  intro R hR
  obtain ⟨hloc, hle, hfr⟩ := (hB.spec_iff (A := away B f) (R := R)).mp hR
  have hfu : IsUnitIn R f := ⟨hle (le_away B f hf), hf0, hle (inv_self_mem_away B f)⟩
  refine (hB.spec_iff (A := B) (R := R)).mpr ⟨hloc, (le_away B f).trans hle, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr x hx
  obtain ⟨k, hk⟩ := (hB.mem_away (A := B) hf hf0).mp ha
  obtain ⟨l, hl⟩ := (hB.mem_away (A := B) hf hf0).mp hb
  refine ⟨f ^ l * (f ^ k * a), B.mul_mem (B.pow_mem hf l) hk, f ^ k * (f ^ l * b),
    B.mul_mem (B.pow_mem hf k) hl, ?_, ?_⟩
  · exact isUnitIn_mul (isUnitIn_pow hfu k) (isUnitIn_mul (isUnitIn_pow hfu l) hbu)
  · have hb0 := hbu.2.1
    have hf0' : f ^ k ≠ 0 := pow_ne_zero _ hf0
    have hf0'' : f ^ l ≠ 0 := pow_ne_zero _ hf0
    field_simp

theorem away_mul (B : Subalgebra Λ Kh) {x y : Kh} (hx : x ∈ B) (hy : y ∈ B) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    away B (x * y) = away (away B x) y := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro u (hu | rfl)
    · exact le_away _ _ (le_away _ _ hu)
    · rw [mul_inv]
      exact Subalgebra.mul_mem _ (le_away _ _ (inv_self_mem_away B x)) (inv_self_mem_away _ y)
  · apply Algebra.adjoin_le
    rintro u (hu | rfl)
    · revert u
      show away B x ≤ away B (x * y)
      apply Algebra.adjoin_le
      rintro u (hu | rfl)
      · exact le_away _ _ hu
      · have : x⁻¹ = y * (x * y)⁻¹ := by field_simp
        rw [this]; exact Subalgebra.mul_mem _ (le_away _ _ hy) (inv_self_mem_away _ _)
    · have : y⁻¹ = x * (x * y)⁻¹ := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ (le_away _ _ hx) (inv_self_mem_away _ _)

theorem fg_adjoin_union {S : Subalgebra Λ Kh} (hS : S.FG) {F : Set Kh} (hF : F.Finite) :
    (Algebra.adjoin Λ ((S : Set Kh) ∪ F)).FG := by
  classical
  obtain ⟨t, ht⟩ := hS
  refine ⟨t ∪ hF.toFinset, ?_⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact Algebra.subset_adjoin (Or.inl (by rw [← ht]; exact Algebra.subset_adjoin h))
    · exact Algebra.subset_adjoin (Or.inr (hF.mem_toFinset.mp h))
  · apply Algebra.adjoin_le
    rintro u (hu | hu)
    · have : S ≤ Algebra.adjoin Λ (((t ∪ hF.toFinset : Finset Kh)) : Set Kh) := by
        rw [← ht]; apply Algebra.adjoin_mono; intro v hv; simp [hv]
      exact this hu
    · exact Algebra.subset_adjoin (by simp [hu])

theorem fg_away {B : Subalgebra Λ Kh} (hB : B.FG) (D : Kh) : (away B D).FG :=
  fg_adjoin_union hB (Set.finite_singleton _)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
