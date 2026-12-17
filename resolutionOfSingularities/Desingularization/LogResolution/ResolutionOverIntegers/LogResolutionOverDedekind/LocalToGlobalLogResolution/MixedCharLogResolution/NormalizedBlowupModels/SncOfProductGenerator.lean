import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.StrictTransformProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncOfRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ReducedInverseImageSnc
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.SncAlongStrictTransform
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial IsLocalRing
open scoped BigOperators
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_maximalIdeal_iff_mem_nonUnitsIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {R : Subalgebra k K} [IsLocalRing R] (t : R) :
    t ∈ maximalIdeal R ↔ (t : K) ∈ nonUnitsIn R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
  exact ⟨fun h => ⟨t.2, h⟩, fun h => h.2⟩

theorem isSncAt_of_eq_spanIn_prod_pow (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (π : IdealSheaf k K) (R : Subalgebra k K) [IsRegularLocalRing R] (s : ℕ) (x : Fin s → R) (α : Fin s → ℕ)
    (hx : IsPartOfRegularSystemOfParameters x) (hα : ∀ l, 1 ≤ α l) (hπ : π R = spanIn R {((∏ l, x l ^ α l : R) : K)}) : IsSncAt π R := by
  classical
  obtain ⟨hp, hnd⟩ := prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x hx
  obtain ⟨c, y, hym, hspan, hdim⟩ := exists_complement_of_isPartOfRegularSystemOfParameters x hx
  have hxm : ∀ i, x i ∈ maximalIdeal R := hx.1
  have hx0 : ∀ i, (x i : K) ≠ 0 := fun i h => (hp i).ne_zero (Subtype.ext (by simpa using h))
  let e : Fin s → Kˣ := fun i => Units.mk0 (x i : K) (hx0 i)
  have hmon : ∀ a ∈ nonnegOrthant s, ((∏ i, e i ^ a i : Kˣ) : K) = ((∏ i, x i ^ (a i).toNat : R) : K) := by
    intro a ha
    rw [coe_prod_zpow_eq_prod_pow_toNat _ _ ha]
    push_cast
    rfl
  have hsQ : ∀ i, (Pi.single i 1 : Fin s → ℤ) ∈ nonnegOrthant s := fun i j => by by_cases h : j = i <;> simp [h]
  have hsingle : ∀ i, ((∏ j, e j ^ (Pi.single i 1 : Fin s → ℤ) j : Kˣ) : K) = x i := by
    intro i
    rw [coe_prod_zpow_eq_prod_pow_toNat _ _ (hsQ i), Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
    simp [e]
  have hdvdM : ∀ a ∈ nonnegOrthant s, a ≠ 0 → ∃ i, x i ∣ ∏ j, x j ^ (a j).toNat := by
    intro a ha ha0
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hc; push Not at hc; exact ha0 (funext hc)
    have hti : (a i).toNat ≠ 0 := by have := ha i; omega
    exact ⟨i, dvd_trans (dvd_pow_self _ hti) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩
  let M : Set K := {f | ∃ a ∈ nonnegOrthant s, a ≠ 0 ∧ f = ((∏ i, e i ^ a i : Kˣ) : K)}
  have hmaxl : nonUnitsIn R = spanIn R (M ∪ Set.range (fun j => (y j : K))) := by
    ext f
    constructor
    · intro hf
      have hfm : (⟨f, hf.1⟩ : R) ∈ maximalIdeal R := (mem_maximalIdeal_iff_mem_nonUnitsIn hB _).2 hf
      rw [← hspan, mem_ideal_span_iff_mem_spanIn] at hfm
      refine Submodule.span_mono ?_ hfm
      rintro _ ⟨t, ht | ht, rfl⟩
      · obtain ⟨i, rfl⟩ := ht
        exact Or.inl ⟨Pi.single i 1, hsQ i, by simp, (hsingle i).symm⟩
      · obtain ⟨j, rfl⟩ := ht
        exact Or.inr ⟨j, rfl⟩
    · intro hf
      have hsub : M ∪ Set.range (fun j => (y j : K)) ⊆ Subtype.val '' (maximalIdeal R : Set R) := by
        rintro _ (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
        · obtain ⟨i, t, ht⟩ := hdvdM a ha ha0
          refine ⟨∏ j, x j ^ (a j).toNat, ?_, (hmon a ha).symm⟩
          rw [ht]; exact Ideal.mul_mem_right _ _ (hxm i)
        · exact ⟨y j, hym j, rfl⟩
      have hf' := Submodule.span_mono hsub hf
      have hfR : f ∈ R := spanIn_subset (by rintro _ ⟨t, _, rfl⟩; exact t.2) hf'
      have : (⟨f, hfR⟩ : R) ∈ Ideal.span (maximalIdeal R : Set R) := (mem_ideal_span_iff_mem_spanIn _ _).2 hf'
      rw [Ideal.span_eq] at this
      exact (mem_maximalIdeal_iff_mem_nonUnitsIn hB _).1 this
  have hmonoI : nonUnitMonomialIdeal R e (nonnegOrthant s) = Ideal.span (Set.range x) := by
    apply le_antisymm
    · rw [nonUnitMonomialIdeal, Ideal.span_le]
      rintro t ⟨a, ha, ha0, hta⟩
      have htR : t = ∏ j, x j ^ (a j).toNat := Subtype.ext (hta.trans (hmon a ha))
      obtain ⟨i, hi⟩ := hdvdM a ha ha0
      rw [htR]
      exact Ideal.mem_span_singleton.2 hi |> fun h =>
        (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self i))) h
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨Pi.single i 1, hsQ i, by simp, (hsingle i).symm⟩
  have hgπ : ((∏ l, x l ^ α l : R) : K) ∈ π R := by rw [hπ]; exact Submodule.subset_span rfl
  have hmono : ∀ f ∈ R, f ≠ 0 → π R ⊆ radicalIn R {f} →
      ∃ a ∈ nonnegOrthant s, ∃ u, IsUnitIn R u ∧ f = u * ((∏ i, e i ^ a i : Kˣ) : K) := by
    intro f hfR hf0 hrad
    obtain ⟨-, n, hn⟩ := hrad hgπ
    rw [mem_spanIn_singleton] at hn
    obtain ⟨t, ht⟩ := hn
    let fR : R := ⟨f, hfR⟩
    have hdiv : fR ∣ ∏ l, x l ^ (α l * n) := by
      refine ⟨t, Subtype.ext ?_⟩
      rw [Subalgebra.coe_mul, mul_comm]
      simp_rw [pow_mul]
      rw [Finset.prod_pow]
      push_cast at ht ⊢
      exact ht
    obtain ⟨μ, w, hw, hfw, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial R s x (fun l => α l * n) fR hx hdiv
    refine ⟨fun l => (μ l : ℤ), fun l => Int.natCast_nonneg _, (w : K), (hB.isU_iff w).2 hw, ?_⟩
    rw [hmon _ (fun l => Int.natCast_nonneg _)]
    simp only [Int.toNat_natCast]
    have := congrArg Subtype.val hfw
    rw [Subalgebra.coe_mul] at this
    exact this
  have hinj : ∀ a ∈ nonnegOrthant s, ∀ b ∈ nonnegOrthant s, ∀ u, IsUnitIn R u →
      ((∏ i, e i ^ a i : Kˣ) : K) = u * ((∏ i, e i ^ b i : Kˣ) : K) → a = b := by
    intro a ha b hb u hu h
    let uR : R := ⟨u, hu.1⟩
    have huR : IsUnit uR := (hB.isU_iff uR).1 hu
    have hR' : ∏ i, x i ^ (a i).toNat = uR * ∏ i, x i ^ (b i).toNat := Subtype.ext (by
      rw [Subalgebra.coe_mul, ← hmon a ha, ← hmon b hb]; exact h)
    have := exponents_eq_of_prod_pow_eq_unit_mul x hp hnd _ _ _ rfl uR huR hR'
    funext i
    have h1 := congrFun this i
    have h2 := ha i
    have h3 := hb i
    omega
  have hbdry : ∃ a₀ ∈ nonnegOrthant s, (∀ a ∈ nonnegOrthant s, ∃ n : ℕ, n • a₀ - a ∈ nonnegOrthant s) ∧
      radicalIn R (π R) = radicalIn R {((∏ i, e i ^ a₀ i : Kˣ) : K)} := by
    refine ⟨fun i => (α i : ℤ), fun i => Int.natCast_nonneg _, ?_, ?_⟩
    · intro a ha
      refine ⟨∑ i, (a i).toNat, fun i => ?_⟩
      have h1 : (a i).toNat ≤ ∑ j, (a j).toNat :=
        Finset.single_le_sum (f := fun j => (a j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : ∑ j, (a j).toNat ≤ (∑ j, (a j).toNat) * α i := Nat.le_mul_of_pos_right _ (hα i)
      have h3 : (((∑ j, (a j).toNat) * α i : ℕ) : ℤ) ≥ a i := by
        have := Int.toNat_of_nonneg (ha i); omega
      show 0 ≤ ((∑ j, (a j).toNat) • (fun i => (α i : ℤ)) - a) i
      rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
      push_cast at h3 ⊢
      linarith
    · rw [hmon _ (fun i => Int.natCast_nonneg _), hπ]
      simp only [Int.toNat_natCast]
      unfold radicalIn spanIn
      simp only [Submodule.span_eq]
  let C : LogCoordinates R (π R) :=
    { r := s, c := c, e := e, Q := nonnegOrthant s, y := fun j => (y j : K), fg := nonnegOrthant_fg s, sat := mem_nonnegOrthant_of_nsmul_mem s,
      gen := closure_nonnegOrthant_eq_top s, mem := fun a ha => by rw [hmon a ha]; exact (∏ i, x i ^ (a i).toNat : R).2,
      yR := fun j => (y j).2, maxl := hmaxl,
      dimq := by rw [hmonoI]; exact ringKrullDim_quotient_span_eq x y hxm hym hspan hdim,
      dim := hdim, mono := hmono, inj := hinj, bdry := hbdry }
  exact ⟨C, fun a => Iff.rfl⟩

theorem isSncAt_of_radicalIn_eq_radicalIn_prod (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (π : IdealSheaf k K) (R : Subalgebra k K) [IsRegularLocalRing R] (s : ℕ) (x : Fin s → R)
    (hx : IsPartOfRegularSystemOfParameters x) (hπ : radicalIn R (π R) = radicalIn R {((∏ l, x l : R) : K)}) : IsSncAt π R := by
  let π' : IdealSheaf k K := fun R' => spanIn R' {((∏ l, x l : R) : K)}
  have h1 : IsSncAt π' R := isSncAt_of_eq_spanIn_prod_pow hB π' R s x (fun _ => 1) hx (fun _ => le_rfl) (by simp only [pow_one]; rfl)
  have hsub : π' R ⊆ R := spanIn_subset (by rintro _ rfl; exact (∏ l, x l : R).2)
  refine Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer.isSncAt_of_radicalIn_eq hsub ?_ h1
  rw [hπ]
  unfold radicalIn spanIn
  simp only [π', spanIn, Submodule.span_eq]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.SncAlongStrictTransform
