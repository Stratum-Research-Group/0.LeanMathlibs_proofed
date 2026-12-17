import Foliation.AllRanks.Global.FieldCriterion.TransportOfGoodCovers

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts InvariantIdeals

section E

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem awayIn_subset_fractionFieldIn {C : Subalgebra k E} {f : E} (hf : f ∈ C) : ∀ x ∈ awayIn C f, x ∈ fractionFieldIn C := by
  have h : awayIn C f ≤ (fractionFieldIn C).toSubalgebra := by
    unfold awayIn
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | hy)
    · exact mem_fractionFieldIn_of_mem C hy
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact (fractionFieldIn C).inv_mem (mem_fractionFieldIn_of_mem C hf)
  exact fun x hx => h hx

theorem fractionFieldIn_awayIn {C : Subalgebra k E} {f : E} (hf : f ∈ C) : fractionFieldIn (awayIn C f) = fractionFieldIn C :=
  le_antisymm (IntermediateField.adjoin_le_iff.2 (fun x hx => awayIn_subset_fractionFieldIn hf x hx))
    (IntermediateField.adjoin.mono k _ _ (fun x hx => KummerCharts.le_awayIn C f hx))

theorem isIntegrallyClosed_awayIn {C : Subalgebra k E} (hC : IsIntegrallyClosed C) {f : E} (hf : f ∈ C)
    (hf0 : f ≠ 0) : IsIntegrallyClosed (awayIn C f) := by
  letI := (Subalgebra.inclusion (KummerCharts.le_awayIn C f)).toRingHom.toAlgebra
  haveI := KummerCharts.awayIn_isLocalization C f hf hf0
  have hne : (⟨f, hf⟩ : C) ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  exact isIntegrallyClosed_of_isLocalization (awayIn C f) (Submonoid.powers (⟨f, hf⟩ : C))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hne)

theorem isIntegral_of_le_subalgebra {A C : Subalgebra k E} (h : A ≤ C) {x : E} (hx : IsIntegral A x) :
    IsIntegral C x := by
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem normalizationIn_awayIn {A : Subalgebra k E} {L : IntermediateField k E} (hAL : fractionFieldIn A ≤ L) {f : E} (hf : f ∈ A)
    (hf0 : f ≠ 0) : normalizationIn (awayIn A f) L = awayIn (normalizationIn A L) f := by
  have hfL : f ∈ L := hAL (mem_fractionFieldIn_of_mem A hf)
  apply le_antisymm
  · intro x hx
    have hint : IsIntegral (awayIn A f) x := isIntegral_of_mem_normalizationIn hx
    obtain ⟨N, hN⟩ := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_pow_mul_isIntegral_of_isIntegral_away (A := A) hf hf0 hint
    have hxL : x ∈ L := mem_field_of_mem_normalizationIn hx
    have hm : f ^ N * x ∈ normalizationIn A L := Algebra.mem_inf.2 ⟨hN, L.mul_mem (pow_mem hfL N) hxL⟩
    have hx' : x = (f⁻¹) ^ N * (f ^ N * x) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hf0, one_pow, one_mul]
    rw [hx']
    exact mul_mem (pow_mem (KummerCharts.inv_mem_awayIn _ f) N) (KummerCharts.le_awayIn _ f hm)
  · refine FieldCriterion.awayIn_le_of_le_of_inv_mem ?_ ?_
    · intro x hx
      refine Algebra.mem_inf.2 ⟨?_, mem_field_of_mem_normalizationIn hx⟩
      show IsIntegral (awayIn A f) x
      exact isIntegral_of_le_subalgebra (KummerCharts.le_awayIn A f) (isIntegral_of_mem_normalizationIn hx)
    · refine Algebra.mem_inf.2 ⟨?_, L.inv_mem hfL⟩
      show IsIntegral (awayIn A f) f⁻¹
      exact isIntegral_algebraMap (x := (⟨f⁻¹, KummerCharts.inv_mem_awayIn A f⟩ : awayIn A f))

theorem isPrime_map_awayIn {A : Subalgebra k E} (q : Ideal A) (hq : q.IsPrime) {f : E} (hfA : f ∈ A) (hf0 : f ≠ 0)
    (hfq : (⟨f, hfA⟩ : A) ∉ q) :
    letI := (Subalgebra.inclusion (KummerCharts.le_awayIn A f)).toRingHom.toAlgebra
    (Ideal.map (algebraMap A (awayIn A f)) q).IsPrime ∧
    ∀ x : awayIn A f, ∀ n : ℕ, ∀ hy : f ^ n * (x : E) ∈ A,
      (x ∈ Ideal.map (algebraMap A (awayIn A f)) q ↔ (⟨f ^ n * (x : E), hy⟩ : A) ∈ q) := by
  letI := (Subalgebra.inclusion (KummerCharts.le_awayIn A f)).toRingHom.toAlgebra
  haveI hloc := KummerCharts.awayIn_isLocalization A f hfA hf0
  have hd : Disjoint ((Submonoid.powers (⟨f, hfA⟩ : A) : Submonoid A) : Set A) (q : Set A) := by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨n, rfl⟩ hyq
    exact hfq (hq.mem_of_pow_mem n hyq)
  have hpr := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (⟨f, hfA⟩ : A)) (awayIn A f) q hq hd
  refine ⟨hpr, fun x n hy => ?_⟩
  have hund := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (⟨f, hfA⟩ : A)) (awayIn A f) hq hd
  have hprod : algebraMap A (awayIn A f) ⟨f ^ n * (x : E), hy⟩ =
      algebraMap A (awayIn A f) ((⟨f, hfA⟩ : A) ^ n) * x := Subtype.ext (by
    show f ^ n * (x : E) = (((⟨f, hfA⟩ : A) ^ n : A) : E) * (x : E)
    simp)
  have hunit : IsUnit (algebraMap A (awayIn A f) ((⟨f, hfA⟩ : A) ^ n)) :=
    IsLocalization.map_units (awayIn A f) (⟨(⟨f, hfA⟩ : A) ^ n, n, rfl⟩ : Submonoid.powers (⟨f, hfA⟩ : A))
  have key : algebraMap A (awayIn A f) ⟨f ^ n * (x : E), hy⟩ ∈ Ideal.map (algebraMap A (awayIn A f)) q ↔
      (⟨f ^ n * (x : E), hy⟩ : A) ∈ q := by
    rw [← Ideal.ext_iff.1 hund ⟨f ^ n * (x : E), hy⟩]
    rfl
  rw [← key, hprod]
  constructor
  · intro hx
    exact Ideal.mul_mem_left _ _ hx
  · intro h
    rcases hpr.mem_or_mem h with h1 | h1
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ h1 hunit) hpr.ne_top
    · exact h1

theorem spanIn_sectionsOnPiece_away [Desingularization.PerfectBaseField k] (K : IntermediateField k E) {W : Model k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J)
    {B : Subalgebra k K} (hB : IsAffineChart B) (hBW : spec B ⊆ W) {f : K} (hf : f ∈ B) (hf0 : f ≠ 0)
    (C : Subalgebra k E) (hC : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away B f) ≤ C) :
    spanIn C (sectionsOnPiece K J B) = spanIn C (sectionsOnPiece K J (Desingularization.SemistableReduction.BirationalAlgebra.away B f)) := by
  obtain ⟨S, -, hSB, -, hSgen⟩ := hJ B hB hBW
  have hspec : ∀ R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away B f), R ∈ spec B := fun R hR => (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away hf hf0 hR).1
  have hBle : B ≤ Desingularization.SemistableReduction.BirationalAlgebra.away B f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hSpi : ∀ s ∈ S, ((s : K) : E) ∈ sectionsOnPiece K J B := fun s hs =>
    ⟨s, hSB hs, fun R hR => by rw [hSgen R hR]; exact Submodule.subset_span hs, rfl⟩
  apply Set.Subset.antisymm
  · show ((Submodule.span C (sectionsOnPiece K J B) : Submodule C E) : Set E) ⊆
      (Submodule.span C (sectionsOnPiece K J (Desingularization.SemistableReduction.BirationalAlgebra.away B f)) : Set E)
    apply Submodule.span_mono
    rintro x ⟨g, hg, hgR, rfl⟩
    exact ⟨g, hBle hg, fun R hR => hgR R (hspec R hR), rfl⟩
  · show ((Submodule.span C (sectionsOnPiece K J (Desingularization.SemistableReduction.BirationalAlgebra.away B f)) : Submodule C E) : Set E) ⊆
      (Submodule.span C (sectionsOnPiece K J B) : Set E)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro x ⟨g, hg, hgR, rfl⟩
    have hgS : g ∈ spanIn (Desingularization.SemistableReduction.BirationalAlgebra.away B f) S :=
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).span_local.2 fun R hR => by rw [← hSgen R (hspec R hR)]; exact hgR R hR
    have hgS' : g ∈ Submodule.span (Desingularization.SemistableReduction.BirationalAlgebra.away B f) S := hgS
    refine Submodule.span_induction (p := fun y _ => ((y : K) : E) ∈ (Submodule.span C (sectionsOnPiece K J B) : Set E))
      (fun y hy => Submodule.subset_span (hSpi y hy)) ?_ ?_ ?_ hgS'
    · simp
    · intro y z _ _ hy hz
      have := (Submodule.span C (sectionsOnPiece K J B)).add_mem hy hz
      simpa using this
    · intro a y _ hy
      have haC : ((a : K) : E) ∈ C := hC ⟨(a : K), a.2, rfl⟩
      have := (Submodule.span C (sectionsOnPiece K J B)).smul_mem (⟨((a : K) : E), haC⟩ : C) hy
      rw [Subalgebra.smul_def] at this ⊢
      simpa using this

end E

section K

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pow_mul_mem_nonUnits_iff {R : Subalgebra k K} {f b : K} (hf : IsUnitIn R f) (hb : b ∈ R) (n : ℕ) :
    f ^ n * b ∈ nonUnits R ↔ b ∈ nonUnits R := by
  have hfn := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_pow hf n
  constructor
  · rintro ⟨-, hnu⟩
    exact ⟨hb, fun hbu => hnu (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_mul hfn hbu)⟩
  · rintro ⟨-, hnu⟩
    refine ⟨mul_mem hfn.1 hb, fun hu => hnu ?_⟩
    have hinv : IsUnitIn R (f ^ n)⁻¹ := ⟨hfn.2.2, inv_ne_zero hfn.2.1, by rw [inv_inv]; exact hfn.1⟩
    have := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_mul hinv hu
    rwa [← mul_assoc, inv_mul_cancel₀ hfn.2.1, one_mul] at this

end K

end Foliation.AllRanks.Global.InvariantIdeals
