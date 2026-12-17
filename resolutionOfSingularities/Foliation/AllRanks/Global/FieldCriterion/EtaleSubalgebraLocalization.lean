import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover
import Foliation.AllRanks.Global.LocalGoodness.GoodStarCongruence
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeStabilityClause

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open InvariantIdeals Desingularization.LogRegularModels Compat.Torification

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem awayIn_le_of_le_of_inv_mem {C D : Subalgebra k E} {f : E} (hC : C ≤ D) (hf : f⁻¹ ∈ D) : awayIn C f ≤ D := by
  unfold awayIn
  rw [Algebra.adjoin_le_iff]
  rintro y (hy | hy)
  · exact hC hy
  · rw [Set.mem_singleton_iff] at hy
    rw [hy]; exact hf

theorem awayIn_mono_left {C D : Subalgebra k E} (h : C ≤ D) (f : E) : awayIn C f ≤ awayIn D f :=
  awayIn_le_of_le_of_inv_mem (h.trans (KummerCharts.le_awayIn D f)) (KummerCharts.inv_mem_awayIn D f)

theorem awayIn_awayIn_comm (C : Subalgebra k E) (a b : E) : awayIn (awayIn C a) b = awayIn (awayIn C b) a := by
  apply le_antisymm
  · refine awayIn_le_of_le_of_inv_mem (awayIn_le_of_le_of_inv_mem ((KummerCharts.le_awayIn C b).trans (KummerCharts.le_awayIn _ a)) (KummerCharts.inv_mem_awayIn _ a)) ?_
    exact KummerCharts.le_awayIn _ a (KummerCharts.inv_mem_awayIn C b)
  · refine awayIn_le_of_le_of_inv_mem (awayIn_le_of_le_of_inv_mem ((KummerCharts.le_awayIn C a).trans (KummerCharts.le_awayIn _ b)) (KummerCharts.inv_mem_awayIn _ b)) ?_
    exact KummerCharts.le_awayIn _ b (KummerCharts.inv_mem_awayIn C a)

theorem isEtaleOver_awayIn_self (C : Subalgebra k E) {f : E} (hf : f ∈ C) (hf0 : f ≠ 0) :
    IsEtaleOver C (awayIn C f) := by
  refine ⟨KummerCharts.le_awayIn C f, ?_⟩
  letI := (Subalgebra.inclusion (KummerCharts.le_awayIn C f)).toRingHom.toAlgebra
  haveI := KummerCharts.awayIn_isLocalization C f hf hf0
  exact Algebra.Etale.of_isLocalizationAway (⟨f, hf⟩ : C)

theorem isEtaleOver_trans {A B C : Subalgebra k E} (h1 : IsEtaleOver A B) (h2 : IsEtaleOver B C) :
    IsEtaleOver A C := by
  obtain ⟨hAB, e1⟩ := h1
  obtain ⟨hBC, e2⟩ := h2
  refine ⟨hAB.trans hBC, ?_⟩
  letI iAB : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  letI iBC : Algebra B C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  letI iAC : Algebra A C := (Subalgebra.inclusion (hAB.trans hBC)).toRingHom.toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale A B := e1
  haveI : Algebra.Etale B C := e2
  exact Algebra.Etale.comp A B C

theorem isEtaleOver_cancel {R A B : Subalgebra k E} (h1 : IsEtaleOver R A) (h2 : IsEtaleOver R B) (hAB : A ≤ B) :
    IsEtaleOver A B := by
  obtain ⟨hRA, e1⟩ := h1
  obtain ⟨hRB, e2⟩ := h2
  refine ⟨hAB, ?_⟩
  letI iRA : Algebra R A := (Subalgebra.inclusion hRA).toRingHom.toAlgebra
  letI iAB : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  letI iRB : Algebra R B := (Subalgebra.inclusion hRB).toRingHom.toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale R A := e1
  haveI : Algebra.Etale R B := e2
  exact Algebra.Etale.of_restrictScalars R A B

theorem isEtaleOver_awayIn {C C' : Subalgebra k E} (h : IsEtaleOver C C') {f : E} (hf : f ∈ C) (hf0 : f ≠ 0) :
    IsEtaleOver (awayIn C f) (awayIn C' f) := by
  have hfC' : f ∈ C' := h.1 hf
  exact isEtaleOver_cancel (isEtaleOver_awayIn_self C hf hf0) (isEtaleOver_trans h (isEtaleOver_awayIn_self C' hfC' hf0))
    (awayIn_mono_left h.1 f)

theorem isEtaleAwayFrom_congr_spanIn {A B : Subalgebra k E} (hAB : A ≤ B) {P P' : Set E} (hP : P ⊆ A) (hP' : P' ⊆ A)
    (hsub : P' ⊆ spanIn A P) (h : IsEtaleAwayFrom A B P) : IsEtaleAwayFrom A B P' := by
  intro f hfP' hf0
  have hfA : f ∈ A := hP' hfP'
  have hRS : awayIn A f ≤ awayIn B f := awayIn_mono_left hAB f
  refine ⟨hRS, ?_⟩
  let S' := awayIn B f
  let φ : awayIn A f →+* S' := (Subalgebra.inclusion hRS).toRingHom
  let s : Set S' := {y | (y : E) ∈ P ∧ (y : E) ≠ 0}
  have hPS : ∀ y ∈ P, y ∈ S' := fun y hy => (KummerCharts.le_awayIn B f) (hAB (hP hy))

  have hfmem : ∃ z ∈ Ideal.span s, (z : E) = f := by
    have hf' : f ∈ Submodule.span A P := hsub hfP'
    refine Submodule.span_induction (p := fun y _ => ∃ z ∈ Ideal.span s, (z : E) = y) ?_ ?_ ?_ ?_ hf'
    · intro y hy
      by_cases hy0 : y = 0
      · exact ⟨0, Ideal.zero_mem _, by simp [hy0]⟩
      · exact ⟨⟨y, hPS y hy⟩, Ideal.subset_span ⟨hy, hy0⟩, rfl⟩
    · exact ⟨0, Ideal.zero_mem _, by simp⟩
    · rintro y z - - ⟨zy, hzy, rfl⟩ ⟨zz, hzz, rfl⟩
      exact ⟨zy + zz, Ideal.add_mem _ hzy hzz, by simp⟩
    · rintro a y - ⟨zy, hzy, rfl⟩
      refine ⟨⟨(a : E), KummerCharts.le_awayIn B f (hAB a.2)⟩ * zy, Ideal.mul_mem_left _ _ hzy, ?_⟩
      rw [Subalgebra.smul_def]; rfl
  have hs : Ideal.span s = ⊤ := by
    obtain ⟨z, hz, hzf⟩ := hfmem
    have hu : IsUnit z := by
      refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, KummerCharts.inv_mem_awayIn B f⟩, Subtype.ext ?_⟩
      show (z : E) * f⁻¹ = 1
      rw [hzf, mul_inv_cancel₀ hf0]
    exact Ideal.eq_top_of_isUnit_mem _ hz hu
  have key : RingHom.Etale φ := by
    refine RingHom.Etale.ofLocalizationSpanTarget.ofIsLocalization RingHom.Etale.respectsIso φ s hs ?_
    rintro ⟨r, hrP, hr0⟩
    letI iT : Algebra S' (awayIn S' (r : E)) := (Subalgebra.inclusion (KummerCharts.le_awayIn S' (r : E))).toRingHom.toAlgebra
    haveI hloc := KummerCharts.awayIn_isLocalization S' (r : E) r.2 hr0
    refine ⟨awayIn S' (r : E), inferInstance, iT, hloc, ?_⟩

    have hrA : (r : E) ∈ A := hP hrP
    have h1 : IsEtaleOver (awayIn A (r : E)) (awayIn B (r : E)) := h (r : E) hrP hr0
    have hfAr : f ∈ awayIn A (r : E) := KummerCharts.le_awayIn A _ hfA
    have h2 := isEtaleOver_awayIn h1 hfAr hf0
    rw [awayIn_awayIn_comm A, awayIn_awayIn_comm B] at h2
    have hrAf : (r : E) ∈ awayIn A f := KummerCharts.le_awayIn A f hrA
    obtain ⟨hle, het⟩ := isEtaleOver_trans (isEtaleOver_awayIn_self (awayIn A f) hrAf hr0) h2
    have hcomp : (algebraMap S' (awayIn S' (r : E))).comp φ = (Subalgebra.inclusion hle).toRingHom :=
      RingHom.ext fun _ => rfl
    rw [hcomp]
    exact het
  exact key

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

theorem isGood_congr_spanIn {C : Subalgebra k E} {P P' : Set E} (h : spanIn C P = spanIn C P')
    (hg : IsFoliationGood K F C P) : IsFoliationGood K F C P' := by
  have hT := LocalGoodness.tsharp_congr (K := K) (F := F) h
  obtain ⟨h1, h3⟩ := hg
  refine ⟨?_, fun μ hμ => ?_⟩
  · unfold LogDerivationsFreeOfRank at h1 ⊢
    rw [← hT]; exact h1
  · have hPsub : P ⊆ spanIn C P' := by
      rw [← h]; exact fun x hx => Submodule.subset_span hx
    have := h3 μ (LocalGoodness.isDivisorialCenteredOver_of_span hPsub hμ)
    show foliationValuationLattice K F (fractionFieldIn C) μ ⊆ derivationSpan (valuationRingIn (fractionFieldIn C) μ) (derivationExtensions K F C (foliationLogDerivations K F C P'))
    rw [← hT]; exact this

theorem isGoodAdmissibleCover_congr_spanIn {A B : Subalgebra k E} {P P' : Set E} (hP : P ⊆ A) (hP' : P' ⊆ A)
    (hA : spanIn A P = spanIn A P') (hB : spanIn B P = spanIn B P') (h : IsGoodAdmissibleCover K F A B P) :
    IsGoodAdmissibleCover K F A B P' := by
  obtain ⟨⟨hn, L, hL, hfin, hBeq, hoff⟩, hg⟩ := h
  have hAB : A ≤ B := by rw [hBeq]; exact le_normalizationIn A L hL
  have hsub : P' ⊆ spanIn A P := by
    rw [hA]; exact fun x hx => Submodule.subset_span hx
  exact ⟨⟨hn, L, hL, hfin, hBeq, isEtaleAwayFrom_congr_spanIn hAB hP hP' hsub hoff⟩, isGood_congr_spanIn K F hB hg⟩

end Foliation.AllRanks.Global.FieldCriterion
