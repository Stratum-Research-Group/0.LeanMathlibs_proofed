import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TrivialSeminormOnPieces
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm

universe u

namespace normalizedBlowupGeneratorChart

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem normalization_le {A R : Subalgebra k L} (hR : IsIntegrallyClosedIn k R) (h : A ≤ R) : normalization A ≤ R := fun x hx =>
  hR x (IntegralClosureLocalization.isIntegral_of_le h (IntegralClosureLocalization.mem_normalization_iff.1 hx))

theorem isUnitIn_of_le {A B : Subalgebra k L} (h : A ≤ B) {x : L} (hx : IsUnitIn A x) : IsUnitIn B x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem div_mem_of_mem_spanIn {T M : Subalgebra k L} (hTM : T ≤ M) {S : Set L} {g : L}
    (hS : ∀ s ∈ S, s / g ∈ M) {f : L} (hf : f ∈ spanIn T S) : f / g ∈ M := by
  rw [spanIn, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact mul_mem (hTM a.2) hx

theorem exists_isUnitIn_div_of_mem_spanIn {T R : Subalgebra k L} (hTR : T ≤ R) (hloc : IsLocalSubalgebra k R) {S : Set L} {j : L}
    (hJ : ∀ s ∈ S, s / j ∈ R) {f : L} (hf : f ∈ spanIn T S) (hu : IsUnitIn R (f / j)) :
    ∃ s ∈ S, IsUnitIn R (s / j) := by
  rw [spanIn, SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact ⟨x, hx, hu⟩
  | zero => exact absurd (zero_div j) hu.2.1
  | add x y hx hy ihx ihy =>
    rw [add_div] at hu
    exact (hloc _ (div_mem_of_mem_spanIn hTR hJ hx) _ (div_mem_of_mem_spanIn hTR hJ hy) hu).elim ihx ihy
  | smul a x hx ih =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc] at hu
    exact ih ((isUnitIn_mul_iff (hTR a.2) (div_mem_of_mem_spanIn hTR hJ hx)).1 hu).2

end normalizedBlowupGeneratorChart

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupGeneratorChart

variable (k : Type u) [CommRing k]

theorem normalizedBlowupGeneratorChart : NormalizedBlowupGeneratorChart k := by
  intro L _ _ Ag Q S j R1 hQ _hAg hSA hj hj0 hR1
  obtain ⟨P, hP, rfl⟩ := hR1
  have hAgT : Ag ≤ localizationAt Ag Q := le_localizationAt Ag Q
  have hTad : localizationAt Ag Q ≤ Algebra.adjoin k (((localizationAt Ag Q : Subalgebra k L) : Set L) ∪
      (fun f => f / j) '' spanIn (localizationAt Ag Q) S) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBnR := le_localizationAt (normalization (Algebra.adjoin k (((localizationAt Ag Q : Subalgebra k L) : Set L) ∪
      (fun f => f / j) '' spanIn (localizationAt Ag Q) S))) P
  have hadR := (IntegralClosureLocalization.le_normalization _).trans hBnR
  have hTR := hTad.trans hadR
  have hJR : ∀ f ∈ spanIn (localizationAt Ag Q) S, f / j ∈ localizationAt _ P := fun f hf =>
    hadR (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hloc := isLocalSubalgebra_localizationAt k _ P hP
  have hicl := integrallyClosedLocalization k L _ P hP (integrallyClosedNormalization k L _)
  have hSs : ∀ s ∈ S, s ∈ spanIn (localizationAt Ag Q) S := fun s hs => Submodule.subset_span hs
  obtain ⟨g, hgS, hu⟩ := exists_isUnitIn_div_of_mem_spanIn hTR hloc (fun s hs => hJR s (hSs s hs)) hj
    (by rw [div_self hj0]; exact isUnitIn_one _)
  have hg0 : g ≠ 0 := fun h => hu.2.1 (by rw [h, zero_div])
  refine ⟨g, hgS, hg0, hu, ?_⟩
  set R1 := localizationAt (normalization (Algebra.adjoin k (((localizationAt Ag Q : Subalgebra k L) : Set L) ∪
      (fun f => f / j) '' spanIn (localizationAt Ag Q) S))) P with hR1def
  have hjgR : j / g ∈ R1 := by rw [← inv_div]; exact hu.2.2
  have hjgU : IsUnitIn R1 (j / g) := ⟨hjgR, div_ne_zero hj0 hg0, by rw [inv_div]; exact hu.1⟩
  have hsg : ∀ s ∈ S, s / g ∈ R1 := fun s hs => by
    have e : s / g = s / j * (j / g) := by field_simp
    rw [e]; exact mul_mem (hJR s (hSs s hs)) hjgR
  set Bg := normalization (Algebra.adjoin k ((Ag : Set L) ∪ (fun f => f / g) '' S)) with hBgdef
  have hBgR : Bg ≤ R1 := normalization_le hicl (Algebra.adjoin_le (by
    rintro x (hx | ⟨s, hs, rfl⟩)
    exacts [hTR (hAgT hx), hsg s hs]))
  let P' : Ideal Bg :=
    { carrier := {b | ¬ IsUnitIn R1 (b : L)}
      add_mem' := fun {a b} ha hb h => (hloc _ (hBgR a.2) _ (hBgR b.2) h).elim ha hb
      zero_mem' := fun h => h.2.1 rfl
      smul_mem' := fun c b hb h => hb ((isUnitIn_mul_iff (hBgR c.2) (hBgR b.2)).1 h).2 }
  have hmem : ∀ b : Bg, b ∈ P' ↔ ¬ IsUnitIn R1 (b : L) := fun _ => Iff.rfl
  have hP' : P'.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 (fun h => (hmem 1).1 h (isUnitIn_one R1)), ?_⟩
    intro x y hxy
    by_contra hc
    rw [not_or, hmem, hmem, not_not, not_not] at hc
    exact (hmem _).1 hxy ((isUnitIn_mul_iff (hBgR x.2) (hBgR y.2)).2 hc)
  refine ⟨P', hP', le_antisymm ?_ ?_⟩
  swap
  · exact Algebra.adjoin_le (by
      rintro x (hx | ⟨b, hb, rfl⟩)
      exacts [hBgR hx, (not_not.1 ((hmem b).not.1 hb)).2.2])
  have hBgM : Bg ≤ localizationAt Bg P' := le_localizationAt Bg P'
  have hMicl := integrallyClosedLocalization k L Bg P' hP' (integrallyClosedNormalization k L _)
  have key : ∀ m ∈ localizationAt Bg P', IsUnitIn R1 m → m⁻¹ ∈ localizationAt Bg P' := by
    intro m hm hmu
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hP').1 hm
    have hbU : IsUnitIn R1 (b : L) := not_not.1 ((hmem b).not.1 hb)
    have ha : a ∉ P' := by
      rw [hmem, not_not]
      have e : (a : L) = a / b * b := by field_simp [coe_ne_zero_of_not_mem hb]
      rw [e]; exact (isUnitIn_mul_iff hmu.1 hbU.1).2 ⟨hmu, hbU⟩
    rw [inv_div]; exact (mem_localizationAt_iff hP').2 ⟨b, a, ha, rfl⟩
  have hAgBg : Ag ≤ Bg := fun x hx => IntegralClosureLocalization.le_normalization _ (Algebra.subset_adjoin (Or.inl hx))
  have hTM : localizationAt Ag Q ≤ localizationAt Bg P' := Algebra.adjoin_le (by
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact hBgM (hAgBg hx)
    · have := key _ (hBgM (hAgBg a.2)) (isUnitIn_of_le hTR (isUnitIn_localizationAt ha))
      exact this)
  have hSgM : ∀ s ∈ S, s / g ∈ localizationAt Bg P' := fun s hs =>
    hBgM (IntegralClosureLocalization.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)))
  have hgjM : g / j ∈ localizationAt Bg P' := by
    have := key _ (div_mem_of_mem_spanIn hTM hSgM hj) hjgU
    rwa [inv_div] at this
  have hBnM : normalization (Algebra.adjoin k (((localizationAt Ag Q : Subalgebra k L) : Set L) ∪
      (fun f => f / j) '' spanIn (localizationAt Ag Q) S)) ≤ localizationAt Bg P' := normalization_le hMicl (Algebra.adjoin_le (by
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hTM hx
    · have e : f / j = f / g * (g / j) := by field_simp
      show f / j ∈ localizationAt Bg P'
      rw [e]; exact mul_mem (div_mem_of_mem_spanIn hTM hSgM hf) hgjM))
  exact Algebra.adjoin_le (by
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hBnM hx
    · exact key _ (hBnM b.2) (isUnitIn_localizationAt hb))

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
