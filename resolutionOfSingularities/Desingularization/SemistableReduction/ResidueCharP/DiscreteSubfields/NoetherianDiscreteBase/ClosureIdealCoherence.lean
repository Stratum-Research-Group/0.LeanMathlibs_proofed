import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.NoetherianSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VarietyProperties
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K]

private theorem mem_localizationAt_of_mem_subalgebra {A : Subalgebra vk.integer K} (p : Ideal A) {x : K} (hx : x ∈ A) : x ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inl hx)

private theorem inv_coe_mem_localizationAt_of_not_mem {A : Subalgebra vk.integer K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K)⁻¹ ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

private theorem mem_span_of_le_of_mem_span {A R : Subalgebra vk.integer K} (h : A ≤ R) (T : Set K) {x : K} (hx : x ∈ span A T) :
    x ∈ span R T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ (⟨(r : K), h r.2⟩ : R) hx

private theorem mul_mem_span_of_mem_of_mem_span {R : Subalgebra vk.integer K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R T) :
    r * x ∈ span R T := Submodule.smul_mem _ (⟨r, hr⟩ : R) hx

private theorem localizationAt_antitone {A : Subalgebra vk.integer K} {p q : Ideal A} (h : p ≤ q) : localizationAt A q ≤ localizationAt A p := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact mem_localizationAt_of_mem_subalgebra p hx
  · exact inv_coe_mem_localizationAt_of_not_mem (fun hbp => hb (h hbp))

private theorem mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn (R : Subalgebra vk.integer K) {a b : K} (ha : a ∈ R) (hb : b ∈ nonunitsIn R) : a * b ∈ nonunitsIn R := by
  refine ⟨R.mul_mem ha hb.1, fun ⟨_, h0, hi⟩ => hb.2 ⟨hb.1, right_ne_zero_of_mul h0, ?_⟩⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
  have : a * (a * b)⁻¹ = b⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  rw [← this]; exact R.mul_mem ha hi

variable [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

private theorem exists_mul_eq_of_mem_nonunitsIn {A : Subalgebra vk.integer K} {P : Ideal A} (hP : P.IsPrime) {x : K}
    (hx : x ∈ nonunitsIn (localizationAt A P)) : ∃ a b : A, b ∉ P ∧ a ∈ P ∧ x * b = a := by
  obtain ⟨a, b, hb, h⟩ := DiscreteBaseLocalization.exists_mul_eq_of_mem_localizationAt hP hx.1
  refine ⟨a, b, hb, ?_, h⟩
  by_contra ha
  apply hx.2
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact ha (by rw [show a = 0 from Subtype.ext (by rw [← h]; simp)]; exact P.zero_mem)
  refine ⟨hx.1, hx0, ?_⟩
  have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
  have : x⁻¹ = (b : K) * (a : K)⁻¹ := by rw [← h]; field_simp
  rw [this]
  exact Subalgebra.mul_mem _ (mem_localizationAt_of_mem_subalgebra P b.2) (inv_coe_mem_localizationAt_of_not_mem ha)

private theorem mem_nonunitsIn_localizationAt_of_mul_eq {A : Subalgebra vk.integer K} {P : Ideal A} (hP : P.IsPrime) {x : K}
    (hx : x ∈ localizationAt A P) {a b : A} (hb : b ∉ P) (ha : a ∈ P) (h : x * b = a) : x ∈ nonunitsIn (localizationAt A P) := by
  refine ⟨hx, fun ⟨_, hx0, hi⟩ => ?_⟩
  obtain ⟨a'', b'', hb'', h''⟩ := DiscreteBaseLocalization.exists_mul_eq_of_mem_localizationAt hP hi
  have : a * a'' = b * b'' := Subtype.ext (by
    push_cast; rw [← h, ← h'']; field_simp)
  exact (hP.mem_or_mem (this ▸ P.mul_mem_right a'' ha)).elim hb hb''

private theorem add_mem_nonunitsIn_localizationAt_of_isPrime_of_mem {A : Subalgebra vk.integer K} {P : Ideal A} (hP : P.IsPrime) {x y : K}
    (hx : x ∈ nonunitsIn (localizationAt A P)) (hy : y ∈ nonunitsIn (localizationAt A P)) : x + y ∈ nonunitsIn (localizationAt A P) := by
  obtain ⟨a, b, hb, ha, h⟩ := exists_mul_eq_of_mem_nonunitsIn hP hx
  obtain ⟨a', b', hb', ha', h'⟩ := exists_mul_eq_of_mem_nonunitsIn hP hy
  refine mem_nonunitsIn_localizationAt_of_mul_eq hP (Subalgebra.add_mem _ hx.1 hy.1) (a := a * b' + a' * b) (b := b * b')
    (fun hm => (hP.mem_or_mem hm).elim hb hb')
    (P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ ha')) ?_
  push_cast; rw [← h, ← h']; ring

private theorem exists_finite_span_eq_prime_of_isDiscreteBase (hD : IsDiscreteBase vk) (A : Subalgebra vk.integer K) (hFG : A.FG) (p : Ideal A) :
    ∃ T : Set K, T.Finite ∧ T ⊆ {x | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} ∧ {x | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} = span A T := by
  obtain ⟨T, hTf, hT⟩ := exists_finite_eq_span_of_isNoetherianRing (hD.isNoetherianRing_of_fg A hFG) {x | ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ p} (fun x hx => hx.1)
    ⟨A.zero_mem, p.zero_mem⟩ (fun x hx y hy => ⟨A.add_mem hx.1 hy.1, p.add_mem hx.2 hy.2⟩)
    (fun a ha x hx => ⟨A.mul_mem ha hx.1, p.mul_mem_left ⟨a, ha⟩ hx.2⟩)
  exact ⟨T, hTf, fun x hx => by rw [hT]; exact Submodule.subset_span hx, hT⟩

theorem isCoherentIdealSheaf_closureIdeal_of_isDiscreteBase (hD : IsDiscreteBase vk) {W : ModelSpace vk K} {ξ : Subalgebra vk.integer K} (hW : IsSeparatedVariety W) (hξ : ξ ∈ W) (hne : ξ ≠ ⊤) :
    IsCoherentIdealSheaf W (closureIdeal ξ) := by
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk := DiscreteBaseLocalization.specLocalization_of_isDiscreteBase hD
  have hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties vk hB (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties vk hB)
  intro A hA hsub
  by_cases hle : A ≤ ξ
  · have hξA : ξ ∈ spec A := hV.chart_mem hW hsub hξ hle
    obtain ⟨p, hp, hmem, hξeq, -⟩ := hB.atPrime hle hξA
    obtain ⟨T, hTf, hTp, hT⟩ := exists_finite_span_eq_prime_of_isDiscreteBase hD A hA.1 p
    have hTA : T ⊆ A := fun x hx => (hTp hx).1
    have hpT : ∀ a : A, a ∈ p → (a : K) ∈ span A T := fun a ha => by
      rw [← hT]; exact ⟨a.2, ha⟩
    have hNadd : ∀ x y : K, x ∈ nonunitsIn ξ → y ∈ nonunitsIn ξ → x + y ∈ nonunitsIn ξ := by
      intro x y hx hy
      rw [hξeq] at hx hy ⊢
      exact add_mem_nonunitsIn_localizationAt_of_isPrime_of_mem hp hx hy
    refine ⟨T, hTf, hTA, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      apply hne
      have hp0 : ∀ a : A, a ∈ p → (a : K) = 0 := by
        intro a ha
        have := hpT a ha
        have hle0 : Submodule.span A T ≤ ⊥ := Submodule.span_le.mpr (fun t ht => by
          rw [hall t ht]; exact Submodule.zero_mem _)
        exact (Submodule.mem_bot A).mp (hle0 this)
      refine eq_top_iff.mpr fun x _ => ?_
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
      have hbp : (⟨b, hb⟩ : A) ∉ p := fun h => hb0 (hp0 _ h)
      have hbi : b⁻¹ ∈ ξ := by rw [hξeq]; exact inv_coe_mem_localizationAt_of_not_mem hbp
      rw [div_eq_mul_inv]
      exact ξ.mul_mem (hle ha) hbi
    · rintro R ⟨q, hq, rfl⟩
      have hAR : A ≤ localizationAt A q := fun x hx => mem_localizationAt_of_mem_subalgebra q hx
      apply Set.Subset.antisymm
      · rintro x ⟨hxR, hx⟩
        by_cases hRξ : localizationAt A q ≤ ξ
        · obtain ⟨a, b, hb, hab⟩ := DiscreteBaseLocalization.exists_mul_eq_of_mem_localizationAt hq hxR
          have haN : (a : K) ∈ nonunitsIn ξ := by
            rw [← hab, mul_comm]; exact mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn ξ (hle b.2) (hx hRξ)
          have hap : a ∈ p := (hmem a).mpr haN.2
          have hb0 : (b : K) ≠ 0 := fun h0 => hb (by
            have : b = 0 := Subtype.ext h0
            rw [this]; exact q.zero_mem)
          have hxe : x = (b : K)⁻¹ * a := by rw [← hab, mul_comm x, inv_mul_cancel_left₀ hb0]
          rw [hxe]
          exact mul_mem_span_of_mem_of_mem_span (inv_coe_mem_localizationAt_of_not_mem hb) (mem_span_of_le_of_mem_span hAR T (hpT a hap))
        · have : ∃ t : A, t ∈ p ∧ t ∉ q := by
            by_contra hno
            push Not at hno
            exact hRξ (hξeq ▸ localizationAt_antitone hno)
          obtain ⟨t, htp, htq⟩ := this
          have ht0 : (t : K) ≠ 0 := fun h0 => htq (by
            have : t = 0 := Subtype.ext h0
            rw [this]; exact q.zero_mem)
          have hxe : x = (x * (t : K)⁻¹) * t := by rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
          rw [hxe]
          exact mul_mem_span_of_mem_of_mem_span ((localizationAt A q).mul_mem hxR (inv_coe_mem_localizationAt_of_not_mem htq)) (mem_span_of_le_of_mem_span hAR T (hpT t htp))
      · intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          refine ⟨hAR (hTA hx), fun _ => ⟨hle (hTA hx), ?_⟩⟩
          exact (hmem ⟨x, hTA hx⟩).mp (hTp hx).2
        | zero => exact ⟨zero_mem _, fun _ => ⟨zero_mem _, fun h => h.2.1 rfl⟩⟩
        | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, fun h => hNadd x y (hx.2 h) (hy.2 h)⟩
        | smul r x _ hx => exact ⟨mul_mem r.2 hx.1, fun h => mul_mem_nonunitsIn_of_mem_of_mem_nonunitsIn ξ (h r.2) (hx.2 h)⟩
  · refine ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩, ?_⟩
    · rintro _ rfl; exact A.one_mem
    · rintro R ⟨q, hq, rfl⟩
      have hAR : A ≤ localizationAt A q := fun x hx => mem_localizationAt_of_mem_subalgebra q hx
      apply Set.Subset.antisymm
      · rintro x ⟨hxR, -⟩
        have : x = x * 1 := (mul_one x).symm
        rw [this]
        exact mul_mem_span_of_mem_of_mem_span hxR (Submodule.subset_span rfl)
      · intro x hx
        refine ⟨?_, fun h => absurd (hAR.trans h) hle⟩
        induction hx using Submodule.span_induction with
        | mem x hx => rw [hx]; exact one_mem _
        | zero => exact zero_mem _
        | add x y _ _ hx hy => exact add_mem hx hy
        | smul r x _ hx => exact mul_mem r.2 hx

end

theorem isCoherentIdealSheaf_closureIdeal_over_subfield {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) {K : Type u} [Field K] [Algebra L.E K]
    {W : ModelSpace L.valuation K} {ξ : Subalgebra L.valuation.integer K} (hW : IsSeparatedVariety W) (hξ : ξ ∈ W) (hne : ξ ≠ ⊤) : IsCoherentIdealSheaf W (closureIdeal ξ) :=
  isCoherentIdealSheaf_closureIdeal_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L) hW hξ hne

end Desingularization.SemistableReduction.LevelIdeals
