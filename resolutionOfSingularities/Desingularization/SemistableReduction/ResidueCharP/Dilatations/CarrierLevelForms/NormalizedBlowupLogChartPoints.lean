import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartNormalizedBlowup
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturationNormalEtale
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

section
variable {k F : Type u} [Field k] {vk : Valuation k NNReal} [Field F] [Algebra k F]

theorem mul_mem_span {R : Subalgebra vk.integer F} {V : Set F} {a x : F} (ha : a ∈ R) (hx : x ∈ span R V) : a * x ∈ span R V :=
  Submodule.smul_mem _ (⟨a, ha⟩ : R) hx

theorem mem_span_of_le {A R : Subalgebra vk.integer F} (h : A ≤ R) {V : Set F} {x : F} (hx : x ∈ span A V) : x ∈ span R V := by
  refine Submodule.span_induction (p := fun y _ => y ∈ span R V) (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun a y _ hy => ?_) hx
  exact mul_mem_span (h a.2) hy

theorem mem_span_of_isUnitIn_mul_mem {R : Subalgebra vk.integer F} {V : Set F} {u x : F} (hu : IsUnitIn R u) (h : u * x ∈ span R V) : x ∈ span R V := by
  have h1 := mul_mem_span hu.2.2 h
  rwa [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul] at h1

theorem isUnitIn_mul_of_isUnitIn_of_isUnitIn {R : Subalgebra vk.integer F} {a b : F} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_left_of_mul {R : Subalgebra vk.integer F} {a b : F} (ha : a ∈ R) (hb : b ∈ R) (h : IsUnitIn R (a * b)) : IsUnitIn R a := by
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.2.1
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨ha, ha0, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
  rw [this]; exact R.mul_mem hb h.2.2

theorem exists_isUnitIn_mul_mem_span_of_isLocalizationOf [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer F} (hR : IsLocalizationOf A R) {U V : Set F} (hU : U.Finite) (h : U ⊆ span R V) :
    ∃ f ∈ A, IsUnitIn R f ∧ ∀ x ∈ U, f * x ∈ span A V := by
  induction U, hU using Set.Finite.induction_on with
  | empty => exact ⟨1, A.one_mem, ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩, fun x hx => hx.elim⟩
  | @insert a U _ _ ih =>
    obtain ⟨f, hfA, hfU, hf⟩ := ih ((Set.subset_insert a U).trans h)
    obtain ⟨b, hbA, hbU, hb⟩ := (hB.span_loc hR).1 (h (Set.mem_insert a U))
    refine ⟨f * b, A.mul_mem hfA hbA, isUnitIn_mul_of_isUnitIn_of_isUnitIn hfU hbU, ?_⟩
    rintro x (rfl | hx)
    · rw [mul_assoc]; exact mul_mem_span hfA hb
    · rw [mul_right_comm]; exact (mul_comm b (f * x)) ▸ mul_mem_span hbA (hf x hx)
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem monomialIdealGeneratedByTermsNear_of_logChartMonomials (L : FunctionFieldFormOver g B K) (hB : SpecLocalizationProperties L.valuation) (hM : LogChartMonomialsUnitTimesTerm.{u}) : MonomialIdealGeneratedByTermsNear L := by
  intro X' J A' r s m t e z S hJ hch hAX hSA hmono
  classical
  obtain ⟨S₀, hS₀fin, hS₀A, -, hS₀⟩ := hJ A' hch.1 hAX
  have hLoc := hB.spec_iff.1 hSA
  have hAS : A' ≤ S := hLoc.2.1
  have hJS : J S = span S S₀ := hS₀ S hSA
  have hmono' : J S = span S (J S ∩ monomials L.uniformizerIdeal S) := hmono
  have htA : ∀ q ∈ polytopeMonoid L.toDiscreteSubfieldOver t, monomialTerm e q ∈ A' := fun q hq => hch.2.2.1.1 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
  have hspan : span S (monomialTerm e '' {q | q ∈ polytopeMonoid L.toDiscreteSubfieldOver t ∧ q.1 ≠ 0 ∧ monomialTerm e q ∈ J S}) = J S := by
    apply Set.Subset.antisymm
    · rw [hJS]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hq.2.2
    · intro x hx
      refine (Submodule.span_le.2 ?_ : Submodule.span S (J S ∩ monomials L.uniformizerIdeal S) ≤ Submodule.span S _) ((Set.ext_iff.1 hmono' x).1 hx)
      rintro y ⟨hyJ, hyM⟩
      obtain ⟨q, hq, hq0, hu⟩ := hM kk g B K L A' r s m t e z hch S hSA y hyM
      have hτ0 : monomialTerm e q ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq0
      have hy0 : y ≠ 0 := hyM.2.1
      have hτJ : monomialTerm e q ∈ J S := by
        rw [hJS] at hyJ ⊢
        have h1 := mul_mem_span hu.2.2 hyJ
        have h2 : (y / monomialTerm e q)⁻¹ * y = monomialTerm e q := by field_simp
        rwa [h2] at h1
      have h3 : y = (y / monomialTerm e q) * monomialTerm e q := by field_simp
      rw [h3]
      exact mul_mem_span hu.1 (Submodule.subset_span ⟨q, ⟨hq, hq0, hτJ⟩, rfl⟩)
  obtain ⟨Tq, hTq, hTqfin, hTspan⟩ := (Set.exists_subset_image_finite_and
    (p := fun T => span S T = span S (monomialTerm e '' {q | q ∈ polytopeMonoid L.toDiscreteSubfieldOver t ∧ q.1 ≠ 0 ∧ monomialTerm e q ∈ J S}))).1
    (hB.fin_span (A := S) ⟨S₀, hS₀fin, by rw [hspan, hJS]⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hAS (htA q hq.1)))
  rw [hspan, hJS] at hTspan
  obtain ⟨f1, hf1A, hf1U, hf1⟩ := exists_isUnitIn_mul_mem_span_of_isLocalizationOf hB hLoc.2 hS₀fin (V := monomialTerm e '' Tq) (by rw [hTspan]; exact Submodule.subset_span)
  obtain ⟨f2, hf2A, hf2U, hf2⟩ := exists_isUnitIn_mul_mem_span_of_isLocalizationOf hB hLoc.2 (hTqfin.image (monomialTerm e)) (V := S₀) (by rw [← hTspan]; exact Submodule.subset_span)
  have hfU := isUnitIn_mul_of_isUnitIn_of_isUnitIn hf1U hf2U
  refine ⟨f1 * f2, A'.mul_mem hf1A hf2A, hfU, hTqfin.toFinset, fun q hq => ?_, ?_⟩
  · have := hTq (hTqfin.mem_toFinset.1 hq)
    exact ⟨this.1, this.2.1⟩
  · rw [Set.Finite.coe_toFinset]
    refine ⟨?_, fun R hR => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact Algebra.subset_adjoin (Or.inl (htA q (hTq hq).1))
    · rw [(hB.away_chart hch.1 (A'.mul_mem hf1A hf2A) hfU.2.1).2] at hR
      have hAR : A' ≤ R := (hB.spec_iff.1 hR.1).2.1
      have hu1 : IsUnitIn R f1 := isUnitIn_left_of_mul (hAR hf1A) (hAR hf2A) hR.2
      have hu2 : IsUnitIn R f2 := isUnitIn_left_of_mul (hAR hf2A) (hAR hf1A) (mul_comm f1 f2 ▸ hR.2)
      rw [hS₀ R hR.1]
      apply Set.Subset.antisymm
      · exact Submodule.span_le.2 fun x hx => mem_span_of_isUnitIn_mul_mem hu1 (mem_span_of_le hAR (hf1 x hx))
      · exact Submodule.span_le.2 fun x hx => mem_span_of_isUnitIn_mul_mem hu2 (mem_span_of_le hAR (hf2 x hx))

end

end Desingularization.SemistableReduction.LevelIdeals
