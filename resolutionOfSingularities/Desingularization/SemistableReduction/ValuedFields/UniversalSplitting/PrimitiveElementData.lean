import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SeparableAdjoin
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {A : Type*} [Field A]

def PrimitiveElementData (ι : A →+* Q) (B : Set Q) : Prop :=
  ∀ z ∈ B, ∀ g : A[X], (∀ i, ‖ι (g.coeff i)‖ ≤ 1) → ‖z‖ ≤ 1 → ‖(g.map ι).eval z‖ < 1 →
    ‖(derivative (g.map ι)).eval z‖ = 1 → ∃ c : A, ‖z - ι c‖ < 1

variable (ι : A →+* Q)

def IntegralSubring : Subring A where
  carrier := {a | ‖ι a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def valuationRingInclusion : IntegralSubring ι →+* stalk Q where
  toFun a := ⟨ι a, mem_integers.2 a.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

noncomputable def reductionMap : IntegralSubring ι →+* residueRing Q := (IsLocalRing.residue (stalk Q)).comp (valuationRingInclusion ι)

lemma residueRingHom_apply (a : IntegralSubring ι) : reductionMap ι a = restriction (ι a) := by
  rw [residue_algebraMap _ a.2]; rfl

noncomputable def residueFieldMap : Subfield (residueRing Q) where
  carrier := Set.range (reductionMap ι)
  mul_mem' {a b} ha hb := (reductionMap ι).range.mul_mem ha hb
  one_mem' := (reductionMap ι).range.one_mem
  add_mem' {a b} ha hb := (reductionMap ι).range.add_mem ha hb
  zero_mem' := (reductionMap ι).range.zero_mem
  neg_mem' {a} ha := (reductionMap ι).range.neg_mem ha
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    by_cases h : reductionMap ι a = 0
    · rw [h, _root_.inv_zero]; exact ⟨0, map_zero _⟩
    have h1 : ‖ι a‖ = 1 := (residue_ne_zero_iff a.2).1 (by rwa [← residueRingHom_apply])
    have ha0 : (a : A) ≠ 0 := by intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨⟨(a : A)⁻¹, by show ‖ι _‖ ≤ 1; rw [map_inv₀, norm_inv, h1, inv_one]⟩, ?_⟩
    rw [residueRingHom_apply, residueRingHom_apply, map_inv₀, residue_inv h1]

lemma mem_residueField {θ : residueRing Q} : θ ∈ residueFieldMap ι ↔ ∃ a : A, ‖ι a‖ ≤ 1 ∧ restriction (ι a) = θ := by
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, (residueRingHom_apply ι a).symm⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, residueRingHom_apply ι _⟩

noncomputable def reductionMapField : IntegralSubring ι →+* residueFieldMap ι := (reductionMap ι).codRestrict (residueFieldMap ι) fun a => ⟨a, rfl⟩

lemma residueFieldHom_coe (a : IntegralSubring ι) : ((reductionMapField ι a : residueFieldMap ι) : residueRing Q) = reductionMap ι a := rfl

noncomputable def liftPolynomial (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) : (IntegralSubring ι)[X] :=
  g.toSubring (IntegralSubring ι) (by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
    exact hg i)

lemma map_liftPolynomial (g : A[X]) (hg) : (liftPolynomial ι g hg).map (IntegralSubring ι).subtype = g :=
  Polynomial.map_toSubring _ _ _

lemma ring_eq : ι.comp (IntegralSubring ι).subtype = (stalk Q).subtype.comp (valuationRingInclusion ι) := by ext; rfl

lemma eval_residue (g' : (IntegralSubring ι)[X]) {z : Q} (hz : ‖z‖ ≤ 1) :
    ‖((g'.map (IntegralSubring ι).subtype).map ι).eval z‖ ≤ 1 ∧
    restriction (((g'.map (IntegralSubring ι).subtype).map ι).eval z) = (g'.map (reductionMap ι)).eval (restriction z) := by
  have e1 : (g'.map (IntegralSubring ι).subtype).map ι = (g'.map (valuationRingInclusion ι)).map (stalk Q).subtype := by
    rw [Polynomial.map_map, Polynomial.map_map, ring_eq]
  have e2 : ((g'.map (IntegralSubring ι).subtype).map ι).eval z =
      (((g'.map (valuationRingInclusion ι)).eval ⟨z, mem_integers.2 hz⟩ : stalk Q) : Q) := by
    rw [e1, Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (stalk Q).subtype ⟨z, mem_integers.2 hz⟩
  have hn : ‖((g'.map (IntegralSubring ι).subtype).map ι).eval z‖ ≤ 1 := by
    rw [e2]; exact mem_integers.1 (Subtype.prop _)
  refine ⟨hn, ?_⟩
  rw [residue_algebraMap _ hn, residue_algebraMap _ hz]
  have e3 : (⟨((g'.map (IntegralSubring ι).subtype).map ι).eval z, mem_integers.2 hn⟩ : stalk Q) =
      (g'.map (valuationRingInclusion ι)).eval ⟨z, mem_integers.2 hz⟩ := Subtype.ext e2
  rw [e3, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map]; rfl

lemma isSeparable_residue (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ ≤ 1) {z : Q} (hz : ‖z‖ ≤ 1)
    (h1 : ‖(g.map ι).eval z‖ < 1) (h2 : ‖(derivative (g.map ι)).eval z‖ = 1) :
    IsSeparable (residueFieldMap ι) (restriction z) := by
  set g' := liftPolynomial ι g hg
  have hg' : g'.map (IntegralSubring ι).subtype = g := map_liftPolynomial ι g hg
  refine isSeparable_of_root (g'.map (reductionMapField ι)) (restriction z) ?_ ?_
  · rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
    have : (algebraMap (residueFieldMap ι) (residueRing Q)).comp (reductionMapField ι) = reductionMap ι := by ext; rfl
    rw [this, ← (eval_residue ι g' hz).2, hg', residue_eq_zero_iff (by rw [← hg']; exact (eval_residue ι g' hz).1)]
    exact h1
  · rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, Polynomial.map_map]
    have : (algebraMap (residueFieldMap ι) (residueRing Q)).comp (reductionMapField ι) = reductionMap ι := by ext; rfl
    rw [this, derivative_map, ← (eval_residue ι (derivative g') hz).2]
    have hd : ((derivative g').map (IntegralSubring ι).subtype).map ι = derivative (g.map ι) := by
      rw [← derivative_map, hg', derivative_map]
    rw [hd, residue_ne_zero_iff (by rw [h2])]; exact h2

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
