import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.StandardCoordinates
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_monic_irreducible_factor {σ : Type} (φ : (MvPolynomial σ k)[X] →+* Ω)
    {G : (MvPolynomial σ k)[X]} (hG : G.Monic) (h0 : φ G = 0) :
    ∃ g : (MvPolynomial σ k)[X], g.Monic ∧ Irreducible g ∧ g ∣ G ∧ φ g = 0 := by
  classical
  have hG0 : G ≠ 0 := hG.ne_zero
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hG0
  have hprod : φ (UniqueFactorizationMonoid.factors G).prod = 0 := by
    have h1 : φ ((UniqueFactorizationMonoid.factors G).prod * (u : (MvPolynomial σ k)[X])) = 0 := by
      rw [hu]; exact h0
    rw [map_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
  obtain ⟨p, hp, hp0⟩ := hprod
  have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp
  have hdvd : p ∣ G := UniqueFactorizationMonoid.dvd_of_mem_factors hp
  obtain ⟨q, hq⟩ := hdvd
  have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hq]; exact hG
  have hunit : IsUnit p.leadingCoeff := ⟨⟨_, _, hlc, by rw [mul_comm]; exact hlc⟩, rfl⟩
  obtain ⟨v, hv⟩ := hunit
  refine ⟨C (↑v⁻¹ : MvPolynomial σ k) * p, ?_, ?_, ?_, ?_⟩
  · apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [← hv]; simp
  · have : Associated p (C (↑v⁻¹ : MvPolynomial σ k) * p) :=
      ⟨(Units.map (C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).toMonoidHom v⁻¹), by
        simp [mul_comm]⟩
    exact this.irreducible hirr
  · refine ⟨C (↑v : MvPolynomial σ k) * q, ?_⟩
    rw [hq]
    calc p * q = C ((↑v⁻¹ : MvPolynomial σ k) * ↑v) * p * q := by simp
      _ = C (↑v⁻¹ : MvPolynomial σ k) * p * (C (↑v : MvPolynomial σ k) * q) := by
        rw [C_mul]; ring
  · rw [map_mul, hp0, mul_zero]

theorem aeval_mem_of_forall_mem {σ : Type*} {R : Subalgebra k Ω} {t : σ → Ω} (ht : ∀ i, t i ∈ R)
    (p : MvPolynomial σ k) : MvPolynomial.aeval t p ∈ R := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact R.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (ht i)

theorem eq_one_of_mul_eq_one_of_le_one {w : Valuation Ω ℝ≥0} {a b : Ω} (h : w (a * b) = 1) (ha : w a ≤ 1) (hb : w b ≤ 1) :
    w a = 1 := by
  rw [map_mul] at h
  refine le_antisymm ha (not_lt.mp fun hlt => ?_)
  have : w a * w b < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  rw [h] at this; exact lt_irrefl _ this

theorem eval_derivative_mul_of_eval_eq_zero {σ : Type*} (ψ : MvPolynomial σ k →+* Ω) {g h : (MvPolynomial σ k)[X]} {θ : Ω}
    (hg : (g.map ψ).eval θ = 0) :
    (derivative ((g * h).map ψ)).eval θ = (derivative (g.map ψ)).eval θ * (h.map ψ).eval θ := by
  simp [Polynomial.map_mul, derivative_mul, hg]

section
variable {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def coordsInField (C : MonomialChart w K) : C.CoordinateIndex → K := fun i => ⟨C.coordinates i, C.mem_field_of_mem_localRing (C.coordinates_mem i)⟩

theorem algebraicIndependent_coordinates_of_isAlgebraic (C : MonomialChart w K) {θ : Ω} (hθK : θ ∈ K)
    (hR : C.R = localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range C.coordinates))))
    (hθ : IsAlgebraic (Algebra.adjoin k (Set.range (coordsInField C))) (⟨θ, hθK⟩ : K)) :
    AlgebraicIndependent k C.coordinates := by
  set S := Algebra.adjoin k (Set.range (coordsInField C))
  let AC : Subalgebra k K := (Subalgebra.algebraicClosure S K).restrictScalars k
  have hgen : Algebra.adjoin k (insert (⟨θ, hθK⟩ : K) (Set.range (coordsInField C))) ≤ AC := by
    rw [Algebra.adjoin_le_iff]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hθ
    · exact isAlgebraic_algebraMap (⟨coordsInField C i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : S)
  have himg : K.val '' (insert (⟨θ, hθK⟩ : K) (Set.range (coordsInField C))) = insert θ (Set.range C.coordinates) := by
    rw [Set.image_insert_eq, ← Set.range_comp]; rfl
  have hB : ∀ y ∈ Algebra.adjoin k (insert θ (Set.range C.coordinates)), ∃ y' : K, y' ∈ AC ∧ (y' : Ω) = y := by
    intro y hy
    rw [← himg, ← AlgHom.map_adjoin] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨y', hgen hy', rfl⟩
  have halg : Algebra.IsAlgebraic S K := by
    constructor
    intro x
    obtain ⟨g, hg, h, hh, h0, hx⟩ := C.exists_eq_div x.2
    rw [hR] at hg hh
    obtain ⟨g1, hg1, g2, hg2, -, rfl⟩ := hg
    obtain ⟨h1, hh1, h2, hh2, -, rfl⟩ := hh
    obtain ⟨a, ha, ha'⟩ := hB _ hg1
    obtain ⟨b, hb, hb'⟩ := hB _ hg2
    obtain ⟨c, hc, hc'⟩ := hB _ hh1
    obtain ⟨d, hd, hd'⟩ := hB _ hh2
    have hxe : x = a * d * (b * c)⁻¹ := by
      apply Subtype.val_injective
      simp only [IntermediateField.coe_mul, IntermediateField.coe_inv, ha', hb', hc', hd', hx]
      field_simp
    have : a * d * (b * c)⁻¹ ∈ Subalgebra.algebraicClosure S K :=
      mul_mem (mul_mem ha hd) ((IsAlgebraic.inv_iff).mpr (mul_mem hb hc))
    rw [hxe]; exact this
  have hle : Cardinal.lift.{u} (Cardinal.mk C.CoordinateIndex) ≤ Cardinal.lift.{0} (Algebra.trdeg k K) := by
    rw [Cardinal.lift_uzero, ← C.dim_eq]; simp [add_assoc]
  have := (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k (coordsInField C) hle).1
  exact this.map' (f := K.val) Subtype.val_injective

theorem isIntegral_of_monic_eval_eq_zero (C : MonomialChart w K) {θ : Ω} (hθK : θ ∈ K) {G : (MvPolynomial C.CoordinateIndex k)[X]}
    (hm : G.Monic) (h0 : (G.map (MvPolynomial.aeval C.coordinates).toRingHom).eval θ = 0) :
    IsIntegral (Algebra.adjoin k (Set.range (coordsInField C))) (⟨θ, hθK⟩ : K) := by
  set S := Algebra.adjoin k (Set.range (coordsInField C))
  let τ : C.CoordinateIndex → S := fun i => ⟨coordsInField C i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨G.map (MvPolynomial.aeval (R := k) τ).toRingHom, hm.map _, ?_⟩
  apply Subtype.val_injective
  have hcomp : ((K.val.toRingHom.comp (algebraMap S K)).comp (MvPolynomial.aeval (R := k) τ).toRingHom) =
      (MvPolynomial.aeval C.coordinates).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [τ, coordsInField]
  have e := Polynomial.hom_eval₂ (G.map (MvPolynomial.aeval (R := k) τ).toRingHom) (algebraMap S K)
    K.val.toRingHom ⟨θ, hθK⟩
  have e2 : eval₂ (K.val.toRingHom.comp (algebraMap S K)) θ
      (G.map (MvPolynomial.aeval (R := k) τ).toRingHom) = 0 := by
    rw [eval₂_map, hcomp, ← eval_map]; exact h0
  rw [ZeroMemClass.coe_zero]
  exact e.trans e2

end
end Desingularization.SemistableReduction.Charts.StandardCoordinates

namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.StandardCoordinates

theorem chartHasMonicStandardPresentation_of_existsMonogenic {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [PerfectField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hP : ExistsMonogenicPresentation k Ω w) : ChartHasMonicStandardPresentation k Ω w := by
  intro K C
  obtain ⟨B, hB, hRB⟩ := C.exists_isAffineModel_localRing_eq
  obtain ⟨θ, G, hGm, hG0, hG1, hctr⟩ := hP B hB.1 hB.2.1 (Fin C.r ⊕ Fin C.c) C.params C.s C.W
    (fun i => by rw [← hRB]; exact C.params_mem_and_valuation_lt_one i) (fun l => by rw [← hRB]; exact C.W_mem l)
    C.resIndep (fun f hf h1 => by rw [← hRB] at hf ⊢; exact C.memIdealSpan_params hf h1)
    (by rw [← hRB]; exact C.res_sep)
  set e := Equiv.sumAssoc (Fin C.r) (Fin C.c) (Fin C.s)
  have hte : C.coordinates ∘ e = Sum.elim C.params C.W := by
    funext i; rcases i with (i | i) | i <;> rfl
  set ψ : MvPolynomial C.CoordinateIndex k →+* Ω := (MvPolynomial.aeval C.coordinates).toRingHom
  set G₁ : (MvPolynomial C.CoordinateIndex k)[X] := G.map (MvPolynomial.rename e).toRingHom
  have hmap : G₁.map ψ = G.map (MvPolynomial.aeval (Sum.elim C.params C.W)).toRingHom := by
    simp only [G₁, ψ, Polynomial.map_map]
    congr 1
    apply RingHom.ext; intro q
    simp [MvPolynomial.aeval_rename, hte]
  have hR : C.R = localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range C.coordinates))) := by
    rw [hRB, hctr, ← hte, EquivLike.range_comp]
  have hθR : θ ∈ C.R := by
    rw [hR]; exact le_localizationAtCenterSubalgebra (w := w) _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hφ : Polynomial.eval₂RingHom ψ θ G₁ = 0 := by
    rw [Polynomial.coe_eval₂RingHom, ← eval_map, hmap]; exact hG0
  obtain ⟨g, hgm, hgi, ⟨h, hgh⟩, hg0⟩ := exists_monic_irreducible_factor _ (hGm.map _) hφ
  rw [Polynomial.coe_eval₂RingHom, ← eval_map] at hg0
  have hcoef : ∀ P : (MvPolynomial C.CoordinateIndex k)[X], ∀ i, (P.map ψ).coeff i ∈ C.R := fun P i => by
    rw [coeff_map]; exact aeval_mem_of_forall_mem C.coordinates_mem _
  have hder : ∀ P : (MvPolynomial C.CoordinateIndex k)[X], (derivative (P.map ψ)).eval θ ∈ C.R := fun P =>
    Desingularization.SemistableReduction.LocalMonomialization.eval_mem (fun i => by
      rw [coeff_derivative]; exact mul_mem (hcoef P _) (add_mem (C.R.natCast_mem _) (one_mem _))) hθR
  refine ⟨algebraicIndependent_coordinates_of_isAlgebraic C (C.mem_field_of_mem_localRing hθR) hR (isIntegral_of_monic_eval_eq_zero C (C.mem_field_of_mem_localRing hθR) hgm hg0).isAlgebraic,
    θ, g, hgm, hgi, hg0, ?_, hR⟩
  have h1 : w ((derivative (G₁.map ψ)).eval θ) = 1 := by rw [hmap]; exact hG1
  rw [show G₁ = g * h from hgh, eval_derivative_mul_of_eval_eq_zero ψ hg0] at h1
  exact eq_one_of_mul_eq_one_of_le_one h1 (C.valuation_le_one (hder g)) (C.valuation_le_one (Desingularization.SemistableReduction.LocalMonomialization.eval_mem (hcoef h) hθR))

end Desingularization.SemistableReduction.Charts
