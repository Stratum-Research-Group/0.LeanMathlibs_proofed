import Desingularization.SemistableReduction.EquivariantFamilies.NewtonStep
import Desingularization.SemistableReduction.ChartsOfValuations.ChartPredicates
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c}

theorem norm_aeval_translatedCoordinates_le (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (g : MvPolynomial C.CoordinateIndex k) {b : Ω}
    (hb : ‖b‖ ≤ 1) : ‖MvPolynomial.aeval (translatedCoordinates C j b) g‖ ≤ 1 ∧
      ‖MvPolynomial.aeval (translatedCoordinates C j b) g - MvPolynomial.aeval C.coordinates g‖ ≤ ‖b‖ := by
  induction g using MvPolynomial.induction_on with
  | C a => simpa using htriv a
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1), ?_⟩
    rw [add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.2 hq.2)
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hp.1 (norm_nonneg _) (norm_translatedCoordinates_le_one C j hb n), ?_⟩
    have e : MvPolynomial.aeval (translatedCoordinates C j b) p * translatedCoordinates C j b n - MvPolynomial.aeval C.coordinates p * C.coordinates n =
        MvPolynomial.aeval (translatedCoordinates C j b) p * (translatedCoordinates C j b n - C.coordinates n) +
          (MvPolynomial.aeval (translatedCoordinates C j b) p - MvPolynomial.aeval C.coordinates p) * C.coordinates n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hp.1).trans (norm_translatedCoordinates_sub_le C j b n)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_coordinates_le_one C n)).trans hp.2

theorem isUniformLimitOfPolynomials_aeval_translatedCoordinates (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {s₀ : ℝ} (hs : s₀ ≤ 1)
    (g : MvPolynomial C.CoordinateIndex k) : IsUniformLimitOfPolynomials C.R s₀ fun b => MvPolynomial.aeval (translatedCoordinates C j b) g := by
  have hR : ∀ f ∈ C.R, ‖f‖ ≤ 1 := fun f hf => norm_le_one_of_mem_localRing C hf
  induction g using MvPolynomial.induction_on with
  | C a => simpa using isUniformLimitOfPolynomials_const (R := C.R) (s₀ := s₀) (C.R.algebraMap_mem a)
  | add p q hp hq => simpa using isUniformLimitOfPolynomials_add hp hq
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine isUniformLimitOfPolynomials_mul hR hs hp ?_ fun b hb => (norm_aeval_translatedCoordinates_le htriv p (hb.trans hs)).1
    by_cases h : n = Sum.inr (Sum.inl j)
    · simpa [translatedCoordinates, h] using isUniformLimitOfPolynomials_add (isUniformLimitOfPolynomials_const (R := C.R) (s₀ := s₀) (coordinates_mem_localRing C n)) isUniformLimitOfPolynomials_id
    · simpa [translatedCoordinates, h] using isUniformLimitOfPolynomials_const (R := C.R) (s₀ := s₀) (coordinates_mem_localRing C n)

noncomputable def coordinatesInLocalRing (C : MonomialChart (FormalFlows.normValuation Ω) K) (i : C.CoordinateIndex) : C.R := ⟨C.coordinates i, coordinates_mem_localRing C i⟩

theorem coe_aeval_coordinatesInLocalRing (g : MvPolynomial C.CoordinateIndex k) :
    ((MvPolynomial.aeval (coordinatesInLocalRing C) g : C.R) : Ω) = MvPolynomial.aeval C.coordinates g := by
  have := congrArg (fun φ : MvPolynomial C.CoordinateIndex k →ₐ[k] Ω => φ g)
    (MvPolynomial.comp_aeval (R := k) (f := coordinatesInLocalRing C) C.R.val)
  exact this

variable [IsAlgClosed Ω] {hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)}

theorem translatedPoint_aeval_coordinatesInLocalRing {b : Ω} (hb : ‖b‖ < 1) (g : MvPolynomial C.CoordinateIndex k) :
    translatedPoint C hS j b (MvPolynomial.aeval (coordinatesInLocalRing C) g) = MvPolynomial.aeval (translatedCoordinates C j b) g := by
  have := congrArg (fun φ : MvPolynomial C.CoordinateIndex k →ₐ[k] Ω => φ g)
    (MvPolynomial.comp_aeval (R := k) (f := coordinatesInLocalRing C) (translatedPoint C hS j b))
  simp only [AlgHom.comp_apply] at this
  rw [this]
  have e : (fun i => translatedPoint C hS j b (coordinatesInLocalRing C i)) = translatedCoordinates C j b := funext fun i => translatedPoint_coordinates hb i
  rw [e]

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {C : MonomialChart (FormalFlows.normValuation Ω) K} {j : Fin C.c}

theorem inv_mem_centerSubalgebra_of_normValuation_eq_one {B : Subalgebra k Ω} {f : Ω} (hf : f ∈ localizationAtCenterSubalgebra (FormalFlows.normValuation Ω) B)
    (h1 : FormalFlows.normValuation Ω f = 1) : f⁻¹ ∈ localizationAtCenterSubalgebra (FormalFlows.normValuation Ω) B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  have hg1 : FormalFlows.normValuation Ω g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

variable {θ : Ω} {G : Polynomial (MvPolynomial C.CoordinateIndex k)}

theorem adjoin_insert_coordinates_le_localRing (hstd : C.IsStandardEtale θ G) :
    Algebra.adjoin k (insert θ (Set.range C.coordinates)) ≤ C.R := fun f hf => by
  rw [hstd.2.2.2.2]
  exact ⟨f, hf, 1, Subalgebra.one_mem _, map_one _, (div_one f).symm⟩

theorem mem_localRing_of_isStandardEtale (hstd : C.IsStandardEtale θ G) : θ ∈ C.R :=
  adjoin_insert_coordinates_le_localRing hstd (Algebra.subset_adjoin (Set.mem_insert _ _))

noncomputable abbrev mapCoordinates (C : MonomialChart (FormalFlows.normValuation Ω) K) (G : Polynomial (MvPolynomial C.CoordinateIndex k)) : Polynomial Ω :=
  G.map (MvPolynomial.aeval C.coordinates).toRingHom

noncomputable abbrev mapTranslatedCoordinates (C : MonomialChart (FormalFlows.normValuation Ω) K) (j : Fin C.c) (G : Polynomial (MvPolynomial C.CoordinateIndex k))
    (b : Ω) : Polynomial Ω :=
  G.map (MvPolynomial.aeval (translatedCoordinates C j b)).toRingHom

theorem coeff_mapCoordinates_mem_localRing (i : ℕ) : (mapCoordinates C G).coeff i ∈ C.R := by
  rw [coeff_map]
  change MvPolynomial.aeval C.coordinates (G.coeff i) ∈ C.R
  rw [← coe_aeval_coordinatesInLocalRing]; exact Subtype.prop _

theorem eval_derivative_mapCoordinates_mem_localRing (hstd : C.IsStandardEtale θ G) : (derivative (mapCoordinates C G)).eval θ ∈ C.R :=
  Desingularization.SemistableReduction.LocalMonomialization.eval_mem (fun i => by
    rw [coeff_derivative]; exact C.R.mul_mem (coeff_mapCoordinates_mem_localRing _) (by exact_mod_cast natCast_mem C.R (i + 1)))
    (mem_localRing_of_isStandardEtale hstd)

theorem inv_eval_derivative_mapCoordinates_mem_localRing (hstd : C.IsStandardEtale θ G) : ((derivative (mapCoordinates C G)).eval θ)⁻¹ ∈ C.R := by
  have h := eval_derivative_mapCoordinates_mem_localRing hstd
  rw [hstd.2.2.2.2] at h ⊢
  exact inv_mem_centerSubalgebra_of_normValuation_eq_one h hstd.2.2.2.1

theorem norm_eval_derivative_mapCoordinates_eq_one (hstd : C.IsStandardEtale θ G) : ‖(derivative (mapCoordinates C G)).eval θ‖ = 1 := normValuation_eq_one_iff.1 hstd.2.2.2.1

theorem norm_coeff_mapTranslatedCoordinates_le_one (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {b : Ω} (hb : ‖b‖ ≤ 1) (i : ℕ) :
    ‖(mapTranslatedCoordinates C j G b).coeff i‖ ≤ 1 := by
  rw [coeff_map]; exact (norm_aeval_translatedCoordinates_le htriv _ hb).1

theorem coeffsClose_mapTranslatedCoordinates (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {b : Ω} (hb : ‖b‖ ≤ 1) :
    CoeffsClose (mapTranslatedCoordinates C j G b) (mapCoordinates C G) ‖b‖ := fun i => by
  rw [coeff_map, coeff_map]; exact (norm_aeval_translatedCoordinates_le htriv _ hb).2

variable [IsAlgClosed Ω] {hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)}

theorem eval_mapTranslatedCoordinates_translatedPoint_eq_zero (hstd : C.IsStandardEtale θ G) {b : Ω} (hb : ‖b‖ < 1) :
    (mapTranslatedCoordinates C j G b).eval (translatedPoint C hS j b ⟨θ, mem_localRing_of_isStandardEtale hstd⟩) = 0 := by
  set E : C.R := G.eval₂ (MvPolynomial.aeval (coordinatesInLocalRing C)).toRingHom ⟨θ, mem_localRing_of_isStandardEtale hstd⟩
  have h1 : (C.R.val : C.R →+* Ω).comp (MvPolynomial.aeval (coordinatesInLocalRing C)).toRingHom =
      (MvPolynomial.aeval C.coordinates).toRingHom := RingHom.ext fun g => coe_aeval_coordinatesInLocalRing g
  have hE : E = 0 := by
    apply Subtype.ext
    have := hom_eval₂ G (MvPolynomial.aeval (coordinatesInLocalRing C)).toRingHom (C.R.val : C.R →+* Ω) ⟨θ, mem_localRing_of_isStandardEtale hstd⟩
    change (C.R.val : C.R →+* Ω) E = 0
    rw [this, h1, ← eval_map]
    exact hstd.2.2.1
  have h2 : (translatedPoint C hS j b : C.R →+* Ω).comp (MvPolynomial.aeval (coordinatesInLocalRing C)).toRingHom =
      (MvPolynomial.aeval (translatedCoordinates C j b)).toRingHom := RingHom.ext fun g => translatedPoint_aeval_coordinatesInLocalRing hb g
  have := hom_eval₂ G (MvPolynomial.aeval (coordinatesInLocalRing C)).toRingHom (translatedPoint C hS j b : C.R →+* Ω) ⟨θ, mem_localRing_of_isStandardEtale hstd⟩
  rw [h2] at this
  rw [mapTranslatedCoordinates, eval_map]
  refine Eq.trans this.symm ?_
  change translatedPoint C hS j b E = 0
  rw [hE, map_zero]

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
