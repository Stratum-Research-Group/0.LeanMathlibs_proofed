import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.EquivariantFamilies.HenselianValues
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MoveChain
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_eval₂_le_one {σ R : Type*} [CommRing R] (φ : R →+* F) (x : σ → F)
    (hφ : ∀ r, ‖φ r‖ ≤ 1) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) : ‖eval₂ φ x p‖ ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact hφ a
  | add p q hp hq =>
    rw [eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X, norm_mul]; exact mul_le_one₀ hp (norm_nonneg _) (hx i)

theorem norm_lt_one_of_mem_span {A : Type*} [CommRing A] (π : A →+* F) (S : Set A) (h1 : ∀ a, ‖π a‖ ≤ 1)
    (h2 : ∀ s ∈ S, ‖π s‖ < 1) : ∀ a ∈ Ideal.span S, ‖π a‖ < 1 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact h2 x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  | smul b x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1 b)).trans_lt hx

end

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ}

theorem pointWithInverseDenominator_C (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (a : v'.integer) : pointWithInverseDenominator v' U Q c (C a) = Q a := by
  simp [pointWithInverseDenominator, FormalFlows.restrictPoint]

theorem pointWithInverseDenominator_X_some (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (i : Fin n) : pointWithInverseDenominator v' U Q c (X (some i)) = c i := by
  simp [pointWithInverseDenominator]

theorem pointWithInverseDenominator_X_none (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    pointWithInverseDenominator v' U Q c (X none) = (eval₂ (FormalFlows.restrictPoint Q v'.integer) c U)⁻¹ := by
  simp [pointWithInverseDenominator]

theorem pointWithInverseDenominator_rename (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (p : MvPolynomial (Fin n) v'.integer) :
    pointWithInverseDenominator v' U Q c (rename some p) = eval₂ (FormalFlows.restrictPoint Q v'.integer) c p := by
  rw [pointWithInverseDenominator, coe_eval₂Hom, eval₂_rename]
  rfl

theorem eval₂_restrictPoint_eq_evalAtPoint (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ) (p : MvPolynomial (Fin n) v'.integer) :
    eval₂ (FormalFlows.restrictPoint Q v'.integer) c p = evalAtPoint Q c (map v'.integer.subtype p) := by
  rw [evalAtPoint_apply, eval₂_map]; rfl

theorem norm_apply_integer_le_one {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : ∀ f, ‖Q f‖ = v' f) (a : v'.integer) :
    ‖Q (a : K)‖ ≤ 1 := by
  rw [hQ]; exact_mod_cast a.2

theorem isAdmissible_pointWithInverseDenominator {U : MvPolynomial (Fin n) v'.integer} {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : ∀ f, ‖Q f‖ = v' f) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hU : ‖eval₂ (FormalFlows.restrictPoint Q v'.integer) c U‖ = 1) : Desingularization.HenselianFunctions.IsAdmissible (idealMaxAndInverseDenominator v' U) (pointWithInverseDenominator v' U Q c) := by
  have hU0 : eval₂ (FormalFlows.restrictPoint Q v'.integer) c U ≠ 0 := by
    intro h; rw [h, norm_zero] at hU; exact zero_ne_one hU
  have h1 : ∀ a, ‖pointWithInverseDenominator v' U Q c a‖ ≤ 1 := by
    intro a
    refine norm_eval₂_le_one _ _ (fun r => norm_apply_integer_le_one hQ r) ?_ a
    rintro (_ | i)
    · simp [hU]
    · exact hc i
  refine ⟨h1, norm_lt_one_of_mem_span _ _ h1 ?_⟩
  rintro s (⟨r, hr, rfl⟩ | hs)
  · rw [pointWithInverseDenominator_C, hQ]; exact_mod_cast hr
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    rw [map_sub, map_mul, pointWithInverseDenominator_X_none, pointWithInverseDenominator_rename, map_one, inv_mul_cancel₀ hU0, sub_self, norm_zero]
    exact one_pos

theorem exists_mk_mul_pow_eq_mk_rename (U : MvPolynomial (Fin n) v'.integer)
    (a : MvPolynomial (Option (Fin n)) v'.integer) : ∃ (N : ℕ) (p : MvPolynomial (Fin n) v'.integer),
      Ideal.Quotient.mk (idealMaxAndInverseDenominator v' U) a * Ideal.Quotient.mk (idealMaxAndInverseDenominator v' U) (rename some U) ^ N =
        Ideal.Quotient.mk (idealMaxAndInverseDenominator v' U) (rename some p) := by
  set q := Ideal.Quotient.mk (idealMaxAndInverseDenominator v' U)
  have hz : q (X none) * q (rename some U) = 1 := by
    rw [← map_mul, ← map_one q, Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inr rfl)
  induction a using MvPolynomial.induction_on with
  | C r => exact ⟨0, C r, by simp⟩
  | add a b ha hb =>
    obtain ⟨N₁, p₁, e₁⟩ := ha
    obtain ⟨N₂, p₂, e₂⟩ := hb
    refine ⟨N₁ + N₂, p₁ * U ^ N₂ + p₂ * U ^ N₁, ?_⟩
    simp only [map_add, map_mul, map_pow, ← e₁, ← e₂, pow_add]
    ring
  | mul_X a o ha =>
    obtain ⟨N, p, e⟩ := ha
    rcases o with _ | i
    · refine ⟨N + 1, p, ?_⟩
      rw [map_mul, pow_succ, ← e]
      linear_combination (q a * q (rename some U) ^ N) * hz
    · refine ⟨N, p * X i, ?_⟩
      rw [map_mul, map_mul, rename_X, map_mul, ← e]
      ring

theorem rename_mem_idealMaxAndInverseDenominator (U : MvPolynomial (Fin n) v'.integer) (p : MvPolynomial (Fin n) v'.integer)
    (hp : ∀ m, v' ((coeff m p : v'.integer) : K) < 1) : rename some p ∈ idealMaxAndInverseDenominator v' U := by
  rw [p.as_sum, map_sum]
  refine Ideal.sum_mem _ fun m _ => ?_
  rw [show monomial m (coeff m p) = C (coeff m p) * monomial m 1 by rw [C_mul_monomial, mul_one],
    map_mul, rename_C]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl ⟨_, hp m, rfl⟩))

theorem mem_idealMaxAndInverseDenominator_of_norm_lt_one {U : MvPolynomial (Fin n) v'.integer} {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hP : ∀ f, ‖P₀ f‖ = v' f) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀)
    (hU : ‖eval₂ (FormalFlows.restrictPoint P₀ v'.integer) c₀ U‖ = 1)
    {a : MvPolynomial (Option (Fin n)) v'.integer} (ha : ‖pointWithInverseDenominator v' U P₀ c₀ a‖ < 1) :
    a ∈ idealMaxAndInverseDenominator v' U := by
  obtain ⟨N, p, e⟩ := exists_mk_mul_pow_eq_mk_rename U a
  set q := Ideal.Quotient.mk (idealMaxAndInverseDenominator v' U)
  have hA := isAdmissible_pointWithInverseDenominator (U := U) hP g₀.1 hU
  have hb : a * rename some U ^ N - rename some p ∈ idealMaxAndInverseDenominator v' U := by
    rw [← Ideal.Quotient.eq]; rw [map_mul, map_pow]; exact e
  have hUn : ‖pointWithInverseDenominator v' U P₀ c₀ (rename some U)‖ = 1 := by rw [pointWithInverseDenominator_rename]; exact hU
  have hpn : ‖pointWithInverseDenominator v' U P₀ c₀ (rename some p)‖ < 1 := by
    have e2 : pointWithInverseDenominator v' U P₀ c₀ (rename some p) = pointWithInverseDenominator v' U P₀ c₀ a * pointWithInverseDenominator v' U P₀ c₀ (rename some U) ^ N -
        pointWithInverseDenominator v' U P₀ c₀ (a * rename some U ^ N - rename some p) := by
      rw [map_sub, map_mul, map_pow]; ring
    rw [e2]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (by rw [norm_neg]; exact hA.2 _ hb))
    rw [norm_mul, norm_pow, hUn, one_pow, mul_one]; exact ha
  have hcoef : ∀ m, v' ((coeff m p : v'.integer) : K) < 1 := fun m => by
    have h1 := g₀.2 (map v'.integer.subtype p) m
    rw [coeff_map, hP] at h1
    have h2 : ‖eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c₀ (map v'.integer.subtype p)‖ < 1 := by
      rw [← evalAtPoint_apply, ← eval₂_restrictPoint_eq_evalAtPoint, ← pointWithInverseDenominator_rename]; exact hpn
    exact_mod_cast h1.trans_lt h2
  have h0 : q (rename some p) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (rename_mem_idealMaxAndInverseDenominator U p hcoef)
  have hz : q (X none) * q (rename some U) = 1 := by
    rw [← map_mul, ← map_one q, Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inr rfl)
  have hu : IsUnit (q (rename some U) ^ N) :=
    (IsUnit.of_mul_eq_one (q (X none)) (by rw [mul_comm]; exact hz)).pow N
  rw [h0] at e
  have : q a = 0 := by
    have := congrArg (· * (hu.unit⁻¹ : (MvPolynomial (Option (Fin n)) v'.integer ⧸ idealMaxAndInverseDenominator v' U)ˣ).1) e
    simpa [mul_assoc] using this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

instance instCompleteSpaceRealHahnSeriesField (κ : Type u) [Field κ] : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
  Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ)

section
variable {U : MvPolynomial (Fin n) v'.integer} {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem isHenselianValue_pointWithInverseDenominator (a : MvPolynomial (Option (Fin n)) v'.integer) :
    IsHenselianValue v' U P₀ c₀ (pointWithInverseDenominator v' U P₀ c₀ a) := ⟨fun π => π a, ⟨a, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply a⟩, rfl⟩

theorem isHenselianValue_add {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : IsHenselianValue v' U P₀ c₀ x) (hy : IsHenselianValue v' U P₀ c₀ y) :
    IsHenselianValue v' U P₀ c₀ (x + y) := by
  obtain ⟨g, ⟨a, hg⟩, rfl⟩ := hx
  obtain ⟨g', ⟨b, hg'⟩, rfl⟩ := hy
  exact ⟨fun π => g π + g' π, ⟨a + b, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add hg hg'⟩, rfl⟩

theorem isHenselianValue_mul {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : IsHenselianValue v' U P₀ c₀ x) (hy : IsHenselianValue v' U P₀ c₀ y) :
    IsHenselianValue v' U P₀ c₀ (x * y) := by
  obtain ⟨g, ⟨a, hg⟩, rfl⟩ := hx
  obtain ⟨g', ⟨b, hg'⟩, rfl⟩ := hy
  exact ⟨fun π => g π * g' π, ⟨a * b, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul hg hg'⟩, rfl⟩

theorem isHenselianValue_neg {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : IsHenselianValue v' U P₀ c₀ x) : IsHenselianValue v' U P₀ c₀ (-x) := by
  obtain ⟨g, ⟨a, hg⟩, rfl⟩ := hx
  exact ⟨fun π => - g π, ⟨-a, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg hg⟩, rfl⟩

end

noncomputable def mulDenominatorHom (U' : MvPolynomial (Fin n) v'.integer) :
    MvPolynomial (Option (Fin n)) v'.integer →+* MvPolynomial (Option (Fin n)) v'.integer :=
  (aeval fun o : Option (Fin n) => Option.elim o (X none * rename some U') fun i => X (some i)).toRingHom

theorem mulDenominatorHom_C (U' : MvPolynomial (Fin n) v'.integer) (a : v'.integer) : mulDenominatorHom U' (C a) = C a := by
  simp [mulDenominatorHom]

theorem mulDenominatorHom_rename (U' p : MvPolynomial (Fin n) v'.integer) :
    mulDenominatorHom U' (rename some p) = rename some p := by
  simp only [mulDenominatorHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  rw [show ((fun o : Option (Fin n) => Option.elim o (X none * rename some U') fun i => X (some i)) ∘
    some) = fun i => (X (some i) : MvPolynomial (Option (Fin n)) v'.integer) from rfl]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, rename_X]

theorem mulDenominatorHom_X_none (U' : MvPolynomial (Fin n) v'.integer) :
    mulDenominatorHom U' (X none) = X none * rename some U' := by simp [mulDenominatorHom]

theorem mulDenominatorHom_mem_idealMaxAndInverseDenominator (U U' : MvPolynomial (Fin n) v'.integer) {b} (hb : b ∈ idealMaxAndInverseDenominator v' U) :
    mulDenominatorHom U' b ∈ idealMaxAndInverseDenominator v' (U * U') := by
  have : idealMaxAndInverseDenominator v' U ≤ (idealMaxAndInverseDenominator v' (U * U')).comap (mulDenominatorHom U') := by
    refine Ideal.span_le.2 ?_
    rintro s (⟨r, hr, rfl⟩ | hs)
    · show mulDenominatorHom U' (C r) ∈ idealMaxAndInverseDenominator v' (U * U')
      rw [mulDenominatorHom_C]; exact Ideal.subset_span (Or.inl ⟨r, hr, rfl⟩)
    · rw [Set.mem_singleton_iff] at hs; subst hs
      show mulDenominatorHom U' (X none * rename some U - 1) ∈ idealMaxAndInverseDenominator v' (U * U')
      rw [map_sub, map_mul, mulDenominatorHom_X_none, mulDenominatorHom_rename, map_one, mul_assoc, ← map_mul, mul_comm U']
      exact Ideal.subset_span (Or.inr rfl)
  exact this hb

theorem pointWithInverseDenominator_comp_mulDenominatorHom (U U' : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hU' : eval₂ (FormalFlows.restrictPoint Q v'.integer) c U' ≠ 0) :
    (pointWithInverseDenominator v' (U * U') Q c).comp (mulDenominatorHom U') = pointWithInverseDenominator v' U Q c := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
  · simp only [RingHom.comp_apply, mulDenominatorHom_C, pointWithInverseDenominator_C]
  · rcases o with _ | i
    · simp only [RingHom.comp_apply, mulDenominatorHom_X_none, map_mul, pointWithInverseDenominator_X_none, pointWithInverseDenominator_rename, eval₂_mul, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hU', mul_one]
    · simp [mulDenominatorHom, pointWithInverseDenominator]

theorem isHenselianFunctionWithResidue_mulDenominatorHom (U U' : MvPolynomial (Fin n) v'.integer) {g : (MvPolynomial (Option (Fin n)) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ} {b}
    (hg : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealMaxAndInverseDenominator v' U) g b) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealMaxAndInverseDenominator v' (U * U')) (fun π => g (π.comp (mulDenominatorHom U'))) (mulDenominatorHom U' b) := by
  have hC := Desingularization.HenselianFunctions.IsHenselianFunction.henselianFunctionComp_of_completeSpace (A := MvPolynomial (Option (Fin n)) v'.integer) (F := Desingularization.AbsorbingWords.RealHahnSeries κ)
    (I := idealMaxAndInverseDenominator v' (U * U'))
  refine (hC _ (idealMaxAndInverseDenominator v' U) (fun π => π.comp (mulDenominatorHom U')) ((Ideal.Quotient.mk _).comp (mulDenominatorHom U'))
    (fun b a hab => ?_) (fun b hb => ?_)).2 g b _ hg rfl
  · refine Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply (mulDenominatorHom U' b)) ?_
    rw [← Ideal.Quotient.eq]; exact hab.symm
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (mulDenominatorHom_mem_idealMaxAndInverseDenominator U U' hb)

theorem isHenselianValue_mul_denominator {U U' : MvPolynomial (Fin n) v'.integer} {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hU' : eval₂ (FormalFlows.restrictPoint P₀ v'.integer) c₀ U' ≠ 0) {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : IsHenselianValue v' U P₀ c₀ x) :
    IsHenselianValue v' (U * U') P₀ c₀ x := by
  obtain ⟨g, ⟨b, hg⟩, rfl⟩ := hx
  refine ⟨_, ⟨_, isHenselianFunctionWithResidue_mulDenominatorHom U U' hg⟩, ?_⟩
  simp only [pointWithInverseDenominator_comp_mulDenominatorHom U U' P₀ c₀ hU']

end

end Desingularization.SemistableReduction.EquivariantActions.MoveChain
