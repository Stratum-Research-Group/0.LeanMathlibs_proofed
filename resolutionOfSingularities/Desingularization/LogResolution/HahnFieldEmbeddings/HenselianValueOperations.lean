import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.HahnFieldEmbeddings.HenselianValues
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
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
variable {k K κ : Type u} [Field k] [Field K] {γg : Subfield K} [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ}

theorem pointAway_C (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (a : v'.integer) : pointAway v' U Q c (C a) = Q a := by
  simp [pointAway, PushedBall.restrictPoint]

theorem pointAway_X_some (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (i : Fin n) : pointAway v' U Q c (X (some i)) = c i := by
  simp [pointAway]

theorem pointAway_X_none (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    pointAway v' U Q c (X none) = (eval₂ (PushedBall.restrictPoint Q v'.integer) c U)⁻¹ := by
  simp [pointAway]

theorem pointAway_rename (U : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (p : MvPolynomial (Fin n) v'.integer) :
    pointAway v' U Q c (rename some p) = eval₂ (PushedBall.restrictPoint Q v'.integer) c p := by
  rw [pointAway, coe_eval₂Hom, eval₂_rename]
  rfl

theorem eval₂_restrictPoint_eq_evalAt_map (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ) (p : MvPolynomial (Fin n) v'.integer) :
    eval₂ (PushedBall.restrictPoint Q v'.integer) c p = evalAt Q c (map v'.integer.subtype p) := by
  rw [evalAt_eq_eval₂, eval₂_map]; rfl

theorem norm_apply_integer_le_one {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : ∀ f, ‖Q f‖ = v' f) (a : v'.integer) :
    ‖Q (a : K)‖ ≤ 1 := by
  rw [hQ]; exact_mod_cast a.2

theorem isAdmissible_pointAway {U : MvPolynomial (Fin n) v'.integer} {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : ∀ f, ‖Q f‖ = v' f) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hU : ‖eval₂ (PushedBall.restrictPoint Q v'.integer) c U‖ = 1) : Desingularization.HenselianFunctions.IsAdmissible (residueIdealAway v' U) (pointAway v' U Q c) := by
  have hU0 : eval₂ (PushedBall.restrictPoint Q v'.integer) c U ≠ 0 := by
    intro h; rw [h, norm_zero] at hU; exact zero_ne_one hU
  have h1 : ∀ a, ‖pointAway v' U Q c a‖ ≤ 1 := by
    intro a
    refine norm_eval₂_le_one _ _ (fun r => norm_apply_integer_le_one hQ r) ?_ a
    rintro (_ | i)
    · simp [hU]
    · exact hc i
  refine ⟨h1, norm_lt_one_of_mem_span _ _ h1 ?_⟩
  rintro s (⟨r, hr, rfl⟩ | hs)
  · rw [pointAway_C, hQ]; exact_mod_cast hr
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    rw [map_sub, map_mul, pointAway_X_none, pointAway_rename, map_one, inv_mul_cancel₀ hU0, sub_self, norm_zero]
    exact one_pos

theorem exists_mul_pow_mk_eq_mk_rename (U : MvPolynomial (Fin n) v'.integer)
    (a : MvPolynomial (Option (Fin n)) v'.integer) : ∃ (N : ℕ) (p : MvPolynomial (Fin n) v'.integer),
      Ideal.Quotient.mk (residueIdealAway v' U) a * Ideal.Quotient.mk (residueIdealAway v' U) (rename some U) ^ N =
        Ideal.Quotient.mk (residueIdealAway v' U) (rename some p) := by
  set q := Ideal.Quotient.mk (residueIdealAway v' U)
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

theorem rename_mem_residueIdealAway (U : MvPolynomial (Fin n) v'.integer) (p : MvPolynomial (Fin n) v'.integer)
    (hp : ∀ m, v' ((coeff m p : v'.integer) : K) < 1) : rename some p ∈ residueIdealAway v' U := by
  rw [p.as_sum, map_sum]
  refine Ideal.sum_mem _ fun m _ => ?_
  rw [show monomial m (coeff m p) = C (coeff m p) * monomial m 1 by rw [C_mul_monomial, mul_one],
    map_mul, rename_C]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl ⟨_, hp m, rfl⟩))

theorem mem_residueIdealAway_of_norm_lt_one {U : MvPolynomial (Fin n) v'.integer} {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hP : ∀ f, ‖P₀ f‖ = v' f) (g₀ : Desingularization.AbsorbingWords.IsGaussPoint P₀ c₀)
    (hU : ‖eval₂ (PushedBall.restrictPoint P₀ v'.integer) c₀ U‖ = 1)
    {a : MvPolynomial (Option (Fin n)) v'.integer} (ha : ‖pointAway v' U P₀ c₀ a‖ < 1) :
    a ∈ residueIdealAway v' U := by
  obtain ⟨N, p, e⟩ := exists_mul_pow_mk_eq_mk_rename U a
  set q := Ideal.Quotient.mk (residueIdealAway v' U)
  have hA := isAdmissible_pointAway (U := U) hP g₀.1 hU
  have hb : a * rename some U ^ N - rename some p ∈ residueIdealAway v' U := by
    rw [← Ideal.Quotient.eq]; rw [map_mul, map_pow]; exact e
  have hUn : ‖pointAway v' U P₀ c₀ (rename some U)‖ = 1 := by rw [pointAway_rename]; exact hU
  have hpn : ‖pointAway v' U P₀ c₀ (rename some p)‖ < 1 := by
    have e2 : pointAway v' U P₀ c₀ (rename some p) = pointAway v' U P₀ c₀ a * pointAway v' U P₀ c₀ (rename some U) ^ N -
        pointAway v' U P₀ c₀ (a * rename some U ^ N - rename some p) := by
      rw [map_sub, map_mul, map_pow]; ring
    rw [e2]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (by rw [norm_neg]; exact hA.2 _ hb))
    rw [norm_mul, norm_pow, hUn, one_pow, mul_one]; exact ha
  have hcoef : ∀ m, v' ((coeff m p : v'.integer) : K) < 1 := fun m => by
    have h1 := g₀.2 (map v'.integer.subtype p) m
    rw [coeff_map, hP] at h1
    have h2 : ‖eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c₀ (map v'.integer.subtype p)‖ < 1 := by
      rw [← evalAt_eq_eval₂, ← eval₂_restrictPoint_eq_evalAt_map, ← pointAway_rename]; exact hpn
    exact_mod_cast h1.trans_lt h2
  have h0 : q (rename some p) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (rename_mem_residueIdealAway U p hcoef)
  have hz : q (X none) * q (rename some U) = 1 := by
    rw [← map_mul, ← map_one q, Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inr rfl)
  have hu : IsUnit (q (rename some U) ^ N) :=
    (IsUnit.of_mul_eq_one (q (X none)) (by rw [mul_comm]; exact hz)).pow N
  rw [h0] at e
  have : q a = 0 := by
    have := congrArg (· * (hu.unit⁻¹ : (MvPolynomial (Option (Fin n)) v'.integer ⧸ residueIdealAway v' U)ˣ).1) e
    simpa [mul_assoc] using this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

instance instCompleteSpaceRealHahnSeries (κ : Type u) [Field κ] : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
  Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ)

section
variable {U : MvPolynomial (Fin n) v'.integer} {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ}

theorem isHenselianValueAt_pointAway (a : MvPolynomial (Option (Fin n)) v'.integer) :
    IsHenselianValueAt v' γg U P₀ c₀ (pointAway v' U P₀ c₀ a) := ⟨fun π => π a, ⟨a, PushedBall.IsPresentedFunction.const a⟩, rfl⟩

theorem isHenselianValueAt_add {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : IsHenselianValueAt v' γg U P₀ c₀ x) (hy : IsHenselianValueAt v' γg U P₀ c₀ y) :
    IsHenselianValueAt v' γg U P₀ c₀ (x + y) := by
  obtain ⟨g, ⟨a, hg⟩, rfl⟩ := hx
  obtain ⟨g', ⟨b, hg'⟩, rfl⟩ := hy
  exact ⟨fun π => g π + g' π, ⟨a + b, PushedBall.IsPresentedFunction.add hg hg'⟩, rfl⟩

theorem isHenselianValueAt_mul {x y : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : IsHenselianValueAt v' γg U P₀ c₀ x) (hy : IsHenselianValueAt v' γg U P₀ c₀ y) :
    IsHenselianValueAt v' γg U P₀ c₀ (x * y) := by
  obtain ⟨g, ⟨a, hg⟩, rfl⟩ := hx
  obtain ⟨g', ⟨b, hg'⟩, rfl⟩ := hy
  exact ⟨fun π => g π * g' π, ⟨a * b, PushedBall.IsPresentedFunction.mul hg hg'⟩, rfl⟩

theorem isHenselianValueAt_neg {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : IsHenselianValueAt v' γg U P₀ c₀ x) : IsHenselianValueAt v' γg U P₀ c₀ (-x) := by
  obtain ⟨g, ⟨a, hg⟩, rfl⟩ := hx
  exact ⟨fun π => - g π, ⟨-a, PushedBall.IsPresentedFunction.neg hg⟩, rfl⟩

end

noncomputable def pullbackMulDenominator (U' : MvPolynomial (Fin n) v'.integer) :
    MvPolynomial (Option (Fin n)) v'.integer →+* MvPolynomial (Option (Fin n)) v'.integer :=
  (aeval fun o : Option (Fin n) => Option.elim o (X none * rename some U') fun i => X (some i)).toRingHom

theorem pullbackMulDenominator_C (U' : MvPolynomial (Fin n) v'.integer) (a : v'.integer) : pullbackMulDenominator U' (C a) = C a := by
  simp [pullbackMulDenominator]

theorem pullbackMulDenominator_rename (U' p : MvPolynomial (Fin n) v'.integer) :
    pullbackMulDenominator U' (rename some p) = rename some p := by
  simp only [pullbackMulDenominator, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  rw [show ((fun o : Option (Fin n) => Option.elim o (X none * rename some U') fun i => X (some i)) ∘
    some) = fun i => (X (some i) : MvPolynomial (Option (Fin n)) v'.integer) from rfl]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, rename_X]

theorem pullbackMulDenominator_X_none (U' : MvPolynomial (Fin n) v'.integer) :
    pullbackMulDenominator U' (X none) = X none * rename some U' := by simp [pullbackMulDenominator]

theorem pullbackMulDenominator_mem_residueIdealAway (U U' : MvPolynomial (Fin n) v'.integer) {b} (hb : b ∈ residueIdealAway v' U) :
    pullbackMulDenominator U' b ∈ residueIdealAway v' (U * U') := by
  have : residueIdealAway v' U ≤ (residueIdealAway v' (U * U')).comap (pullbackMulDenominator U') := by
    refine Ideal.span_le.2 ?_
    rintro s (⟨r, hr, rfl⟩ | hs)
    · show pullbackMulDenominator U' (C r) ∈ residueIdealAway v' (U * U')
      rw [pullbackMulDenominator_C]; exact Ideal.subset_span (Or.inl ⟨r, hr, rfl⟩)
    · rw [Set.mem_singleton_iff] at hs; subst hs
      show pullbackMulDenominator U' (X none * rename some U - 1) ∈ residueIdealAway v' (U * U')
      rw [map_sub, map_mul, pullbackMulDenominator_X_none, pullbackMulDenominator_rename, map_one, mul_assoc, ← map_mul, mul_comm U']
      exact Ideal.subset_span (Or.inr rfl)
  exact this hb

theorem pointAway_comp_pullbackMulDenominator (U U' : MvPolynomial (Fin n) v'.integer) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hU' : eval₂ (PushedBall.restrictPoint Q v'.integer) c U' ≠ 0) :
    (pointAway v' (U * U') Q c).comp (pullbackMulDenominator U') = pointAway v' U Q c := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
  · simp only [RingHom.comp_apply, pullbackMulDenominator_C, pointAway_C]
  · rcases o with _ | i
    · simp only [RingHom.comp_apply, pullbackMulDenominator_X_none, map_mul, pointAway_X_none, pointAway_rename, eval₂_mul, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hU', mul_one]
    · simp [pullbackMulDenominator, pointAway]

theorem isPresentedFunctionWithResidue_mul_denominator (U U' : MvPolynomial (Fin n) v'.integer) {g : (MvPolynomial (Option (Fin n)) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ} {b}
    (hg : PushedBall.IsPresentedFunctionWithResidue ((PushedBall.groundIn γg v'.integer).map MvPolynomial.C) (residueIdealAway v' U) g b) :
    PushedBall.IsPresentedFunctionWithResidue ((PushedBall.groundIn γg v'.integer).map MvPolynomial.C) (residueIdealAway v' (U * U')) (fun π => g (π.comp (pullbackMulDenominator U'))) (pullbackMulDenominator U' b) := by
  exact PushedBall.IsPresentedFunction.comp_ringHom (pullbackMulDenominator U') (fun _ hb => pullbackMulDenominator_mem_residueIdealAway U U' hb)
    (fun h => ⟨h, by rintro _ ⟨r, hr, rfl⟩; exact ⟨r, hr, (pullbackMulDenominator_C U' r).symm⟩⟩) hg

theorem isHenselianValueAt_denominator_mul {U U' : MvPolynomial (Fin n) v'.integer} {P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ : Fin n → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hU' : eval₂ (PushedBall.restrictPoint P₀ v'.integer) c₀ U' ≠ 0) {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : IsHenselianValueAt v' γg U P₀ c₀ x) :
    IsHenselianValueAt v' γg (U * U') P₀ c₀ x := by
  obtain ⟨g, ⟨b, hg⟩, rfl⟩ := hx
  refine ⟨_, ⟨_, isPresentedFunctionWithResidue_mul_denominator U U' hg⟩, ?_⟩
  simp only [pointAway_comp_pullbackMulDenominator U U' P₀ c₀ hU']

end

end Desingularization.LogResolution.AdditiveWords.HenselianValues
