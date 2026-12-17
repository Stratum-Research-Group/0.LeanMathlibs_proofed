import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.InfiniteFiberPartners
import Desingularization.LogResolution.FFiniteResolution.GroundChange.TaylorCoeffUniformBoundDefs
import Desingularization.LogResolution.FFiniteResolution.GroundChange.IsolatedZero
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.ZeroLocusDimension
import Desingularization.LogResolution.AdditivePolynomials.GenericPoints
import Desingularization.LogResolution.AdditivePolynomials.ResidueOfNormLeOne
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesProperties
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesSubring
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.Evaluation
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.WeierstrassDivision
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.LinearChangeOfVariables
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.KrullDimension
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.MaximalIdeals
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.EvaluationKernels
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.MonicEquations
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.CoefficientBounds
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.NonstandardHull
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs
import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected
import Desingularization.LogResolution.IsometricExtensions.RealHahnSeriesField
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.UniformizationStates.FiberPoints
import Desingularization.LogResolution.UniformizationStates.ImmediateConnectedness
import Desingularization.LogResolution.UniformizationStates.RelativeAlgebraicClosure
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.UniformizationStates.MaximalImmediateExtension
import Desingularization.LogResolution.UniformizationStates.ClosureAlgebraicClosure
import Desingularization.CompleteValuedFields.AmalgamationDefs
import Desingularization.CompleteValuedFields.GaussField
import Desingularization.LogResolution.AdditivePolynomials.NormResidueField
universe u

section


open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.IdealZeroLocus

theorem isPBasis_comp_equiv_symm {p : ℕ} {K : Type u} [Field K] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) {t : ι → K} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (t ∘ e.symm) := by
  classical
  let E : (ι → Fin p) ≃ (κ → Fin p) := e.arrowCongr (Equiv.refl _)
  have hmon : ∀ I : ι → Fin p, (∏ j, (t ∘ e.symm) j ^ ((E I) j : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    refine Fintype.prod_equiv e.symm _ _ (fun j => ?_)
    simp [E, Equiv.arrowCongr_apply]
  intro f
  obtain ⟨a, ha, hu⟩ := ht f
  refine ⟨fun J => a (E.symm J), ?_, ?_⟩
  · show f = ∑ J, (∏ j, (t ∘ e.symm) j ^ (J j : ℕ)) * a (E.symm J) ^ p
    rw [ha]
    refine (Fintype.sum_equiv E _ _ (fun I => ?_))
    rw [hmon, Equiv.symm_apply_apply]
  · intro b hb
    have hb' : f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (b (E I)) ^ p := by
      rw [hb]
      refine (Fintype.sum_equiv E.symm _ _ (fun J => ?_))
      rw [← hmon, Equiv.apply_symm_apply]
    have := hu (fun I => b (E I)) hb'
    funext J
    have h2 := congrFun this (E.symm J)
    simp only [Equiv.apply_symm_apply] at h2
    exact h2

open Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation Cardinal in
theorem exists_generic_point {Kb Om : Type u} [NormedField Kb] [NormedField Om] [IsUltrametricDist Om]
    (ξ : Kb →+* Om) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (hc : #(Set.range ξ) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Om)) (hc0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Om))
    (n : ℕ) : ∃ y : Fin n → Om, (∀ b, ‖y b‖ ≤ 1) ∧ ∀ F : MvPolynomial (Fin n) Kb, (∀ I, ‖F.coeff I‖ ≤ 1) →
      (∃ I, ‖F.coeff I‖ = 1) → ‖MvPolynomial.eval₂ ξ y F‖ = 1 := by
  classical
  set S : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField Om) := {r | ∃ x : Kb, ‖x‖ ≤ 1 ∧ residueOfNormLeOne (ξ x) = r}
  have hS : #S ≤ #(Set.range ξ) := by
    refine (Cardinal.mk_le_of_surjective (f := fun x : {x : Set.range ξ // ‖(x : Om)‖ ≤ 1} =>
      (⟨residueOfNormLeOne (x.1 : Om), by obtain ⟨⟨_, x, rfl⟩, hx⟩ := x; exact ⟨x, by rwa [hξ] at hx, rfl⟩⟩ : S)) ?_).trans
      (Cardinal.mk_subtype_le _)
    rintro ⟨r, x, hx, rfl⟩
    exact ⟨⟨⟨ξ x, x, rfl⟩, by rwa [hξ]⟩, rfl⟩
  set F0 : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField Om) := Subfield.closure S
  have hF0 : max #F0 ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Om) := by
    refine max_lt ((Subfield.cardinalMk_closure_le_max S).trans_lt ?_) hc0
    exact max_lt (hS.trans_lt hc) hc0
  obtain ⟨u, hu⟩ := Desingularization.LogResolution.AnalyticFrames.GenericExpansion.exists_isGeneric F0 hF0 n
  choose y hy1 hyr using fun b => exists_residueOfNormLeOne_eq (u b)
  refine ⟨y, hy1, ?_⟩
  rintro F hF1 ⟨I, hI⟩
  refine le_antisymm (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.TaylorAtGaussPoint.norm_eval₂_le_of_coeff ξ zero_le_one hy1 F zero_le_one fun m => by
    rw [hξ, one_pow, mul_one]; exact hF1 m) ?_
  have hp : ∀ d : Fin n →₀ ℕ, ‖∏ i ∈ d.support, y i ^ d i‖ ≤ 1 := fun d =>
    norm_prod_le_one _ _ fun i _ => norm_pow_le_one (hy1 i) _
  have hξF : ∀ d, ‖ξ (F.coeff d)‖ ≤ 1 := fun d => by rw [hξ]; exact hF1 d
  set Q : MvPolynomial (Fin n) (Desingularization.NonarchimedeanAnalysis.NormResidueField Om) := ∑ d ∈ F.support, MvPolynomial.monomial d (residueOfNormLeOne (ξ (F.coeff d))) with hQ
  have hQc : ∀ d, Q.coeff d = if d ∈ F.support then residueOfNormLeOne (ξ (F.coeff d)) else 0 := by
    intro d; rw [hQ, MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hrs : residueOfNormLeOne (MvPolynomial.eval₂ ξ y F) = MvPolynomial.eval u Q := by
    rw [MvPolynomial.eval₂_eq, residueOfNormLeOne_sum _ _ fun d _ => norm_mul_le_one (hξF d) (hp d), hQ, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial, residueOfNormLeOne_mul (hξF d) (hp d), residueOfNormLeOne_prod _ _ fun i _ => norm_pow_le_one (hy1 i) _,
      Finsupp.prod]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [residueOfNormLeOne_pow (hy1 i), hyr]
  have hIs : I ∈ F.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, norm_zero] at hI; exact zero_ne_one hI
  have hQ0 : Q ≠ 0 := by
    intro h0
    have := congrArg (fun P => MvPolynomial.coeff I P) h0
    simp only [hQc, if_pos hIs, MvPolynomial.coeff_zero_apply] at this
    rw [residueOfNormLeOne_eq_zero_iff (hξF I), hξ, hI] at this
    exact lt_irrefl _ this
  have hQF : ∀ d, Q.coeff d ∈ F0 := by
    intro d; rw [hQc]; split_ifs
    · exact Subfield.subset_closure ⟨F.coeff d, hF1 d, rfl⟩
    · exact F0.zero_mem
  have hev : MvPolynomial.eval u Q ≠ 0 := fun h0 => hQ0 (hu Q hQF h0)
  by_contra hlt
  push Not at hlt
  rw [← hrs, Ne, residueOfNormLeOne_eq_zero_iff (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.TaylorAtGaussPoint.norm_eval₂_le_of_coeff ξ zero_le_one hy1 F zero_le_one
    fun m => by rw [hξ, one_pow, mul_one]; exact hF1 m)] at hev
  exact hev hlt

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.IdealZeroLocus

end

section


open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.IdealZeroLocus

theorem exists_uniform_bound_lt_one {Om : Type u} [NormedField Om] (cc : ℕ → Om) (hcc : ∀ m, ‖cc m‖ < 1) :
    ∀ ν : ℕ, ∃ μ : ℝ, μ < 1 ∧ ∀ m < ν, ‖cc m‖ ≤ μ := by
  intro ν
  induction ν with
  | zero => exact ⟨0, zero_lt_one, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ ν ih =>
    obtain ⟨μ, hμ1, hμ⟩ := ih
    refine ⟨max μ ‖cc ν‖, max_lt hμ1 (hcc ν), fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | h
    · exact (hμ m h).trans (le_max_left _ _)
    · rw [h]; exact le_max_right _ _

open Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation Polynomial in
theorem exists_norm_tsum_ge_one_sub_le_pow {Om : Type u} [NormedField Om] [IsUltrametricDist Om] [CompleteSpace Om]
    (hinf : Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField Om)) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x : Om, ‖x‖ = r)
    (cc : ℕ → Om) (hcc : ∀ m, ‖cc m‖ < 1) (hsup : ∀ r < 1, ∃ m, 0 < m ∧ r < ‖cc m‖)
    (ν : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ de : Om, 0 < ‖de‖ ∧ ‖de‖ < 1 ∧ 1 - δ ≤ ‖∑' m : ℕ, cc (m + 1) * de ^ (m + 1)‖ ∧
      ‖∑' m : ℕ, cc (m + 1) * de ^ (m + 1)‖ ≤ ‖de‖ ^ ν := by
  classical
  obtain ⟨m0, hm0, hcm0⟩ := hsup (1 - δ / 2) (by linarith)
  obtain ⟨μ, hμ1, hμ⟩ := exists_uniform_bound_lt_one cc hcc ν
  set κ0 := max (1 - δ / 2) μ with hκ0
  have hκ1 : κ0 < 1 := max_lt (by linarith) hμ1
  have hκ0p : 0 < κ0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set K : ℕ := m0 + ν + 1 with hK
  have hKpos : (0 : ℝ) < K := by positivity
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg (m0 + ν) : (0 : ℝ) ≤ _)]
  set r : ℝ := 1 - (1 - κ0) / K with hr
  have hq : (1 - κ0) / K ≤ 1 - κ0 := div_le_self (by linarith) hK1
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; have : 0 < (1 - κ0) / K := div_pos (by linarith) hKpos; linarith
  have hrK : κ0 ≤ r ^ K := by
    have h := one_add_mul_le_pow (a := -((1 - κ0) / K)) (by linarith) K
    have e : (1 : ℝ) + (K : ℝ) * -((1 - κ0) / K) = κ0 := by field_simp; ring
    rw [e] at h
    rw [hr, sub_eq_add_neg]; exact h
  have hrm0 : κ0 ≤ r ^ m0 := hrK.trans (pow_le_pow_of_le_one hr0.le hr1.le (by omega))
  have hrν : κ0 ≤ r ^ ν := hrK.trans (pow_le_pow_of_le_one hr0.le hr1.le (by omega))
  have hbound : ∀ m : ℕ, ‖cc (m + 1)‖ * r ^ (m + 1) ≤ r ^ ν := by
    intro m
    by_cases hm : ν ≤ m + 1
    · calc ‖cc (m + 1)‖ * r ^ (m + 1) ≤ 1 * r ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (hcc _).le (pow_nonneg hr0.le _)
        _ = r ^ (m + 1) := one_mul _
        _ ≤ r ^ ν := pow_le_pow_of_le_one hr0.le hr1.le hm
    · push Not at hm
      calc ‖cc (m + 1)‖ * r ^ (m + 1) ≤ r ^ ν * 1 :=
            mul_le_mul (((hμ _ hm).trans (le_max_right _ _)).trans hrν) (pow_le_one₀ hr0.le hr1.le)
              (pow_nonneg hr0.le _) (pow_nonneg hr0.le _)
        _ = r ^ ν := mul_one _
  set L : ℝ := ‖cc m0‖ * r ^ m0 with hL
  have hL1 : 1 - δ ≤ L := by
    have h1 : 1 - δ / 2 ≤ r ^ m0 := (le_max_left _ _).trans hrm0
    have h2 : (1 - δ / 2) * (1 - δ / 2) ≤ L :=
      mul_le_mul hcm0.le h1 (by linarith) (norm_nonneg _)
    nlinarith
  obtain ⟨t, ht⟩ := honto r hr0.le
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - δ by linarith) hr1
  set N' := max N m0 with hN'
  have hrN' : r ^ (N' + 1) < 1 - δ :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) hN
  set s := Finset.range N' with hs
  set f : ℕ → Om := fun m => cc (m + 1) * t ^ (m + 1) with hf
  have hfn : ∀ m, ‖f m‖ = ‖cc (m + 1)‖ * r ^ (m + 1) := fun m => by
    rw [hf]; simp only [norm_mul, norm_pow, ht]
  have hm0s : m0 - 1 ∈ s := by rw [hs, Finset.mem_range]; omega
  obtain ⟨ms, hms, hmax⟩ := s.exists_max_image (fun m => ‖f m‖) ⟨_, hm0s⟩
  have hM'L : L ≤ ‖f ms‖ := by
    have := hmax _ hm0s
    rw [hfn, Nat.sub_add_cancel hm0] at this
    exact this
  have hLpos : 0 < L := by linarith
  have hM'pos : 0 < ‖f ms‖ := lt_of_lt_of_le hLpos hM'L
  have hfms0 : f ms ≠ 0 := norm_pos_iff.1 hM'pos
  set g : Om := (f ms)⁻¹ with hg
  have hgf : ∀ m ∈ s, ‖g * f m‖ ≤ 1 := fun m hm => by
    rw [norm_mul, hg, norm_inv, inv_mul_le_iff₀ hM'pos, mul_one]; exact hmax m hm
  set Qb : (Desingularization.NonarchimedeanAnalysis.NormResidueField Om)[X] := ∑ m ∈ s, C (residueOfNormLeOne (g * f m)) * X ^ (m + 1) with hQb
  have hQc : Qb.coeff (ms + 1) = 1 := by
    rw [hQb, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ms (fun m _ hm => by rw [if_neg (by omega)]) (fun h => absurd hms h), if_pos rfl,
      hg, inv_mul_cancel₀ hfms0, residueOfNormLeOne_one]
  have hQ0 : Qb ≠ 0 := fun h => by rw [h, coeff_zero] at hQc; exact zero_ne_one hQc
  have hXQ : (X * Qb : (Desingularization.NonarchimedeanAnalysis.NormResidueField Om)[X]) ≠ 0 := mul_ne_zero X_ne_zero hQ0
  obtain ⟨ub, hub⟩ := Infinite.exists_notMem_finset ((X * Qb : (Desingularization.NonarchimedeanAnalysis.NormResidueField Om)[X]).roots.toFinset)
  have hev : eval ub (X * Qb) ≠ 0 := by
    intro h0; apply hub; rw [Multiset.mem_toFinset, mem_roots hXQ]; exact h0
  rw [eval_mul, eval_X] at hev
  have hub0 : ub ≠ 0 := left_ne_zero_of_mul hev
  have hevQ : eval ub Qb ≠ 0 := right_ne_zero_of_mul hev
  obtain ⟨u, hu1, hur⟩ := exists_residueOfNormLeOne_eq ub
  have hu : ‖u‖ = 1 := by
    refine le_antisymm hu1 (not_lt.1 fun h => hub0 ?_)
    rw [← hur]; exact (residueOfNormLeOne_eq_zero_iff hu1).2 h
  set de : Om := t * u with hde
  have hden : ‖de‖ = r := by rw [hde, norm_mul, ht, hu, mul_one]
  refine ⟨de, by rw [hden]; exact hr0, by rw [hden]; exact hr1, ?_⟩
  set F : ℕ → Om := fun m => cc (m + 1) * de ^ (m + 1) with hF
  have hFn : ∀ m, ‖F m‖ = ‖cc (m + 1)‖ * r ^ (m + 1) := fun m => by
    rw [hF]; simp only [norm_mul, norm_pow, hden]
  have hFs : Summable F := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => r ^ (m + 1)) ?_ fun m => ?_
    · exact (summable_geometric_of_lt_one hr0.le hr1).mul_left r |>.congr fun m => by ring
    · rw [hFn]; exact (mul_le_of_le_one_left (pow_nonneg hr0.le _) (hcc _).le)
  have hsplit := hFs.sum_add_tsum_nat_add N'
  have hhead : g * ∑ m ∈ s, F m = ∑ m ∈ s, (g * f m) * u ^ (m + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hF, hf, hde, mul_pow]; ring
  have hterm : ∀ m ∈ s, ‖(g * f m) * u ^ (m + 1)‖ ≤ 1 := fun m hm => by
    rw [norm_mul, norm_pow, hu, one_pow, mul_one]; exact hgf m hm
  have hrsh : residueOfNormLeOne (g * ∑ m ∈ s, F m) = eval ub Qb := by
    rw [hhead, residueOfNormLeOne_sum _ _ hterm, hQb, eval_finsetSum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [residueOfNormLeOne_mul (hgf m hm) (by rw [norm_pow, hu, one_pow]), residueOfNormLeOne_pow hu1, hur]
    simp
  have hgh1 : ‖g * ∑ m ∈ s, F m‖ = 1 := by
    have hle : ‖g * ∑ m ∈ s, F m‖ ≤ 1 := by rw [hhead]; exact norm_sum_le_one _ _ hterm
    refine le_antisymm hle (not_lt.1 fun h => hevQ ?_)
    rw [← hrsh]; exact (residueOfNormLeOne_eq_zero_iff hle).2 h
  have hheadn : ‖∑ m ∈ s, F m‖ = ‖f ms‖ := by
    rw [norm_mul, hg, norm_inv] at hgh1
    field_simp at hgh1
    linarith
  have htail : ‖∑' m : ℕ, F (m + N')‖ ≤ r ^ (N' + 1) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (pow_nonneg hr0.le _) fun m => ?_
    rw [hFn]
    calc ‖cc (m + N' + 1)‖ * r ^ (m + N' + 1) ≤ 1 * r ^ (m + N' + 1) :=
          mul_le_mul_of_nonneg_right (hcc _).le (pow_nonneg hr0.le _)
      _ ≤ r ^ (N' + 1) := by rw [one_mul]; exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  have hz : ‖∑' m : ℕ, F m‖ = ‖f ms‖ := by
    rw [← hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, hheadn]
    · exact max_eq_left (htail.trans (hrN'.le.trans (hL1.trans hM'L)))
    · rw [hheadn]; exact (lt_of_le_of_lt htail (lt_of_lt_of_le hrN' (hL1.trans hM'L))).ne'
  refine ⟨?_, ?_⟩
  · show 1 - δ ≤ ‖∑' m : ℕ, F m‖
    rw [hz]; exact hL1.trans hM'L
  · show ‖∑' m : ℕ, F m‖ ≤ ‖de‖ ^ ν
    rw [hden]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (pow_nonneg hr0.le _) fun m => ?_
    rw [hFn]; exact hbound m

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.IdealZeroLocus

end

section


open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.IdealZeroLocus
open Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

section
variable {Ω : Type u} [NontriviallyNormedField Ω] {F₁ : Subfield Ω} (hS : SubstSeriesIsSubring F₁)

noncomputable def evalHom (hEv : EvalSummableRingHom F₁) {a : ℕ} (w : Fin a → Ω) (hw : w ∈ OpenUnitPolydisc a) : substSeries F₁ hS a →+* Ω where
  toFun f := eval (f : MvPowerSeries (Fin a) Ω) w
  map_one' := (hEv a w hw).2.1
  map_mul' f g := ((hEv a w hw).2.2.1 f g f.2 g.2).2
  map_zero' := by simpa using (hEv a w hw).2.2.2.1 0
  map_add' f g := ((hEv a w hw).2.2.1 f g f.2 g.2).1

theorem evalHom_apply (hEv : EvalSummableRingHom F₁) {a : ℕ} (w : Fin a → Ω) (hw : w ∈ OpenUnitPolydisc a) (f : substSeries F₁ hS a) :
    evalHom hS hEv w hw f = eval (f : MvPowerSeries (Fin a) Ω) w := rfl

include hS in
theorem memSubstSeries_C {a : ℕ} (c : Ω) : MemSubstSeries F₁ (C c : MvPowerSeries (Fin a) Ω) :=
  ⟨c, 1, (hS a).1.1, by
    ext μ
    simp only [coeff_C, MvPowerSeries.coeff_smul, coeff_one]
    split_ifs <;> simp⟩

noncomputable def constHom (a : ℕ) : Ω →+* substSeries F₁ hS a :=
  RingHom.codRestrict (MvPowerSeries.C : Ω →+* MvPowerSeries (Fin a) Ω) (substSeries F₁ hS a) fun c => memSubstSeries_C hS c

theorem coe_constHom (a : ℕ) (c : Ω) : ((constHom hS a c : substSeries F₁ hS a) : MvPowerSeries (Fin a) Ω) = C c := rfl

theorem evalHom_constHom (hEv : EvalSummableRingHom F₁) {a : ℕ} (w : Fin a → Ω) (hw : w ∈ OpenUnitPolydisc a) (c : Ω) :
    evalHom hS hEv w hw (constHom hS a c) = c := (hEv a w hw).2.2.2.1 c

theorem memSubstSeries_X (hC : ContainsConstantsAndVariables F₁) {a : ℕ} (j : Fin a) : MemSubstSeries F₁ (X j : MvPowerSeries (Fin a) Ω) :=
  ⟨1, X j, (hC a).2.2 j, by simp⟩

noncomputable def varX (hC : ContainsConstantsAndVariables F₁) {a : ℕ} (j : Fin a) : substSeries F₁ hS a := ⟨X j, memSubstSeries_X hC j⟩

theorem evalHom_varX (hEv : EvalSummableRingHom F₁) (hC : ContainsConstantsAndVariables F₁) {a : ℕ} (w : Fin a → Ω) (hw : w ∈ OpenUnitPolydisc a) (j : Fin a) :
    evalHom hS hEv w hw (varX hS hC j) = w j := (hEv a w hw).2.2.2.2 j

noncomputable def polynomialHom (hC : ContainsConstantsAndVariables F₁) {a : ℕ} (j : Fin a) : Polynomial Ω →+* substSeries F₁ hS a :=
  Polynomial.eval₂RingHom (constHom hS a) (varX hS hC j)

theorem evalHom_polynomialHom (hEv : EvalSummableRingHom F₁) (hC : ContainsConstantsAndVariables F₁) {a : ℕ} (w : Fin a → Ω) (hw : w ∈ OpenUnitPolydisc a)
    (j : Fin a) (A : Polynomial Ω) : evalHom hS hEv w hw (polynomialHom hS hC j A) = A.eval (w j) := by
  have h : (evalHom hS hEv w hw).comp (polynomialHom hS hC j) = Polynomial.eval₂RingHom (RingHom.id Ω) (w j) :=
    Polynomial.ringHom_ext (fun c => by
      rw [RingHom.comp_apply, polynomialHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, evalHom_constHom,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.id_apply])
      (by rw [RingHom.comp_apply, polynomialHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, evalHom_varX,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X])
  exact congrArg (fun g : Polynomial Ω →+* Ω => g A) h

end

theorem eval_rescale_eq_evalTsum_mul {Om : Type u} [NontriviallyNormedField Om] {n : ℕ} (f : MvPowerSeries (Fin n) Om)
    (lv w : Fin n → Om) :
    eval (fun m => coeff m f * ∏ i, lv i ^ m i : MvPowerSeries (Fin n) Om) w = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => lv i * w i) f := by
  rw [← Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.TaylorAtGaussPoint.eval_eq_evalTsum]
  unfold eval
  refine tsum_congr fun m => ?_
  rw [show coeff m (fun m => coeff m f * ∏ i, lv i ^ m i : MvPowerSeries (Fin n) Om) =
    coeff m f * ∏ i, lv i ^ m i from rfl]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.IdealZeroLocus

end

section


open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter Topology

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.IdealZeroLocus Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.TaylorAtGaussPoint Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization

theorem taylorCoeffUniformBound : TaylorCoeffUniformBound.{u} := by
  classical
  intro p _ V hchar K1P ρ'' hHyp E₀ hPfE hE₀E hdense i₀ Om _ _ _ _ ξ hξ hcard hcard0 honto lam hlam xd hxdn
    hxdc hpoly hfix hmove c hc hser b
  by_contra hcon
  have hsup : ∀ r < 1, ∃ m, 0 < m ∧ r < ‖c b m‖ := by
    intro r hr; by_contra h; push Not at h; exact hcon ⟨r, hr, h⟩
  have hρ0 := V.ρ'_pos
  have hρ1 := V.ρ'_lt
  obtain ⟨x2, hx2⟩ := honto 2 (by norm_num)
  letI : NontriviallyNormedField Om := { (inferInstance : NormedField Om) with
    non_trivial := ⟨x2, by rw [hx2]; norm_num⟩ }
  have hOmp : CharP Om p := (RingHom.charP_iff_charP ξ p).1 hchar
  have hkp : CharP V.kst p := (RingHom.charP_iff_charP V.al p).2 hchar
  have hinf : Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField Om) := Cardinal.infinite_iff.2 hcard0.le
  obtain ⟨L, a, cl, haE, -, hΦ⟩ := existsAlgIndepReductionsCharP_of_existsIsometricAutMoving existsIsometricAutMoving p V hchar K1P ρ'' hHyp E₀ hPfE hE₀E hdense
  obtain ⟨y, hy1, hyg⟩ := exists_generic_point ξ hξ hcard hcard0 V.e''
  set Sd : {de : Om // ‖de‖ < 1} → Set (Fin V.e'' → Om) := fun de => {Yv | (∀ b', ‖Yv b'‖ ≤ V.ρ') ∧
      ∀ i, ∑ l, xd de (a i l) * Desingularization.NonarchimedeanAnalysis.evalTsum Yv (MvPowerSeries.map ((xd de).comp V.al) (V.tk (cl l))) = y i} with hSd
  have hSfin : ∀ de, (Sd de).Finite ∧ (Sd de).Nonempty := fun de =>
    taylorSystemSolutionsFinite p V hchar K1P ρ'' hHyp L a cl hΦ Om ξ (xd de) y hξ (hxdn de) (fun x hx =>
      (hxdc de x).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hx) de.2)) hy1 hyg
  set n := V.e0 + V.e'' with hn
  have hpb' := isPBasis_comp_equiv_symm (finSumFinEquiv : Fin V.e0 ⊕ Fin V.e'' ≃ Fin n) V.pb
  obtain ⟨T, ⟨hT1, hT2⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p V.kst _ hpb'
  have hTs0 : ∀ i, T (V.s0 i) = C (V.s0 i) + X (Fin.castAdd V.e'' i) := fun i => by
    have h := hT1 (Fin.castAdd V.e'' i)
    simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl] at h
    rw [h, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  have hTss : ∀ b', T (V.ss b') = C (V.ss b') + X (Fin.natAdd V.e0 b') := fun b' => by
    have h := hT1 (Fin.natAdd V.e0 b')
    simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr] at h
    rw [h, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  set ξal : V.kst →+* Om := ξ.comp V.al with hξal
  have hξal1 : ∀ x, ‖ξal x‖ ≤ 1 := fun x => by rw [hξal, RingHom.comp_apply, hξ]; exact V.al_le x
  have hF0 : ∀ x ∈ ξal.fieldRange, x ≠ 0 → ‖x‖ = 1 := by
    rintro x ⟨z, rfl⟩ hx
    have hz : z ≠ 0 := by rintro rfl; simp at hx
    have h2 : ‖(ξal z)⁻¹‖ ≤ 1 := by rw [← map_inv₀]; exact hξal1 _
    rw [norm_inv] at h2
    exact le_antisymm (hξal1 z) (by rwa [inv_le_one₀ (norm_pos_iff.2 hx)] at h2)
  obtain ⟨F₁, hF01, hF₁⟩ := triviallyValuedLeCoefficientField (Ω := Om) ξal.fieldRange hF0
  obtain ⟨hS, hB, hMid, hZer, hTwo, -, -, hSP2, hSP3⟩ := substSeriesZeroLocusHasDim_of_isCoefficientField hF₁
  have hEv : EvalSummableRingHom F₁ := hB.2.2.1
  have hC : ContainsConstantsAndVariables F₁ := hB.1
  have hExtra : ScaleTranslateClosed F₁ := hB.2.1
  set j0 : Fin n := Fin.castAdd V.e'' i₀ with hj0
  set lv : Fin n → Om := Fin.append (fun i => if i = i₀ then lam else 0) (fun _ => 1) with hlvdef
  have hlv : ∀ j, ‖lv j‖ ≤ 1 := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun b' => ?_) j
    · rw [hlvdef, Fin.append_left]; split_ifs
      · exact hlam.le
      · simp
    · rw [hlvdef, Fin.append_right]; simp
  let H : Fin L → MvPowerSeries (Fin n) F₁ := fun l m =>
    ⟨coeff m (MvPowerSeries.map ξal (T (cl l))), hF01 ⟨coeff m (T (cl l)), by rw [coeff_map]⟩⟩
  have hH : ∀ l, mapCoeffField F₁ (H l) = MvPowerSeries.map ξal (T (cl l)) := fun l => by
    ext m; rw [mapCoeffField, coeff_map]; rfl
  set Fl : Fin L → MvPowerSeries (Fin n) Om := fun l =>
    (fun m => coeff m (mapCoeffField F₁ (H l)) * ∏ i, lv i ^ m i : MvPowerSeries (Fin n) Om) with hFl
  have hFlo : ∀ l, MemIntegralSubstSeries F₁ (Fl l) := fun l => (hExtra n).1 (H l) lv hlv
  have hFlS : ∀ l, MemSubstSeries F₁ (Fl l) := fun l => ⟨1, Fl l, hFlo l, by simp⟩
  have hevFl : ∀ l (w : Fin n → Om), eval (Fl l) w = Desingularization.NonarchimedeanAnalysis.evalTsum (fun j => lv j * w j) (MvPowerSeries.map ξal (T (cl l))) :=
    fun l w => by rw [hFl]; simp only; rw [eval_rescale_eq_evalTsum_mul, hH]
  set zz : {de : Om // ‖de‖ < 1} → Fin V.e'' → Om := fun de b' => xd de (V.al (V.ss b')) - ξ (V.al (V.ss b'))
    with hzzdef
  have hzz : ∀ de b', ‖zz de b'‖ ≤ ‖(de : Om)‖ := fun de b' =>
    (hxdc de _).trans (mul_le_of_le_one_right (norm_nonneg _) (V.al_le _))
  set pt : {de : Om // ‖de‖ < 1} → (Fin V.e'' → Om) → Fin n → Om := fun de Y =>
    Fin.append (fun i => if i = i₀ then (de : Om) else 0) (fun b' => zz de b' + Y b') with hptdef
  have hpt_c : ∀ de Y i, pt de Y (Fin.castAdd V.e'' i) = if i = i₀ then (de : Om) else 0 := fun de Y i => by
    rw [hptdef]; simp only [Fin.append_left]
  have hpt_n : ∀ de Y b', pt de Y (Fin.natAdd V.e0 b') = zz de b' + Y b' := fun de Y b' => by
    rw [hptdef]; simp only [Fin.append_right]
  have hpt_j0 : ∀ de Y, pt de Y j0 = de := fun de Y => by rw [hj0, hpt_c, if_pos rfl]
  have hlv_c : ∀ i, lv (Fin.castAdd V.e'' i) = if i = i₀ then lam else 0 := fun i => by
    rw [hlvdef, Fin.append_left]
  have hlv_n : ∀ b', lv (Fin.natAdd V.e0 b') = 1 := fun b' => by rw [hlvdef, Fin.append_right]
  have hptD : ∀ de Y, (∀ b', ‖Y b'‖ < 1) → pt de Y ∈ OpenUnitPolydisc n := by
    intro de Y hY j
    refine Fin.addCases (fun i => ?_) (fun b' => ?_) j
    · rw [hpt_c]; split_ifs
      · exact de.2
      · simp
    · rw [hpt_n]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((hzz de b').trans_lt de.2) (hY b'))
  have hkey : ∀ de (Y : Fin V.e'' → Om) (hY : ∀ b', ‖Y b'‖ < 1) (l : Fin L),
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun j => lv j * pt de Y j) (MvPowerSeries.map ξal (T (cl l))) =
        Desingularization.NonarchimedeanAnalysis.evalTsum Y (MvPowerSeries.map ((xd de).comp V.al) (V.tk (cl l))) := by
    intro de Y hY l
    set w' : Fin n → Om := fun j => lv j * pt de Y j with hw'
    have hY1 : ‖Y‖ < 1 := (pi_norm_lt_iff one_pos).2 hY
    set ζ := max ‖(de : Om)‖ ‖Y‖ with hζ
    have hζ1 : ζ < 1 := max_lt de.2 hY1
    have hζ0 : 0 ≤ ζ := le_max_of_le_left (norm_nonneg _)
    have hw'ζ : ∀ j, ‖w' j‖ ≤ ζ := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun b' => ?_) j
      · rw [hw']; beta_reduce; rw [hlv_c, hpt_c]; split_ifs
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hlam.le).trans (le_max_left _ _)
        · simp only [mul_zero, norm_zero]; exact hζ0
      · rw [hw']; beta_reduce; rw [hlv_n, hpt_n, one_mul]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hzz de b') (norm_le_pi_norm Y b'))
    have hw'1 : ∀ j, ‖w' j‖ < 1 := fun j => (hw'ζ j).trans_lt hζ1
    have hxal1 : ∀ x, ‖((xd de).comp V.al) x‖ ≤ 1 := fun x => by
      rw [RingHom.comp_apply, hxdn]; exact V.al_le x
    have key := ringHom_eq_of_eq_on_pBasis V.pb (taylorAt V.tk ((xd de).comp V.al) hxal1 Y hY) (taylorAt T ξal hξal1 w' hw'1)
      ?_ ?_ hζ1 ?_
    · exact (congrArg (fun g : V.kst →+* Om => g (cl l)) key).symm
    · rintro (i | b')
      · simp only [Sum.elim_inl, taylorAt_apply, V.tk_s0, hTs0, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X,
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, RingHom.comp_apply]
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hw'1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, hw']; beta_reduce; rw [hlv_c, hpt_c]
        by_cases hi : i = i₀
        · subst hi; rw [if_pos rfl, if_pos rfl, hmove]; rfl
        · rw [if_neg hi, if_neg hi, hfix de i hi, mul_zero, add_zero]; rfl
      · simp only [Sum.elim_inr, taylorAt_apply, V.tk_ss, hTss, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hY (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hw'1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, hw']; beta_reduce; rw [hlv_n, hpt_n, hzzdef]
        simp only [RingHom.comp_apply, hξal]
        ring
    · rintro (i | b')
      · simp only [Sum.elim_inl, taylorAt_apply, V.tk_s0, MvPowerSeries.map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
        exact hxal1 _
      · simp only [Sum.elim_inr, taylorAt_apply, V.tk_ss, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
        rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hY (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hxal1 _) (hY b').le)
    · intro x
      have h1 := norm_taylorAt_sub_le V.tk V.tk_c ((xd de).comp V.al) hxal1 Y hY (norm_nonneg Y) hY1.le
        (fun b' => norm_le_pi_norm Y b') x
      have h2 := norm_taylorAt_sub_le T hT2 ξal hξal1 w' hw'1 hζ0 hζ1.le hw'ζ x
      have h3 : ‖((xd de).comp V.al) x - ξal x‖ ≤ ζ := by
        rw [RingHom.comp_apply, hξal, RingHom.comp_apply]
        exact ((hxdc de _).trans (mul_le_of_le_one_right (norm_nonneg _) (V.al_le _))).trans (le_max_left _ _)
      exact norm_sub_le_of_le_of_le_of_le _ (((xd de).comp V.al) x) (ξal x) _ (h1.trans (le_max_right _ _)) h3
        (by rw [norm_sub_rev]; exact h2)
  choose A hA using fun i l => hpoly (a i l) (haE i l)
  set PsS : Fin V.e'' → substSeries F₁ hS n := fun i =>
    ∑ l, polynomialHom hS hC j0 (A i l) * (⟨Fl l, hFlS l⟩ : substSeries F₁ hS n) - constHom hS n (y i) with hPsS
  have hsys : ∀ de (Y : Fin V.e'' → Om) (hY : ∀ b', ‖Y b'‖ < 1) (i : Fin V.e''),
      eval ((PsS i : substSeries F₁ hS n) : MvPowerSeries (Fin n) Om) (pt de Y) =
        ∑ l, xd de (a i l) * Desingularization.NonarchimedeanAnalysis.evalTsum Y (MvPowerSeries.map ((xd de).comp V.al) (V.tk (cl l))) - y i := by
    intro de Y hY i
    rw [← evalHom_apply hS hEv _ (hptD de Y hY), hPsS]
    simp only [map_sub, map_sum, map_mul, evalHom_polynomialHom, evalHom_constHom, hpt_j0]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hA i l de).symm, evalHom_apply]
    show _ * eval (Fl l) (pt de Y) = _
    rw [hevFl, hkey de Y hY l]
  set bb : Fin n := Fin.natAdd V.e0 b with hbb
  set Pset : Set (MvPowerSeries (Fin n) Om) :=
    Set.range (fun i => ((PsS i : substSeries F₁ hS n) : MvPowerSeries (Fin n) Om)) ∪
      Set.range (fun i : {i : Fin V.e0 // i ≠ i₀} => (X (Fin.castAdd V.e'' i.1) : MvPowerSeries (Fin n) Om))
    with hPset
  have hPsetS : ∀ f ∈ Pset, MemSubstSeries F₁ f := by
    rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (PsS i).2
    · exact memSubstSeries_X hC _
  have hevX : ∀ w ∈ OpenUnitPolydisc n, ∀ j, eval (X j : MvPowerSeries (Fin n) Om) w = w j := fun w hw j =>
    (hEv n w hw).2.2.2.2 j
  have hevXC : ∀ w ∈ OpenUnitPolydisc n, ∀ j (c0 : Om), eval (X j - C c0 : MvPowerSeries (Fin n) Om) w = w j - c0 := by
    intro w hw j c0
    have := map_sub (evalHom hS hEv w hw) (varX hS hC j) (constHom hS n c0)
    rw [evalHom_varX, evalHom_constHom] at this
    exact this
  have hiso : ∀ de (Y0 : Fin V.e'' → Om), Y0 ∈ Sd de →
      IsIsolatedZero (Pset ∪ {X j0 - C (pt de Y0 j0)}) (pt de Y0) := by
    intro de Y0 hY0
    have hY01 : ∀ b', ‖Y0 b'‖ < 1 := fun b' => (hY0.1 b').trans_lt hρ1
    have hD0 := hptD de Y0 hY01
    obtain ⟨δ0, hδ0, hsep⟩ := exists_pos_le_norm_sub_of_finite (pt de '' Sd de) ((hSfin de).1.image _) (pt de Y0)
    refine ⟨⟨hD0, ?_⟩, min δ0 V.ρ', lt_min hδ0 hρ0, ?_⟩
    · rintro f ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hf)
      · rw [hsys de Y0 hY01 i, hY0.2 i, sub_self]
      · rw [hevX _ hD0, hpt_c, if_neg i.2]
      · rw [Set.mem_singleton_iff] at hf
        rw [hf, hevXC _ hD0, sub_self]
    · intro z' hz' hclose
      have hz'D := hz'.1
      have hz'0 : ∀ f ∈ Pset ∪ {X j0 - C (pt de Y0 j0)}, eval f z' = 0 := hz'.2
      have hj : z' j0 = de := by
        have := hz'0 _ (Or.inr rfl)
        rw [hevXC _ hz'D, hpt_j0, sub_eq_zero] at this
        exact this
      have hcst : ∀ i, i ≠ i₀ → z' (Fin.castAdd V.e'' i) = 0 := fun i hi => by
        have := hz'0 _ (Or.inl (Or.inr ⟨⟨i, hi⟩, rfl⟩))
        rwa [hevX _ hz'D] at this
      set Y' : Fin V.e'' → Om := fun b' => z' (Fin.natAdd V.e0 b') - zz de b' with hY'
      have hz'eq : z' = pt de Y' := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun b' => ?_) j
        · rw [hpt_c]
          split_ifs with hi
          · subst hi; exact hj
          · exact hcst i hi
        · rw [hpt_n, hY']; ring
      have hY'ρ : ∀ b', ‖Y' b'‖ ≤ V.ρ' := by
        intro b'
        have e : Y' b' = (z' (Fin.natAdd V.e0 b') - pt de Y0 (Fin.natAdd V.e0 b')) + Y0 b' := by
          rw [hY', hpt_n]; ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ((hclose _).le.trans (min_le_right _ _)) (hY0.1 b'))
      have hY'1 : ∀ b', ‖Y' b'‖ < 1 := fun b' => (hY'ρ b').trans_lt hρ1
      have hY'S : Y' ∈ Sd de := by
        refine ⟨hY'ρ, fun i => ?_⟩
        have h1 := hz'0 _ (Or.inl (Or.inl ⟨i, rfl⟩))
        rw [hz'eq, hsys de Y' hY'1 i, sub_eq_zero] at h1
        exact h1
      by_contra hne
      have h1 := hsep z' ⟨Y', hY'S, hz'eq.symm⟩ hne
      have h2 : ‖z' - pt de Y0‖ < min δ0 V.ρ' := (pi_norm_lt_iff (lt_min hδ0 hρ0)).2 fun j => by
        simpa using hclose j
      linarith [min_le_left δ0 V.ρ']
  have hε : ∀ ν : ℕ, 0 < (1 - V.ρ') / ((ν : ℝ) + 2) ∧ (1 - V.ρ') / ((ν : ℝ) + 2) ≤ 1 / 2 := fun ν => by
    have hν : (2 : ℝ) ≤ ν + 2 := by have := (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν); linarith
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hε' : ∀ ν : ℕ, (1 - V.ρ') / ((ν : ℝ) + 2) < 1 - V.ρ' ∧ (1 - V.ρ') / ((ν : ℝ) + 2) ≤ 1 / ((ν : ℝ) + 2) :=
    fun ν => by
    have hν : (2 : ℝ) ≤ ν + 2 := by have := (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν); linarith
    refine ⟨(div_lt_iff₀ (by linarith)).2 (by nlinarith), div_le_div_of_nonneg_right (by linarith) (by linarith)⟩
  choose dv hdv0 hdv1 hdvlo hdvhi using fun ν : ℕ =>
    exists_norm_tsum_ge_one_sub_le_pow hinf honto (c b) (hc b) hsup ν (hε ν).1 (hε ν).2
  set deS : ℕ → {de : Om // ‖de‖ < 1} := fun ν => ⟨dv ν, hdv1 ν⟩ with hdeS
  have hzzv : ∀ ν, zz (deS ν) b = ∑' m : ℕ, c b (m + 1) * dv ν ^ (m + 1) := fun ν => by
    rw [hzzdef]; simp only; rw [hser (deS ν) b]; simp [hdeS]
  choose Yv hYv using fun ν => (hSfin (deS ν)).2
  have hQj0 : ∀ ν, pt (deS ν) (Yv ν) j0 = dv ν := fun ν => hpt_j0 _ _
  have hQb : ∀ ν, ‖pt (deS ν) (Yv ν) bb‖ = ‖zz (deS ν) b‖ := by
    intro ν
    have hlo' : V.ρ' < ‖zz (deS ν) b‖ := by
      rw [hzzv]; have := hdvlo ν; linarith [(hε' ν).1]
    rw [hbb, hpt_n, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (ne_of_gt (lt_of_le_of_lt ((hYv ν).1 b) hlo')), max_eq_left (((hYv ν).1 b).trans hlo'.le)]
  refine IsolatedZeroVanishingIdeal.false_of_isIsolatedZero_of_one_sub_inv_le_norm (substSeriesZeroLocusHasDim_of_isCoefficientField hF₁) j0 bb Pset hPsetS (fun ν => pt (deS ν) (Yv ν))
    (fun ν => hiso (deS ν) (Yv ν) (hYv ν)) (fun ν => ?_) (fun ν => ?_) (fun ν => ?_)
  · show pt (deS ν) (Yv ν) j0 ≠ 0
    rw [hQj0]; exact norm_pos_iff.1 (hdv0 ν)
  · show 1 - 1 / ((ν : ℝ) + 2) ≤ ‖pt (deS ν) (Yv ν) bb‖
    rw [hQb, hzzv]; linarith [hdvlo ν, (hε' ν).2]
  · show ‖pt (deS ν) (Yv ν) bb‖ ≤ ‖pt (deS ν) (Yv ν) j0‖ ^ ν
    rw [hQb, hzzv, hQj0]; exact hdvhi ν


end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

end
