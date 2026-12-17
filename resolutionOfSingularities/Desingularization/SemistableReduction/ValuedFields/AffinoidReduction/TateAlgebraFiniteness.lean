import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ExtensionAutomorphism
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorExpansion
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BoundedResidueField

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem tateAlgebra_finiteness {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsWeightFrame : ExistsWeightFrame k p) (hOr : ExistsOrthogonalBasis k p) (hReductionFiniteOfLarge : FiniteExtensionBound k p) (hAff : AffineSemistableReduction k p) :
    IsTateFinite k p := by
  have hRes : ResidueFieldProperties k p := residueField_extension_finite HullDynamics.exists_taylorExpansion
  intro K P _ _ _ _ _ η n n' j m T hEssFiniteType E
  classical
  have hR : boundedResidueField T := hRes K P η n n' j m T hEssFiniteType
  have : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  have : CompleteSpace E.Q := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  obtain ⟨M, h, A, hWFA, hL⟩ := exists_large hR hExistsWeightFrame
  have hFin4 : T.finiteness h A := hReductionFiniteOfLarge K P η n n' j m T hEssFiniteType (hOr K P η n n' j m T hEssFiniteType) M h A hWFA hL
  obtain ⟨W, s, b, hW, hgauss, hb, hspan⟩ := hAff K P η n n' j m T hEssFiniteType M h A hWFA hFin4
  obtain ⟨s₄, β, hβ, hF4'⟩ := hFin4
  have hSAKK : ∀ y ∈ sourceAlgebra T, y ∈ T.KK := fun y hy =>
    (Subring.closure_le (t := T.KK.toSubring)).2 (Set.union_subset (fun z hz => T.le₂ hz)
      (by rintro _ ⟨g, rfl⟩; exact T.L_le g)) hy
  have hwSA : ∀ l, MvPolynomial.eval (fun a => ∑ l, A a l * η (h l)) (W l) ∈ sourceAlgebra T := fun l => by
    rw [MvPolynomial.eval_eq]
    exact Subring.sum_mem _ fun d _ => Subring.mul_mem _ (le_subalgebra (hW l d).1)
      (Subring.prod_mem _ fun a _ => Subring.pow_mem _ (x_mem_subalgebra h A hWFA.mem a) _)
  let w : Fin m → T.KK := fun l => ⟨_, hSAKK _ (hwSA l)⟩
  have hw : ∀ l, ‖(w l : P)‖ ≤ 1 := hgauss.1
  have hτ : ∀ l, IntegralityCondition (extensionAutomorphism E w l) := isIntegral_tau hR E w hw
  have hτR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (extensionAutomorphism E w l) := fun l =>
    isRestricted_map _ hiso (hR.2.2.2.2 (w l) (subalgebra_le_adjoin (hwSA l)))
  have hbK : ∀ i, b i ∈ T.KK := fun i => hR.2.2.2.1 _ (hb i).1
  have hβs : ∀ k, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (β k : GlobalFrames.series m P) ≤ 1 := fun k =>
    supNorm_le zero_le_one fun I => by rw [MvPolynomial.coeff_coe]; exact hβ k I
  set bb := extensionBound hR E b hb β
  have hbbR : ∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (bb u) := fun u =>
    isRestricted_mul (isRestricted_map _ hiso (hR.2.2.2.2 ⟨b u.2, hbK u.2⟩ (hb u.2).1))
      (isRestricted_map _ hiso (isRestricted_coe _))
  have hbb1 : ∀ u, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (bb u) ≤ 1 := fun u => by
    refine (supNorm_mul_le (hasBoundedCoeffs_map _ hiso (hasBoundedCoeffs_restrict hR _)) (hasBoundedCoeffs_map _ hiso (restricted_bound (isRestricted_coe _)))).trans ?_
    rw [supNorm_map _ hiso, supNorm_map _ hiso, supNorm_restrict hR]
    have h1 : ‖(⟨b u.2, hbK u.2⟩ : T.KK)‖ ≤ 1 := (hb u.2).2
    nlinarith [hβs u.1, norm_nonneg (⟨b u.2, hbK u.2⟩ : T.KK),
      supNorm_nonneg (β u.1 : GlobalFrames.series m P)]
  have happ := fun {g : GlobalFrames.series m P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (hg1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g ≤ 1) =>
    exists_approx_representative hR E w hw b hb hspan h A hWFA.mem hWFA.le β hF4' hg hg1
  obtain ⟨θ₀, hθ₀, h1⟩ := happ Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.isRestricted_one (le_of_eq supNorm_one)
  have hstep0 : ∀ (q : Fin m × (Fin s₄ × Fin s)), ∃ θ, θ < 1 ∧ representative (extensionAutomorphism E w) bb θ (X q.1 * bb q.2) := by
    intro q
    have hgR : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (X q.1 * (T.restriction ⟨b q.2.2, hbK q.2.2⟩ * (β q.2.1 : GlobalFrames.series m P))) :=
      isRestricted_mul (isRestricted_X _) (isRestricted_mul (hR.2.2.2.2 _ (hb q.2.2).1) (isRestricted_coe _))
    have hg1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (X q.1 * (T.restriction ⟨b q.2.2, hbK q.2.2⟩ * (β q.2.1 : GlobalFrames.series m P))) ≤ 1 := by
      refine (supNorm_mul_le (hasBoundedCoeffs_X _) (hasBoundedCoeffs_mul (hasBoundedCoeffs_restrict hR _) (restricted_bound (isRestricted_coe _)))).trans ?_
      rw [supNorm_X, one_mul]
      refine (supNorm_mul_le (hasBoundedCoeffs_restrict hR _) (restricted_bound (isRestricted_coe _))).trans ?_
      rw [supNorm_restrict hR]
      have h1 : ‖(⟨b q.2.2, hbK q.2.2⟩ : T.KK)‖ ≤ 1 := (hb q.2.2).2
      nlinarith [hβs q.2.1, norm_nonneg (⟨b q.2.2, hbK q.2.2⟩ : T.KK),
        supNorm_nonneg (β q.2.1 : GlobalFrames.series m P)]
    obtain ⟨θ, hθ, hr⟩ := happ hgR hg1
    refine ⟨θ, hθ, ?_⟩
    have : map (E.i : P →+* E.Q) (X q.1 * (T.restriction ⟨b q.2.2, hbK q.2.2⟩ * (β q.2.1 : GlobalFrames.series m P))) =
        X q.1 * bb q.2 := by
      rw [map_mul, map_mul, map_X]; rfl
    rwa [this] at hr
  choose θs hθs hrs using hstep0
  set θ := (Finset.univ : Finset (Fin m × (Fin s₄ × Fin s))).fold max (max (1 / 2) θ₀) θs
  have hθ1 : θ < 1 := (Finset.fold_max_lt _).2 ⟨max_lt (by norm_num) hθ₀, fun q _ => hθs q⟩
  have hθ0 : (0 : ℝ) < θ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    ((Finset.le_fold_max _).2 (Or.inl (le_max_left _ _)))
  have hmon : ∀ {θ' θ'' : ℝ} {g : GlobalFrames.series m E.Q}, representative (extensionAutomorphism E w) bb θ' g → θ' ≤ θ'' →
      representative (extensionAutomorphism E w) bb θ'' g := fun ⟨c, hc, he⟩ hle => ⟨c, hc, he.trans hle⟩
  have h1' : representative (extensionAutomorphism E w) bb θ 1 := by
    refine hmon ?_ ((Finset.le_fold_max _).2 (Or.inl (le_max_right _ _)))
    simpa using h1
  have hstep : ∀ l u, representative (extensionAutomorphism E w) bb θ (X l * bb u) := fun l u =>
    hmon (hrs (l, u)) ((Finset.le_fold_max _).2 (Or.inr ⟨(l, u), Finset.mem_univ _, le_rfl⟩))
  have hmono := representative_monomial hτ hτR hbbR hθ0.le hstep h1'
  let e : Fin (s₄ * s) ≃ Fin s₄ × Fin s := finProdFinEquiv.symm
  exact ⟨{
    w := w
    w_mem := fun l => subalgebra_le_adjoin (hwSA l)
    gauss := hgauss
    s := s
    b := b
    b_mem := hb
    span := hspan
    gaussE := gaussNorm_abs hτ hτR hbbR hbb1 hθ1 hmono
    s' := s₄ * s
    b' := fun i => bb (e i)
    b'_mem := fun i => ⟨hbbR (e i), hbb1 (e i)⟩
    spanE := fun f hf => by
      obtain ⟨c, hc, hfeq⟩ := span_abs_eq hτ hτR hbbR hbb1 hθ0 hθ1 hmono hf
      refine ⟨fun i => c (e i), fun i => hc (e i), ?_⟩
      rw [hfeq]
      exact (Equiv.sum_comp e (fun u => GlobalFrames.comparison (extensionAutomorphism E w) (c u) * bb u)).symm }⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
