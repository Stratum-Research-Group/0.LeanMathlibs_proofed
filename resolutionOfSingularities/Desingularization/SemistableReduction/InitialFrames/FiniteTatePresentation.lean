import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.ProductBasis
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.OrthonormalFrames.TaylorPoints
import Desingularization.SemistableReduction.TaylorPolydiscs.UniqueTaylorMap
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation Desingularization.SemistableReduction.AffinoidFrames.ApproximateRepresentation

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem hasFiniteTatePresentation_of_orthonormalFlag {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsOrthonormalFlag : ExistsOrthonormalFlag k p) (hOr : AllOrthonormal k p) (hReductionFiniteOfLarge : ReductionFiniteOfLarge k p) (hAff : TateDecompositionOfFlag k p) :
    HasFiniteTatePresentation k p := by
  have hRes : RestrictionIsometric k p := restrictionIsometric_of_existsUniqueTaylorMap UniversalPolydiscs.existsUniqueTaylorMap
  intro K P _ _ _ _ _ η n n' j m T hEssFiniteType E
  classical
  have hR : RestrictionProperties T := hRes K P η n n' j m T hEssFiniteType
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  obtain ⟨M, h, A, hWFA, hL⟩ := exists_isOrthonormalFlag_isLarge hR hExistsOrthonormalFlag
  have hReductionFinite : T.ReductionFinite h A := hReductionFiniteOfLarge K P η n n' j m T hEssFiniteType (hOr K P η n n' j m T hEssFiniteType) M h A hWFA hL
  obtain ⟨W, s, b, hW, hgauss, hb, hspan⟩ := hAff K P η n n' j m T hEssFiniteType M h A hWFA hReductionFinite
  obtain ⟨s₄, β, hβ, hF4'⟩ := hReductionFinite
  have hSAKK : ∀ y ∈ closureCoeffFieldRange T, y ∈ T.KK := fun y hy =>
    (Subring.closure_le (t := T.KK.toSubring)).2 (Set.union_subset (fun z hz => T.le₂ hz)
      (by rintro _ ⟨g, rfl⟩; exact T.L_le g)) hy
  have hwSA : ∀ l, MvPolynomial.eval (fun a => ∑ l, A a l * η (h l)) (W l) ∈ closureCoeffFieldRange T := fun l => by
    rw [MvPolynomial.eval_eq]
    exact Subring.sum_mem _ fun d _ => Subring.mul_mem _ (mem_closureCoeffFieldRange_of_mem_coeffField (hW l d).1)
      (Subring.prod_mem _ fun a _ => Subring.pow_mem _ (sum_mul_map_mem_closureCoeffFieldRange h A hWFA.mem a) _)
  let w : Fin m → T.KK := fun l => ⟨_, hSAKK _ (hwSA l)⟩
  have hw : ∀ l, ‖(w l : P)‖ ≤ 1 := hgauss.1
  have hτ : ∀ l, CoeffsNormLeOne (mapRestrictionCoord E w l) := coeffsNormLeOne_mapRestrictionCoord hR E w hw
  have hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (mapRestrictionCoord E w l) := fun l =>
    isRestricted_map _ hiso (hR.2.2.2.2 (w l) (mem_adjoinClosure_of_mem_closureCoeffFieldRange (hwSA l)))
  have hbK : ∀ i, b i ∈ T.KK := fun i => hR.2.2.2.1 _ (hb i).1
  have hβs : ∀ k, Desingularization.NonarchimedeanAnalysis.supNorm (β k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ≤ 1 := fun k =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => by rw [MvPolynomial.coeff_coe]; exact hβ k I
  set bb := productBasis hR E b hb β
  have hbbR : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (bb u) := fun u =>
    isRestricted_mul (isRestricted_map _ hiso (hR.2.2.2.2 ⟨b u.2, hbK u.2⟩ (hb u.2).1))
      (isRestricted_map _ hiso (isRestricted_coe _))
  have hbb1 : ∀ u, Desingularization.NonarchimedeanAnalysis.supNorm (bb u) ≤ 1 := fun u => by
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (isBounded_map _ hiso (isBounded_restriction hR _)) (isBounded_map _ hiso (isBounded_of_isRestricted (isRestricted_coe _)))).trans ?_
    rw [supNorm_map _ hiso, supNorm_map _ hiso, supNorm_restriction hR]
    have h1 : ‖(⟨b u.2, hbK u.2⟩ : T.KK)‖ ≤ 1 := (hb u.2).2
    nlinarith [hβs u.1, norm_nonneg (⟨b u.2, hbK u.2⟩ : T.KK),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β u.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)]
  have happ := fun {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hg1 : Desingularization.NonarchimedeanAnalysis.supNorm g ≤ 1) =>
    exists_isApproxRepresented_map hR E w hw b hb hspan h A hWFA.mem hWFA.le β hF4' hg hg1
  obtain ⟨θ₀, hθ₀, h1⟩ := happ Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_one (le_of_eq Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one)
  have hstep0 : ∀ (q : Fin m × (Fin s₄ × Fin s)), ∃ θ, θ < 1 ∧ IsApproxRepresented (mapRestrictionCoord E w) bb θ (X q.1 * bb q.2) := by
    intro q
    have hgR : Desingularization.NonarchimedeanAnalysis.IsRestricted (X q.1 * (T.restriction ⟨b q.2.2, hbK q.2.2⟩ * (β q.2.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P))) :=
      isRestricted_mul (isRestricted_X _) (isRestricted_mul (hR.2.2.2.2 _ (hb q.2.2).1) (isRestricted_coe _))
    have hg1 : Desingularization.NonarchimedeanAnalysis.supNorm (X q.1 * (T.restriction ⟨b q.2.2, hbK q.2.2⟩ * (β q.2.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P))) ≤ 1 := by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (isBounded_restriction hR _) (isBounded_of_isRestricted (isRestricted_coe _)))).trans ?_
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X, one_mul]
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (isBounded_restriction hR _) (isBounded_of_isRestricted (isRestricted_coe _))).trans ?_
      rw [supNorm_restriction hR]
      have h1 : ‖(⟨b q.2.2, hbK q.2.2⟩ : T.KK)‖ ≤ 1 := (hb q.2.2).2
      nlinarith [hβs q.2.1, norm_nonneg (⟨b q.2.2, hbK q.2.2⟩ : T.KK),
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β q.2.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)]
    obtain ⟨θ, hθ, hr⟩ := happ hgR hg1
    refine ⟨θ, hθ, ?_⟩
    have : map (E.i : P →+* E.Q) (X q.1 * (T.restriction ⟨b q.2.2, hbK q.2.2⟩ * (β q.2.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P))) =
        X q.1 * bb q.2 := by
      rw [map_mul, map_mul, map_X]; rfl
    rwa [this] at hr
  choose θs hθs hrs using hstep0
  set θ := (Finset.univ : Finset (Fin m × (Fin s₄ × Fin s))).fold max (max (1 / 2) θ₀) θs
  have hθ1 : θ < 1 := (Finset.fold_max_lt _).2 ⟨max_lt (by norm_num) hθ₀, fun q _ => hθs q⟩
  have hθ0 : (0 : ℝ) < θ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    ((Finset.le_fold_max _).2 (Or.inl (le_max_left _ _)))
  have hmon : ∀ {θ' θ'' : ℝ} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q}, IsApproxRepresented (mapRestrictionCoord E w) bb θ' g → θ' ≤ θ'' →
      IsApproxRepresented (mapRestrictionCoord E w) bb θ'' g := fun ⟨c, hc, he⟩ hle => ⟨c, hc, he.trans hle⟩
  have h1' : IsApproxRepresented (mapRestrictionCoord E w) bb θ 1 := by
    refine hmon ?_ ((Finset.le_fold_max _).2 (Or.inl (le_max_right _ _)))
    simpa using h1
  have hstep : ∀ l u, IsApproxRepresented (mapRestrictionCoord E w) bb θ (X l * bb u) := fun l u =>
    hmon (hrs (l, u)) ((Finset.le_fold_max _).2 (Or.inr ⟨(l, u), Finset.mem_univ _, le_rfl⟩))
  have hmono := isApproxRepresented_monomial hτ hτR hbbR hθ0.le hstep h1'
  let e : Fin (s₄ * s) ≃ Fin s₄ × Fin s := finProdFinEquiv.symm
  exact ⟨{
    w := w
    w_mem := fun l => mem_adjoinClosure_of_mem_closureCoeffFieldRange (hwSA l)
    gauss := hgauss
    s := s
    b := b
    b_mem := hb
    span := hspan
    gaussE := norm_coeff_le_supNorm_aeval_of_isApproxRepresented hτ hτR hbbR hbb1 hθ1 hmono
    s' := s₄ * s
    b' := fun i => bb (e i)
    b'_mem := fun i => ⟨hbbR (e i), hbb1 (e i)⟩
    spanE := fun f hf => by
      obtain ⟨c, hc, hfeq⟩ := exists_eq_sum_comp_mul hτ hτR hbbR hbb1 hθ0 hθ1 hmono hf
      refine ⟨fun i => c (e i), fun i => hc (e i), ?_⟩
      rw [hfeq]
      exact (Equiv.sum_comp e (fun u => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mapRestrictionCoord E w) (c u) * bb u)).symm }⟩

end Desingularization.SemistableReduction.AffinoidFrames
