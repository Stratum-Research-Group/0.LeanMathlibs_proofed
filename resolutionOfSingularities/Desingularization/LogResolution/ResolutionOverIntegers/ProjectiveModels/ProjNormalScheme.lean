import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.HomogeneousIntegralClosureAway
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum HomogeneousLocalization

theorem isDomain_and_isIntegrallyClosed_stalk_of_isAffineOpen {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) [IsDomain Γ(X, U)]
    [IsIntegrallyClosed Γ(X, U)] (x : X) (hx : x ∈ U) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have hloc := hU.isLocalization_stalk ⟨x, hx⟩
  have hM := Ideal.primeCompl_le_nonZeroDivisors (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _ hM,
    isIntegrallyClosed_of_isLocalization _ _ hM⟩

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] (S : Subalgebra R (MvPolynomial Unit K))

theorem exists_pos_degree_notMem_asHomogeneousIdeal (x : Proj (homogeneousIntegralClosureGrading (univariateGrading R K) S)) :
    ∃ d, 0 < d ∧ ∃ f ∈ homogeneousIntegralClosureGrading (univariateGrading R K) S d, f ∉ x.asHomogeneousIdeal := by
  have h := x.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le] at h
  push Not at h
  obtain ⟨i, hi, hle⟩ := h
  rw [SetLike.not_le_iff_exists] at hle
  obtain ⟨f, hf, hfx⟩ := hle
  exact ⟨i, hi, f, hf, hfx⟩

theorem evalOne_ne_zero_of_notMem {d : ℕ} {f : homogeneousIntegralClosure (univariateGrading R K) S} (hf : f ∈ homogeneousIntegralClosureGrading (univariateGrading R K) S d)
    {P : HomogeneousIdeal (homogeneousIntegralClosureGrading (univariateGrading R K) S)} (hfP : f ∉ P) : evalOne (f : MvPolynomial Unit K) ≠ 0 := by
  intro h
  have h0 : f = 0 := Subtype.ext (eq_zero_of_evalOne_eq_zero hf.1 h)
  exact hfP (h0 ▸ zero_mem P)

theorem isNormalScheme_proj : IsNormalScheme (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) S)) := by
  intro x
  obtain ⟨d, hd, f, hf, hfx⟩ := exists_pos_degree_notMem_asHomogeneousIdeal S x
  have hf0 := evalOne_ne_zero_of_notMem S hf hfx
  have hU := Proj.isAffineOpen_basicOpen (homogeneousIntegralClosureGrading (univariateGrading R K) S) f hf hd
  let e := (Proj.basicOpenIsoAway (homogeneousIntegralClosureGrading (univariateGrading R K) S) f hf hd).commRingCatIsoToRingEquiv
  have : IsDomain (Away (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) := isDomain_away hf hf0
  have : IsIntegrallyClosed (Away (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) := isIntegrallyClosed_away hf hf0
  have : IsDomain Γ(Proj (homogeneousIntegralClosureGrading (univariateGrading R K) S), Proj.basicOpen (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) :=
    e.symm.toMulEquiv.isDomain
  have : IsIntegrallyClosed Γ(Proj (homogeneousIntegralClosureGrading (univariateGrading R K) S), Proj.basicOpen (homogeneousIntegralClosureGrading (univariateGrading R K) S) f) :=
    IsIntegrallyClosed.of_equiv e
  exact isDomain_and_isIntegrallyClosed_stalk_of_isAffineOpen hU x hfx

noncomputable def projectiveSpectrumBot {d : ℕ} (hd : 0 < d) {f : homogeneousIntegralClosure (univariateGrading R K) S} (hf : f ∈ homogeneousIntegralClosureGrading (univariateGrading R K) S d) (hf0 : f ≠ 0) :
    ProjectiveSpectrum (homogeneousIntegralClosureGrading (univariateGrading R K) S) where
  asHomogeneousIdeal := ⊥
  isPrime := by simpa using Ideal.isPrime_bot
  not_irrelevant_le h := hf0 (by
    have h1 : f ∈ (⊥ : HomogeneousIdeal (homogeneousIntegralClosureGrading (univariateGrading R K) S)).toIdeal :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem _ hd hf)
    rwa [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h1)

theorem isIntegral_proj_of_ne_zero {d : ℕ} (hd : 0 < d) {f : homogeneousIntegralClosure (univariateGrading R K) S} (hf : f ∈ homogeneousIntegralClosureGrading (univariateGrading R K) S d)
    (hf0 : f ≠ 0) : IsIntegral (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) S)) := by
  have hN := isNormalScheme_proj S
  have : ∀ x : Proj (homogeneousIntegralClosureGrading (univariateGrading R K) S), _root_.IsReduced ((Proj (homogeneousIntegralClosureGrading (univariateGrading R K) S)).presheaf.stalk x) :=
    fun x => by have := (hN x).1; infer_instance
  have : IsReduced (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) S)) := isReduced_of_isReduced_stalk _
  have : IrreducibleSpace (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) S)) := by
    rw [irreducibleSpace_def]
    have hcl : closure ({projectiveSpectrumBot S hd hf hf0} : Set (ProjectiveSpectrum (homogeneousIntegralClosureGrading (univariateGrading R K) S))) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      rw [← ProjectiveSpectrum.le_iff_mem_closure]
      exact (ProjectiveSpectrum.as_ideal_le_as_ideal _ _ _).1
        (show (⊥ : HomogeneousIdeal _) ≤ _ from bot_le)
    have := (isIrreducible_singleton (x := projectiveSpectrumBot S hd hf hf0)).closure
    rw [hcl] at this
    exact this
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
