import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LocalizationEquiv
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodAtPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.UnitMultipleParameters
import Desingularization.FunctorialResolution.SncCharts.Ingredients.ParameterAndBranchProperties
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialChartParameters
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {d : ℕ} (y' : Fin d → R) (ε : Fin d ≃ Fin d) (s : ℕ)
    (i0 : Fin d) (hZ' : ∀ j : Fin d, j.val < s → y' (ε j) ∈ Z) (j : Fin d) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n := by
  classical exact
  if h : j.val < s ∧ j ≠ i0 then _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' j h.1)
  else if j = i0 then _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ else _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n (y' (ε j))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ringEquiv_mem_maximalIdeal_iff {A A' : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] (e : A ≃+* A')
    (x : A) : e x ∈ maximalIdeal A' ↔ x ∈ maximalIdeal A := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
  exact MulEquiv.isUnit_map (e : A ≃* A')

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.unit_mul_mem_maximalIdeal_iff {A : Type u} [CommRing A] [IsLocalRing A] {u x : A} (hu : IsUnit u) :
    u * x ∈ maximalIdeal A ↔ x ∈ maximalIdeal A := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, not_iff_not, IsUnit.mul_iff]
  exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters {A : Type u} [CommRing A] {m : ℕ} (z : Fin m → A) (s : ℕ) (i0 : Fin m)
    (Q' : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < s})) (z i0))) (j : Fin m) :
    Localization.AtPrime Q'.asIdeal :=
  if h : j.val < s ∧ j ≠ i0 then
    (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < s})) (z i0)) (Localization.AtPrime Q'.asIdeal)
      ⟨algebraMap A (Localization.Away (z i0)) (z j) * IsLocalization.Away.invSelf (z i0),
        Algebra.subset_adjoin ⟨z j, Ideal.subset_span ⟨j, h.1, rfl⟩, rfl⟩⟩)
  else algebraMap A (Localization.AtPrime Q'.asIdeal) (z j)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters_of_lt {A : Type u} [CommRing A] {m : ℕ} (z : Fin m → A) (s : ℕ) (i0 : Fin m)
    (Q' : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < s})) (z i0))) (j : Fin m)
    (h : j.val < s ∧ j ≠ i0) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters z s i0 Q' j =
      algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < s})) (z i0)) (Localization.AtPrime Q'.asIdeal)
        ⟨algebraMap A (Localization.Away (z i0)) (z j) * IsLocalization.Away.invSelf (z i0),
          Algebra.subset_adjoin ⟨z j, Ideal.subset_span ⟨j, h.1, rfl⟩, rfl⟩⟩ := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters, dif_pos h]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters_of_not_lt {A : Type u} [CommRing A] {m : ℕ} (z : Fin m → A) (s : ℕ) (i0 : Fin m)
    (Q' : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < s})) (z i0))) (j : Fin m)
    (h : ¬ (j.val < s ∧ j ≠ i0)) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters z s i0 Q' j = algebraMap A (Localization.AtPrime Q'.asIdeal) (z j) := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters, dif_neg h]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChart_parameters_extend (hcc : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.BlowupChartParametersExtendToRegularSystem.{u}) (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (m : ℕ) (z : Fin m → A) (hz : Ideal.span (Set.range z) = maximalIdeal A)
    (hd : ringKrullDim A = m) (s : ℕ) (i0 : Fin m) (hi0 : i0.val < s) (hs : s ≤ m)
    (Q' : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < s})) (z i0)))
    (hQ' : Q'.asIdeal.comap (algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart (Ideal.span (z '' {j | j.val < s})) (z i0))) =
      maximalIdeal A) :
    ∃ (p : ℕ) (w : Fin p → Localization.AtPrime Q'.asIdeal)
      (ι : {j // _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters z s i0 Q' j ∈ maximalIdeal (Localization.AtPrime Q'.asIdeal)} → Fin p),
      Ideal.span (Set.range w) = maximalIdeal _ ∧ ringKrullDim (Localization.AtPrime Q'.asIdeal) = p ∧
      Function.Injective ι ∧ ∀ j, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters z s i0 Q' j.1 = w (ι j) :=
  hcc A m z hz hd s i0 hi0 hs Q' hQ'

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_regularParameters_monomialChart_of_mem (hcc : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.BlowupChartParametersExtendToRegularSystem.{u}) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K}
    (n : Fin r → ℤ) (hc : c ≠ 0) (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] (hgQ : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ ∈ Q) {d : ℕ} (y' : Fin d → R)
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A]
    [IsLocalization.AtPrime A (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))]
    (hyA : Ideal.span (Set.range (fun j => algebraMap R A (y' j))) = maximalIdeal A) (hdA : ringKrullDim A = d)
    (S : Finset (Fin d))
    (hJ : Z.map (algebraMap R A) = Ideal.span ((fun j => algebraMap R A (y' j)) '' (S : Set (Fin d))))
    (s : ℕ) (hS : S.card = s) (ε : Fin d ≃ Fin d) (hε : ∀ j, ε j ∈ S ↔ j.val < s) (i0 : Fin d) (hi0 : i0.val < s)
    (hZ' : ∀ j : Fin d, j.val < s → y' (ε j) ∈ Z) (hi0Q : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' i0 hi0) ∉ Q) :
    ∃ (p : ℕ) (v : Fin p → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (ι : Fin d → Fin p), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q v ∧
      Set.InjOn ι {j | _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q} ∧
      ∀ j, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q → v (ι j) = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j := by
  classical
  have hz : Ideal.span (Set.range (fun j => algebraMap R A (y' (ε j)))) = maximalIdeal A := by
    have : Set.range (fun j => algebraMap R A (y' (ε j))) = Set.range (fun j => algebraMap R A (y' j)) :=
      ε.surjective.range_comp (fun j => algebraMap R A (y' j))
    rw [this]; exact hyA
  have hJ' : Ideal.span ((fun j => algebraMap R A (y' (ε j))) '' {j | j.val < s}) = Z.map (algebraMap R A) := by
    rw [hJ]
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨ε j, (hε j).2 hj, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨ε.symm m, ?_, by show algebraMap R A (y' (ε (ε.symm m))) = _; rw [Equiv.apply_symm_apply]⟩
      have := (hε (ε.symm m)).1; simp only [Equiv.apply_symm_apply] at this; exact this hm
  have hs : s ≤ d := by rw [← hS]; exact (Finset.card_le_univ S).trans (by simp)
  have hglue := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_blowupChart_localization_equiv_monomialChart R Z n hc hg hgZ Q (y' (ε i0)) (hZ' i0 hi0) hi0Q A
    (Ideal.span ((fun j => algebraMap R A (y' (ε j))) '' {j | j.val < s})) hJ'
  refine hglue.elim fun Q' hQ' => hQ'.elim fun Ψ hΨ => ?_
  have hch := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChart_parameters_extend hcc A d (fun j => algebraMap R A (y' (ε j))) hz hdA s i0 hi0 hs Q' hΨ.1
  refine hch.elim fun p hp => hp.elim fun w hw => hw.elim fun ι hι => ?_
  have hF : ∀ (j : Fin d) (h : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j ∈ maximalIdeal (Localization.AtPrime Q'.asIdeal)),
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j = w (ι ⟨j, h⟩) :=
    fun j h => hι.2.2.2 ⟨j, h⟩
  have hu0 : IsUnit (algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' i0 hi0))) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ Q _).2 hi0Q
  have hrel : ∀ j, ∃ u : Localization.AtPrime Q, IsUnit u ∧
      algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j) = u * Ψ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j) := by
    intro j
    by_cases h : j.val < s ∧ j ≠ i0
    · refine ⟨_, hu0, ?_⟩
      have h1 := hΨ.2.2 (y' (ε j)) (hZ' j h.1) (Algebra.subset_adjoin ⟨(fun j => algebraMap R A (y' (ε j))) j, Ideal.subset_span ⟨j, h.1, rfl⟩, rfl⟩)
      have h2 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' j h.1) := by simp only [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters, dif_pos h]
      have h3 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters_of_lt (fun j => algebraMap R A (y' (ε j))) s i0 Q' j h
      rw [h2, h3, mul_comm]
      exact h1.symm
    · have h3 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j = algebraMap A (Localization.AtPrime Q'.asIdeal) (algebraMap R A (y' (ε j))) :=
        _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters_of_not_lt (fun j => algebraMap R A (y' (ε j))) s i0 Q' j h
      by_cases hj : j = i0
      · subst hj
        refine ⟨(hu0.unit⁻¹ : (Localization.AtPrime Q)ˣ), Units.isUnit _, ?_⟩
        have h2 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s j hZ' j = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ := by rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters, dif_neg h, if_pos rfl]
        have h4 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n (y' (ε j)) = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n (hZ' j hi0) * _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ := by
          apply Subtype.ext
          show (y' (ε j) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (y' (ε j) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * AddMonoidAlgebra.single n c
          rw [mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n), _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hc, mul_one]
        rw [h2, h3, hΨ.2.1 (y' (ε j)), h4, map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      · refine ⟨1, isUnit_one, ?_⟩
        have h2 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n (y' (ε j)) := by
          simp only [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters, dif_neg h, if_neg hj]
        rw [one_mul]
        exact (congrArg (algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q)) h2).trans
          ((hΨ.2.1 (y' (ε j))).symm.trans (congrArg Ψ h3.symm))
  have hmem : ∀ j, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j ∈ Q ↔ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j ∈ maximalIdeal (Localization.AtPrime Q'.asIdeal) := by
    intro j
    refine (hrel j).elim fun u hu => ?_
    have e1 := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q
      (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j)).symm
    have e2 : algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j) ∈
        maximalIdeal (Localization.AtPrime Q) ↔
        Ψ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j) ∈ maximalIdeal (Localization.AtPrime Q) := by
      rw [hu.2]; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.unit_mul_mem_maximalIdeal_iff hu.1
    exact e1.trans (e2.trans (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ringEquiv_mem_maximalIdeal_iff Ψ _))
  have hi0m : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' i0 ∈ maximalIdeal (Localization.AtPrime Q'.asIdeal) := by
    rw [← hmem]
    have h2 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' i0 = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ := by
      simp only [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters, ne_eq, not_true_eq_false, and_false, dif_neg, not_false_eq_true, if_pos]
    rw [h2]; exact hgQ
  let ι' : Fin d → Fin p := fun j =>
    if h : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j ∈ maximalIdeal (Localization.AtPrime Q'.asIdeal) then ι ⟨j, h⟩ else ι ⟨i0, hi0m⟩
  have hι' : ∀ j (h : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j ∈ maximalIdeal (Localization.AtPrime Q'.asIdeal)), ι' j = ι ⟨j, h⟩ :=
    fun j h => by simp only [ι', dif_pos h]
  have hw2 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.regularParameters_ringEquiv Ψ w hι.1 hι.2.1
  let v : Fin p → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n := fun l =>
    if h : ∃ j, ∃ hj : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j ∈ maximalIdeal (Localization.AtPrime Q'.asIdeal), ι ⟨j, hj⟩ = l then
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' h.choose
    else (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_algebraMap_eq_unit_mul Q (Ψ (w l))).choose
  have hvu : ∀ l, ∃ u : Localization.AtPrime Q, IsUnit u ∧ algebraMap _ _ (v l) = u * Ψ (w l) := by
    intro l
    by_cases h : ∃ j, ∃ hj : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j ∈ maximalIdeal (Localization.AtPrime Q'.asIdeal), ι ⟨j, hj⟩ = l
    · have hv : v l = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' h.choose := by simp only [v, dif_pos h]
      refine h.choose_spec.elim fun hj hl => ?_
      refine (hrel h.choose).elim fun u hu => ⟨u, hu.1, ?_⟩
      rw [hv, hu.2, hF _ hj, hl]
    · have hv : v l = (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_algebraMap_eq_unit_mul Q (Ψ (w l))).choose := by simp only [v, dif_neg h]
      rw [hv]
      exact (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_algebraMap_eq_unit_mul Q (Ψ (w l))).choose_spec
  choose u hu1 hu2 using hvu
  refine ⟨p, v, ι', _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isRegularParametersAt_of_unit_mul Q _ hw2.1 hw2.2 v u hu1 hu2, ?_, ?_⟩
  · intro j hj j' hj' hjj
    have h1 := (hmem j).1 hj
    have h2 := (hmem j').1 hj'
    rw [hι' j h1, hι' j' h2] at hjj
    exact congrArg Subtype.val (hι.2.2.1 hjj)
  · intro j hj
    have h1 := (hmem j).1 hj
    have hex : ∃ j', ∃ hj' : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.blowupChartParameters (fun j => algebraMap R A (y' (ε j))) s i0 Q' j' ∈ maximalIdeal (Localization.AtPrime Q'.asIdeal), ι ⟨j', hj'⟩ = ι' j :=
      ⟨j, h1, (hι' j h1).symm⟩
    have hv : v (ι' j) = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' hex.choose := by simp only [v, dif_pos hex]
    refine hex.choose_spec.elim fun hj' hl => ?_
    have hl' := hl.trans (hι' j h1)
    have := congrArg Subtype.val (hι.2.2.1 hl')
    rw [hv]
    exact congrArg _ this

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialChartParameters
