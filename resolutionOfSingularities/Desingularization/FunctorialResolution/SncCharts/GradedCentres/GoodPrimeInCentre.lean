import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreInParameterSpan
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.QuotientProducts
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodAtPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodPrimeOffCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialChartParameterIndices
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialChartParameters
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ParameterReordering
import Desingularization.FunctorialResolution.SncCharts.Ingredients.ParameterAndBranchProperties
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodPrimeInCentre
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

set_option maxHeartbeats 800000 in
open Classical in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isGoodAtPrime_monomialChart_of_mem (hcc : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.BlowupChartParametersExtendToRegularSystem.{u}) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ) (hgood : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R π e)
    (hb : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P ≤ s) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)) [Q.IsPrime] (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal _ Q)
    (hgQ : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n ⟨_, hg⟩ ∈ Q) (π' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hπ' : π' ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)
    (hπ'e : π' * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ s = π)
    (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)) [IsNoetherianRing (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)] :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) π' (Fin.snoc e (AddMonoidAlgebra.single n c)) Q (s - 1) := by
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hgood.1
  have hπR : π ∈ R := hgood.2.2.1
  have hπh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π := hgood.2.2.2.1
  have hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)) := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_comap_monomialChartInclusion R _ c n Q hQ
  haveI : IsNoetherianRing (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n))) :=
    IsLocalization.isNoetherianRing (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)).primeCompl _ inferInstance
  have hl := hgood.2.2.2.2.2 (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)) hP
  refine hl.2.elim fun d hd => hd.elim fun y hy' => hy'.elim fun S hS => ?_
  have hyh := hS.1
  have hy := hS.2.1
  have hπS := hS.2.2.1 hπR
  refine hS.2.2.2.elim fun σ hσ => ?_
  have hincl : ∀ (x : R) (hx : x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s),
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n x = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n hx * _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n ⟨_, hg⟩ := by
    intro x hx
    apply Subtype.ext
    show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * AddMonoidAlgebra.single n c
    rw [mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n), _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hc, mul_one]
  have hcard : S.card = s := by
    have h1 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_card R π hπR _ y S hy hπS
    have h2 := hb _ hP
    by_contra hne
    have hlt : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)) < s := by omega
    refine (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_mem_gradedCentre_notMem R π s _ hlt).elim fun x hx => hx.2 ?_
    show _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n x ∈ Q
    rw [hincl x hx.1]
    exact Q.mul_mem_left _ hgQ
  refine (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_parameters_mem_gradedCentre R hR π hπR s _ y S hyh hy hπS hcard).elim fun y' hy'' => ?_
  have hy'h := hy''.1
  have hy'R := hy''.2.1
  have hπS' := hy''.2.2.1
  have hy'Z := hy''.2.2.2.1
  have hy'y := hy''.2.2.2.2
  have hJ : (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s).map (algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)))) =
      Ideal.span ((fun j => algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n))) (y' j)) ''
        (S : Set (Fin d))) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_le_span_parameters R hR π hπR hπh s _ hP y' S hy'h hy'R hπS' hcard x hx
    · rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact Ideal.mem_map_of_mem _ (hy'Z j hj)
  have hgS : algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n))) ⟨_, hg⟩ ∈
      Ideal.span ((fun j => algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n))) (y' j)) ''
        (S : Set (Fin d))) := hJ ▸ Ideal.mem_map_of_mem _ hgZ
  refine (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_parameter_quotient_notMem R _ n hc hg Q y' S hy'Z hgS).elim fun j0 hj0 => ?_
  refine (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_equiv_mem_iff_lt_card S).elim fun ε hε => ?_
  have hε' : ∀ j, ε j ∈ S ↔ j.val < s := fun j => hcard ▸ hε j
  have hi0 : (ε.symm j0).val < s := (hε' _).1 (by rw [Equiv.apply_symm_apply]; exact hj0.1)
  have hZ' : ∀ j : Fin d, j.val < s → y' (ε j) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s := fun j hj => hy'Z _ ((hε' j).2 hj)
  have hi0Q : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R _ c n (hZ' (ε.symm j0) hi0) ∉ Q := by
    have key : ∀ m (hm : y' m ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s), m = j0 → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R _ c n hm ∉ Q := by
      rintro m hm rfl; exact hj0.2 hm
    exact key _ _ (ε.apply_symm_apply j0)
  refine (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_regularParameters_monomialChart_of_mem hcc R _ n hc hg hgZ Q hgQ y' (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)))
    hy'R.1 hy'R.2 S hJ s hcard ε hε' (ε.symm j0) hi0 hZ' hi0Q).elim fun p hp => hp.elim fun v hv => ?_
  refine hv.elim fun ι hι => ?_
  have hne : ∀ (i : {i : Fin (t + 1) // ∀ h : Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i ∈
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n, (⟨Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i, h⟩ :
        _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) ∈ Q}) (hi : i.1 ≠ Fin.last t),
      ¬ (ε.symm (σ ⟨i.1.castPred hi, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_mem R _ c n Q e _ i hi⟩)).val < s := by
    intro i hi h
    have := (hε' _).2 h
    rw [Equiv.apply_symm_apply] at this
    exact hσ.2.2 _ this
  have hval : ∀ (i : {i : Fin (t + 1) // ∀ h : Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i ∈
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n, (⟨Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i, h⟩ :
        _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) ∈ Q}) (hi : i.1 ≠ Fin.last t),
      (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R _ c n hg y' ε s (ε.symm j0) hZ' (ε.symm (σ ⟨i.1.castPred hi, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_mem R _ c n Q e _ i hi⟩)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i.1 := by
    intro i hi
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters_of_not_lt R _ c n hg y' ε s (ε.symm j0) hi0 hZ' _ (hne i hi), Equiv.apply_symm_apply,
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_eq e _ i.1 hi]
    show ((y' (σ _) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _
    rw [hy'y _ (hσ.2.2 _), hσ.2.1]
  have hlast : ∀ (i : {i : Fin (t + 1) // ∀ h : Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i ∈
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n, (⟨Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i, h⟩ :
        _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) ∈ Q}) (hi : i.1 = Fin.last t),
      (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R _ c n hg y' ε s (ε.symm j0) hZ' (ε.symm j0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i.1 := by
    intro i hi
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters_self, hi, Fin.snoc_last]
    rfl
  have hmemQ : ∀ (i : {i : Fin (t + 1) // ∀ h : Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i ∈
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n, (⟨Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i, h⟩ :
        _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) ∈ Q}) (j : Fin d),
      (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R _ c n hg y' ε s (ε.symm j0) hZ' j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i.1 →
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R _ c n hg y' ε s (ε.symm j0) hZ' j ∈ Q := by
    intro i j hj
    have hmem : Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e (AddMonoidAlgebra.single n c) i.1 ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n := by
      rw [← hj]; exact (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R _ c n hg y' ε s (ε.symm j0) hZ' j).2
    convert i.2 hmem using 1
    exact Subtype.ext hj
  have hSb : (Finset.univ.filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R _ c n hg y' ε s (ε.symm j0) hZ' j ∈ Q ∧ j.val < s ∧
      j ≠ ε.symm j0)).card ≤ s - 1 := by
    refine le_trans (Finset.card_le_card ?_) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.card_filter_lt_erase_le s (ε.symm j0) hi0)
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    exact Finset.mem_erase.2 ⟨hj'.2.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'.2.1⟩⟩
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime.mono hSb (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isGoodAtPrime_of_parameters (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) hC Q hQ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R _ c n hg y' ε s (ε.symm j0) hZ')
    (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_monomialChartParameters R _ c n hg y' ε s (ε.symm j0) hZ' hy'h)
    (Finset.univ.filter (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R _ c n hg y' ε s (ε.symm j0) hZ' j ∈ Q)) v hι.1 ι
    (fun a ha b hb hab => hι.2.1 (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab)
    (fun j hj => hι.2.2 j (Finset.mem_filter.1 hj).2) π' _
    (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.1⟩)
    (fun hπ'' => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.span_prod_monomialChartParameters R _ n hc hg Q y' S s hcard ε hε' (ε.symm j0) hi0 hZ' hi0Q π hπR hπS' π' hπ'' hπ'e)
    (Fin.snoc e (AddMonoidAlgebra.single n c))
    (fun i => if h : i.1 = Fin.last t then ε.symm j0 else ε.symm (σ ⟨i.1.castPred h, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_mem R _ c n Q e _ i h⟩))
    ?_ ?_ ?_ ?_)
  · intro i i' hii
    by_cases h : i.1 = Fin.last t <;> by_cases h' : i'.1 = Fin.last t
    · exact Subtype.ext (h.trans h'.symm)
    · simp only [dif_pos h, dif_neg h'] at hii
      exact absurd (hii ▸ hi0) (hne i' h')
    · simp only [dif_neg h, dif_pos h'] at hii
      exact absurd (hii.symm ▸ hi0) (hne i h)
    · simp only [dif_neg h, dif_neg h'] at hii
      have h1 := congrArg Subtype.val (hσ.1 (ε.symm.injective hii))
      exact Subtype.ext (by
        rw [← Fin.castSucc_castPred i.1 h, ← Fin.castSucc_castPred i'.1 h']
        exact congrArg Fin.castSucc h1)
  · intro i
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_cases h : i.1 = Fin.last t
    · rw [dif_pos h]; exact hmemQ i _ (hlast i h)
    · rw [dif_neg h]; exact hmemQ i _ (hval i h)
  · intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    by_cases h : i.1 = Fin.last t
    · rw [dif_pos h] at hi'; exact hi'.2.2 rfl
    · rw [dif_neg h] at hi'; exact hne i h hi'.2.1
  · intro i
    by_cases h : i.1 = Fin.last t
    · rw [dif_pos h]; exact hlast i h
    · rw [dif_neg h]; exact hval i h

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodPrimeInCentre
