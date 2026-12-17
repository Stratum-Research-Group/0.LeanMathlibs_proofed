import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartLocalization.LocalizationAtPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodAtPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.UnitMultipleParameters
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodPrimeOffCentre
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_comap_monomialChartInclusion (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal _ Q) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) := by
  intro f hf m h
  exact hQ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n f) hf m (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R Z c n h)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_notMem_of_ne_last (C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Q : Ideal C) {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (hgC : g ∈ C) (hgQ : (⟨g, hgC⟩ : C) ∉ Q)
    (i : {i : Fin (t + 1) // ∀ h : Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e g i ∈ C,
      (⟨Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e g i, h⟩ : C) ∈ Q}) :
    i.1 ≠ Fin.last t := by
  intro hi
  have h1 : Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e g i.1 = g := by rw [hi, Fin.snoc_last]
  exact hgQ (by convert i.2 (by rw [h1]; exact hgC) using 1; exact Subtype.ext h1.symm)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_eq {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (i : Fin (t + 1)) (hi : i ≠ Fin.last t) :
    Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e g i = e (i.castPred hi) := by
  conv_lhs => rw [← Fin.castSucc_castPred i hi]
  rw [Fin.snoc_castSucc]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isGoodAtPrime_monomialChart_of_notMem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : ℕ)
    (hgood : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R π e) (Z : Ideal R)
    (hZle : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P → Z ≤ P) {c : K}
    (n : Fin r → ℤ) (hc : c ≠ 0) (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal _ Q) (hgQ : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ ∉ Q)
    (π' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hπ'e : π' * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ s = π)
    (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [IsNoetherianRing (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)] :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) π' (Fin.snoc e (AddMonoidAlgebra.single n c)) Q (s - 1) := by
  classical
  have hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_comap_monomialChartInclusion R Z c n Q hQ
  have hπR : π ∈ R := hgood.2.2.1
  have hl := hgood.2.2.2.2.2 (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) hP
  refine hl.2.elim fun d hd => hd.elim fun y hy' => hy'.elim fun S hS => ?_
  have hyh := hS.1
  have hy := hS.2.1
  have hπS := hS.2.2.1 hπR
  refine hS.2.2.2.elim fun σ hσ => ?_
  have hcard : S.card ≤ s - 1 := by
    have h1 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) = S.card := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_card R π hπR _ y S hy hπS
    by_contra hlt
    have hsS : s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) := by rw [h1]; omega
    exact hgQ (hZle _ hP hsS hgZ)
  have hA := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.localization_monomialChart_equiv_of_notMem R Z n hc hg hgZ Q hgQ
  refine hA.elim fun eq heq => ?_
  have hvQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n (y j)) := by
    have h := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.regularParameters_ringEquiv eq (fun j => algebraMap R (Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))) (y j)) hy.1 hy.2
    simp_rw [heq] at h
    exact h
  have hgC : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R Z c n hg
  have hπ'C : ∀ hπ'' : π' ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n,
      Ideal.span {algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) ⟨π', hπ''⟩} =
      Ideal.span {algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (∏ j ∈ S, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n (y j))} := by
    intro hπ''
    have hu : IsUnit (algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ ^ s)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ Q _).2 (fun h => hgQ (Ideal.IsPrime.mem_of_pow_mem ‹_› s h))
    have h1 : (⟨π', hπ''⟩ : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) * _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ ^ s = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨π, hπR⟩ :=
      Subtype.ext hπ'e
    have h2 := congrArg (Ideal.map (eq : Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) →+* Localization.AtPrime Q)) hπS
    simp only [Ideal.map_span, Set.image_singleton, RingHom.coe_coe, heq, map_prod] at h2
    rw [← Ideal.span_singleton_mul_right_unit hu, ← map_mul, h1, h2, map_prod]
  have hne := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_notMem_of_ne_last (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) Q e _ hgC hgQ
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime.mono hcard (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isGoodAtPrime_of_parameters (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) hC Q hQ (fun j => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n (y j)) hyh Finset.univ _ hvQ id (Set.injOn_id _)
    (fun _ _ => rfl) π' S (Finset.subset_univ _) hπ'C _
    (fun i => σ ⟨(i.1).castPred (hne i), fun h' => ?_⟩)
    ?_ (fun _ => Finset.mem_univ _) (fun i => hσ.2.2 _) (fun i => ?_))
  · have hi := i.2 (by rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_eq e _ i.1 (hne i)]; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R Z c n h')
    rw [Ideal.mem_comap]
    convert hi using 1
    apply Subtype.ext
    exact (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_eq e (AddMonoidAlgebra.single n c) i.1 (hne i)).symm
  · intro i i' h
    have h1 := congrArg Subtype.val (hσ.1 h)
    exact Subtype.ext (by
      rw [← Fin.castSucc_castPred i.1 (hne i), ← Fin.castSucc_castPred i'.1 (hne i')]
      exact congrArg Fin.castSucc h1)
  · show ((y (σ _) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _
    rw [hσ.2.1]
    exact (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_eq e (AddMonoidAlgebra.single n c) i.1 (hne i)).symm

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodPrimeOffCentre
