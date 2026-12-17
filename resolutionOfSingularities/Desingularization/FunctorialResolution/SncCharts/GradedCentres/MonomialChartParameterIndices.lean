import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartProducts.QuotientProducts
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodPrimeOffCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialChartParameters
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ParameterReordering
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialChartParameterIndices
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_single (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
  have h := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_monomialInverse (r := r) c⁻¹ (-n)
  rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_neg, inv_inv] at h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_monomialChartParameters (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {d : ℕ} (y' : Fin d → R) (ε : Fin d ≃ Fin d) (s : ℕ)
    (i0 : Fin d) (hZ' : ∀ j : Fin d, j.val < s → y' (ε j) ∈ Z) (hy'h : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y' j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (j : Fin d) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters
  split_ifs
  · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_mul (hy'h _) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_monomialInverse c n)
  · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_single c n
  · exact hy'h _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters_self (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {d : ℕ} (y' : Fin d → R) (ε : Fin d ≃ Fin d) (s : ℕ)
    (i0 : Fin d) (hZ' : ∀ j : Fin d, j.val < s → y' (ε j) ∈ Z) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' i0 = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n ⟨_, hg⟩ := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters, dif_neg (fun h => h.2 rfl), if_pos rfl]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters_of_not_lt (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {d : ℕ} (y' : Fin d → R) (ε : Fin d ≃ Fin d) (s : ℕ)
    (i0 : Fin d) (hi0 : i0.val < s) (hZ' : ∀ j : Fin d, j.val < s → y' (ε j) ∈ Z) (j : Fin d) (hj : ¬ j.val < s) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters R Z c n hg y' ε s i0 hZ' j = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n (y' (ε j)) := by
  have hne : j ≠ i0 := fun h => hj (h ▸ hi0)
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartParameters, dif_neg (fun h => hj h.1), if_neg hne]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_mem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ) (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n))
    {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (i : {i : Fin (t + 1) // ∀ h : Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e g i ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n,
      (⟨Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) e g i, h⟩ : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) ∈ Q}) (hi : i.1 ≠ Fin.last t) :
    ∀ h' : e (i.1.castPred hi) ∈ R, (⟨_, h'⟩ : R) ∈ Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n) := by
  intro h'
  have hi' := i.2 (by rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_eq e g i.1 hi]; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R Z c n h')
  rw [Ideal.mem_comap]
  convert hi' using 1
  apply Subtype.ext
  exact (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.snoc_castPred_eq e g i.1 hi).symm

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.card_filter_lt_erase_le {d : ℕ} (s : ℕ) (i0 : Fin d) (hi0 : i0.val < s) :
    ((Finset.univ.filter (fun j : Fin d => j.val < s)).erase i0).card ≤ s - 1 := by
  have hm : i0 ∈ Finset.univ.filter (fun j : Fin d => j.val < s) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩
  rw [Finset.card_erase_of_mem hm]
  have : (Finset.univ.filter (fun j : Fin d => j.val < s)).card ≤ s := by
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun j : Fin d => j.val < s))
      (t := Finset.range s) (fun j : Fin d => j.val)
      (fun j hj => Finset.mem_range.2 (Finset.mem_filter.1 hj).2) (fun a _ b _ h => Fin.val_injective h)
    simpa using h
  omega

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialChartParameterIndices
