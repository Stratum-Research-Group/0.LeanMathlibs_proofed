import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.BranchCountOne
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.divisorBranchCount_eq_card (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (h : π ∈ R) (P : Ideal R)
    [P.IsPrime] {d : ℕ} (y : Fin d → R) (S : Finset (Fin d)) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y)
    (hπ : Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, h⟩} =
      Ideal.span {algebraMap R (Localization.AtPrime P) (∏ j ∈ S, y j)}) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P = S.card := by
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount
  rw [dif_pos h, hπ]
  exact _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.minimalPrimeCount_sncIdeal (Localization.AtPrime P) d (fun j => algebraMap R (Localization.AtPrime P) (y j)) S _
    hy.1 hy.2 (by rw [map_prod])

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.mem_of_eq (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (P : Ideal R) {x x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x = x')
    (h : ∀ h : x ∈ R, (⟨x, h⟩ : R) ∈ P) : ∀ h : x' ∈ R, (⟨x', h⟩ : R) ∈ P := by
  subst hx
  exact h

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.span_range_update_eq {A : Type u} [CommRing A] {d : ℕ} (f : Fin d → A) (j : Fin d) (a : A)
    (h : Ideal.span {a} = Ideal.span {f j}) :
    Ideal.span (Set.range (Function.update f j a)) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self]
      have : a ∈ Ideal.span {f l} := h ▸ Ideal.mem_span_singleton_self a
      have hf : f l ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨l, rfl⟩
      exact (Ideal.span_singleton_le_iff_mem _).2 hf this
    · rw [Function.update_of_ne hl]
      exact Ideal.subset_span ⟨l, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = j
    · subst hl
      have : f l ∈ Ideal.span {a} := h.symm ▸ Ideal.mem_span_singleton_self (f l)
      have ha : a ∈ Ideal.span (Set.range (Function.update f l a)) :=
        Ideal.subset_span ⟨l, Function.update_self l a f⟩
      exact (Ideal.span_singleton_le_iff_mem _).2 ha this
    · have hf : f l ∈ Ideal.span (Set.range (Function.update f j a)) :=
        Ideal.subset_span ⟨l, Function.update_of_ne hl a f⟩
      exact hf

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.snoc_apply_of_ne_last {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (i : Fin (t + 1)) (hl : i ≠ Fin.last t) :
    (Fin.snoc e π : Fin (t + 1) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i = e (i.castPred hl) := by
  conv_lhs => rw [← Fin.castSucc_castPred i hl]
  exact Fin.snoc_castSucc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (p := e) (x := π) _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.exists_injective_snoc_of_eq (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (P : Ideal R) {t d : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (y : Fin d → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (σ : {i : Fin t // ∀ h : e i ∈ R, (⟨e i, h⟩ : R) ∈ P} → Fin d)
    (hσ : Function.Injective σ) (hσe : ∀ i, y (σ i) = e i.1) (j : Fin d) (hj : ∀ i, σ i ≠ j) (hyj : y j = π) :
    ∃ σ' : {i : Fin (t + 1) // ∀ h : (Fin.snoc e π : Fin (t + 1) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i ∈ R, (⟨_, h⟩ : R) ∈ P} → Fin d,
      Function.Injective σ' ∧ ∀ i, y (σ' i) = (Fin.snoc e π : Fin (t + 1) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i.1 := by
  classical
  have hold : ∀ i : {i : Fin (t + 1) // ∀ h : (Fin.snoc e π : Fin (t + 1) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i ∈ R, (⟨_, h⟩ : R) ∈ P},
      ∀ hl : i.1 ≠ Fin.last t, ∀ h : e (i.1.castPred hl) ∈ R, (⟨_, h⟩ : R) ∈ P := fun i hl =>
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.mem_of_eq R P (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.snoc_apply_of_ne_last e π i.1 hl) i.2
  refine ⟨fun i => if hl : i.1 = Fin.last t then j else σ ⟨i.1.castPred hl, hold i hl⟩, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.1 = Fin.last t
    · by_cases hb : b.1 = Fin.last t
      · exact Subtype.ext (ha.trans hb.symm)
      · simp only [dif_pos ha, dif_neg hb] at hab
        exact absurd hab.symm (hj _)
    · by_cases hb : b.1 = Fin.last t
      · simp only [dif_neg ha, dif_pos hb] at hab
        exact absurd hab (hj _)
      · simp only [dif_neg ha, dif_neg hb] at hab
        have h2 := congrArg Subtype.val (hσ hab)
        exact Subtype.ext (by simpa using congrArg Fin.castSucc h2)
  · intro i
    by_cases hl : i.1 = Fin.last t
    · dsimp only
      rw [dif_pos hl, hyj, hl, Fin.snoc_last]
    · dsimp only
      rw [dif_neg hl, hσe, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.snoc_apply_of_ne_last e π i.1 hl]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.exists_injective_snoc_of_notMem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (P : Ideal R) {t d : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (hπ : π ∈ R) (hπP : (⟨π, hπ⟩ : R) ∉ P)
    (y : Fin d → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (σ : {i : Fin t // ∀ h : e i ∈ R, (⟨e i, h⟩ : R) ∈ P} → Fin d)
    (hσ : Function.Injective σ) (hσe : ∀ i, y (σ i) = e i.1) :
    ∃ σ' : {i : Fin (t + 1) // ∀ h : (Fin.snoc e π : Fin (t + 1) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i ∈ R, (⟨_, h⟩ : R) ∈ P} → Fin d,
      Function.Injective σ' ∧ ∀ i, y (σ' i) = (Fin.snoc e π : Fin (t + 1) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i.1 := by
  have hnl : ∀ i : {i : Fin (t + 1) // ∀ h : (Fin.snoc e π : Fin (t + 1) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i ∈ R, (⟨_, h⟩ : R) ∈ P},
      i.1 ≠ Fin.last t := by
    intro i hl
    apply hπP
    exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.mem_of_eq R P (x := (Fin.snoc e π : Fin (t + 1) → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) i.1) (by rw [hl, Fin.snoc_last]) i.2 hπ
  refine ⟨fun i => σ ⟨i.1.castPred (hnl i), _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.mem_of_eq R P (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.snoc_apply_of_ne_last e π i.1 (hnl i)) i.2⟩, ?_, ?_⟩
  · intro a b hab
    have h2 := congrArg Subtype.val (hσ hab)
    exact Subtype.ext (by simpa using congrArg Fin.castSucc h2)
  · intro i
    simp only [hσe, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.snoc_apply_of_ne_last e π i.1 (hnl i)]

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.sncChart_of_branchCount_one : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.SncChartOfBranchCountOne.{u} := by
  intro k _ K _ _ r R π t e hgood hb
  have hR := hgood.1
  have hN := hgood.2.1
  have hπ := hgood.2.2.1
  have hπh := hgood.2.2.2.1
  have he := hgood.2.2.2.2.1
  have hPall := hgood.2.2.2.2.2
  haveI := hN
  refine ⟨hR, hN, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      exact ⟨hπ, hπh⟩
    · rw [Fin.snoc_castSucc]
      exact he i
  intro P _ hPh
  obtain ⟨hreg, d, y, S, hyh, hy, hspan, σ, hσ, hσe, hσS⟩ := hPall P hPh
  have hsp := hspan hπ
  have hcard : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P = S.card := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.divisorBranchCount_eq_card R π hπ P y S hy hsp
  have hS1 : S.card ≤ 1 := hcard ▸ hb P hPh
  refine ⟨hreg, ?_⟩
  by_cases hπP : (⟨π, hπ⟩ : R) ∈ P
  · have hSne : S.card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero.1 h0, Finset.prod_empty, map_one, Ideal.span_singleton_one] at hsp
      have hm : algebraMap R (Localization.AtPrime P) ⟨π, hπ⟩ ∈ maximalIdeal (Localization.AtPrime P) :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).2 hπP
      exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (hsp ▸ Ideal.span_le.2 (by
        rintro _ rfl; exact hm)))
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
    subst hj
    rw [Finset.prod_singleton] at hsp
    have hσj : ∀ i, σ i ≠ j := fun i h => hσS i (by rw [h]; exact Finset.mem_singleton_self j)
    obtain ⟨σ', hσ', hσ'e⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.exists_injective_snoc_of_eq R P e π (fun l => (Function.update y j ⟨π, hπ⟩ l : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) σ hσ
      (fun i => by simp only [Function.update_of_ne (hσj i)]; exact hσe i) j hσj
      (by simp only [Function.update_self])
    refine ⟨d, Function.update y j ⟨π, hπ⟩, ?_, ⟨?_, hy.2⟩, σ', hσ', hσ'e⟩
    · intro l
      by_cases hl : l = j
      · subst hl
        simp only [Function.update_self]
        exact hπh
      · simp only [Function.update_of_ne hl]
        exact hyh l
    · have hr : (fun l => algebraMap R (Localization.AtPrime P) (Function.update y j ⟨π, hπ⟩ l)) =
          Function.update (fun l => algebraMap R (Localization.AtPrime P) (y l)) j (algebraMap R _ ⟨π, hπ⟩) := by
        funext l
        by_cases hl : l = j
        · subst hl
          simp only [Function.update_self]
        · simp only [Function.update_of_ne hl]
      rw [hr, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.span_range_update_eq (fun l => algebraMap R (Localization.AtPrime P) (y l)) j _ hsp]
      exact hy.1
  · obtain ⟨σ', hσ', hσ'e⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.exists_injective_snoc_of_notMem R P e π hπ hπP (fun l => (y l : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) σ hσ hσe
    exact ⟨d, y, hyh, hy, σ', hσ', hσ'e⟩

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ExceptionalIndexing.BranchCountOne
