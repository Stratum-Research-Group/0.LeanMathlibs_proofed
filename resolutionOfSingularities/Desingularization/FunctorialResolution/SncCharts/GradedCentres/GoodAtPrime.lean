import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.UnitMultipleParameters
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodAtPrime
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime (C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (Q : Ideal C) [Q.IsPrime]
    (b : ℕ) : Prop :=
  ∃ (d : ℕ) (y : Fin d → C) (S : Finset (Fin d)), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q y ∧ S.card ≤ b ∧
    (∀ hπ : π ∈ C, Ideal.span {algebraMap C (Localization.AtPrime Q) ⟨π, hπ⟩} =
      Ideal.span {algebraMap C (Localization.AtPrime Q) (∏ j ∈ S, y j)}) ∧
    ∃ σ : {i : Fin t // ∀ h : e i ∈ C, (⟨e i, h⟩ : C) ∈ Q} → Fin d, Function.Injective σ ∧
      (∀ i, (y (σ i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = e i.1) ∧ ∀ i, σ i ∉ S

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime.mono {C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {t : ℕ} {e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {Q : Ideal C}
    [Q.IsPrime] {b b' : ℕ} (hb : b ≤ b') (h : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime C π e Q b) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime C π e Q b' := by
  obtain ⟨d, y, S, h1, h2, h3, h4⟩ := h
  exact ⟨d, y, S, h1, h2, h3.trans hb, h4⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isGoodAtPrime_of_parameters (C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra C) [IsNoetherianRing C] (Q : Ideal C) [Q.IsPrime]
    (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal C Q) {d : ℕ} (G : Fin d → C) (hG : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (G j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (M : Finset (Fin d))
    {p : ℕ} (v : Fin p → C) (hv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q v) (ι : Fin d → Fin p) (hι : Set.InjOn ι M)
    (hvι : ∀ j ∈ M, v (ι j) = G j) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (Sb : Finset (Fin d)) (hSb : Sb ⊆ M)
    (hπ : ∀ hπ : π ∈ C, Ideal.span {algebraMap C (Localization.AtPrime Q) ⟨π, hπ⟩} =
      Ideal.span {algebraMap C (Localization.AtPrime Q) (∏ j ∈ Sb, G j)})
    {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (τ : {i : Fin t // ∀ h : e i ∈ C, (⟨e i, h⟩ : C) ∈ Q} → Fin d)
    (hτ : Function.Injective τ) (hτM : ∀ i, τ i ∈ M) (hτS : ∀ i, τ i ∉ Sb)
    (hτe : ∀ i, (G (τ i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = e i.1) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime C π e Q Sb.card := by
  classical
  have hreg : IsRegularLocalRing (Localization.AtPrime Q) := _root_.Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.isRegularLocalRing_of_span_eq_maximalIdeal _ hv.1 hv.2
  let κ : Fin M.card ≃ M := M.equivFin.symm
  have hinj : Function.Injective (fun i => ι (κ i).1) := by
    intro i i' h
    exact κ.injective (Subtype.ext (hι (κ i).2 (κ i').2 h))
  have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_homogeneous_regularParameters_extending k K r C hC ‹_› Q hQ hreg M.card (fun i => G (κ i).1) (fun i => hG _)
    ⟨p, v, fun i => ι (κ i).1, hinj, hv, fun i => hvι _ (κ i).2⟩
  refine h.elim fun D hD => hD.elim fun Y hY => hY.elim fun σ hσ => ?_
  let ρ : M → Fin D := fun j => σ (κ.symm j)
  have hρ : Function.Injective ρ := fun a b hab => κ.symm.injective (hσ.1 hab)
  have hYρ : ∀ j, Y (ρ j) = G j.1 := by
    intro j
    have := hσ.2.2.1 (κ.symm j)
    simpa [ρ] using this
  refine ⟨D, Y, (Sb.subtype (· ∈ M)).image ρ, hσ.2.2.2, hσ.2.1, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le).trans ?_
    rw [Finset.card_subtype]
    exact Finset.card_filter_le _ _
  · intro hπC
    rw [hπ hπC, Finset.prod_image (fun a _ b _ hab => hρ hab)]
    congr 3
    simp_rw [hYρ]
    rw [Finset.prod_subtype_eq_prod_filter, Finset.filter_true_of_mem (fun j hj => hSb hj)]
  · refine ⟨fun i => ρ ⟨τ i, hτM i⟩, fun i i' h => hτ (congrArg Subtype.val (hρ h)), fun i => ?_, fun i hi => ?_⟩
    · rw [hYρ]; exact hτe i
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hi
      have := congrArg Subtype.val (hρ hxe)
      rw [Finset.mem_subtype] at hx
      exact hτS i (by rw [← show (x : Fin d) = τ i from this]; exact hx)

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodAtPrime
