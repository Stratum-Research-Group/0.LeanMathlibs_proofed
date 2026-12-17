import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.CrossingCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.HomogeneousCentreIdeals
import Desingularization.PrimeSpanHeight.CoordinateImageSpan
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.RegularFlatMaps
open IsLocalRing

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.RegularFlatMaps.range_finAppend {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) :
    Set.range (Fin.append u v) = Set.range u ∪ Set.range v := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · left; exact ⟨j, (Fin.append_left u v j).symm⟩
    · right; exact ⟨j, (Fin.append_right u v j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n j, Fin.append_left u v j⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right u v j⟩

end

section

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_map_regularFlat : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentreCommutesWithRegularFlatMaps.{u} := by
  classical
  intro k _ K K' _ _ _ _ r R R'' ψ π π'' hπ hπ'' hψπ hh'' hR'' hN'' t e₀ near s hgood hloc P _ hPh hnear
  haveI := hN''
  have hRg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hgood.1
  haveI hRN : IsNoetherianRing R := hgood.2.1
  have hh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π := hgood.2.2.2.1
  have hl := hloc P hPh hnear
  have hgp := hgood.2.2.2.2.2 (P.comap ψ) hl.1
  set φ := Localization.localRingHom (P.comap ψ) P ψ rfl with hφ
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.map_gradedCentre_localization R'' hR'' π'' hπ'' hh'' s P.primeCompl]
  have hcomm : (algebraMap R'' (Localization.AtPrime P)).comp ψ =
      φ.comp (algebraMap R (Localization.AtPrime (P.comap ψ))) := by
    ext x; exact (Localization.localRingHom_to_map (P.comap ψ) P ψ rfl x).symm
  rw [Ideal.map_map, hcomm, ← Ideal.map_map, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.map_gradedCentre_localization R hRg π hπ hh s (P.comap ψ).primeCompl]
  refine hgp.2.elim fun d hd => hd.elim fun y hy => hy.elim fun S hS => ?_
  refine hl.2.2.elim fun e he => he.elim fun w hw => ?_
  let y' : Fin d → Localization.AtPrime (P.comap ψ) :=
    fun j => algebraMap R (Localization.AtPrime (P.comap ψ)) (y j)
  let z' : Fin d → Localization.AtPrime P := fun j => φ (y' j)
  let Z : Fin (d + e) → Localization.AtPrime P :=
    Fin.append z' (fun i => algebraMap R'' (Localization.AtPrime P) (w i))
  have hspanA : Ideal.span (Set.range y') = maximalIdeal (Localization.AtPrime (P.comap ψ)) := hS.2.1.1
  have hdimA : ringKrullDim (Localization.AtPrime (P.comap ψ)) = d := hS.2.1.2
  have hEA : (Ideal.span {(⟨π, hπ⟩ : R)}).map (algebraMap R (Localization.AtPrime (P.comap ψ))) =
      Ideal.span {∏ j ∈ S, y' j} := by
    rw [Ideal.map_span, Set.image_singleton, hS.2.2.1 hπ, map_prod]
  have hEB : (Ideal.span {(⟨π'', hπ''⟩ : R'')}).map (algebraMap R'' (Localization.AtPrime P)) =
      Ideal.span {∏ j ∈ S, z' j} := by
    rw [Ideal.map_span, Set.image_singleton, ← hψπ,
      show algebraMap R'' (Localization.AtPrime P) (ψ ⟨π, hπ⟩) =
        φ (algebraMap R (Localization.AtPrime (P.comap ψ)) ⟨π, hπ⟩) from
        (Localization.localRingHom_to_map (P.comap ψ) P ψ rfl _).symm]
    have h1 : Ideal.span {φ (algebraMap R (Localization.AtPrime (P.comap ψ)) ⟨π, hπ⟩)} =
        (Ideal.span {algebraMap R (Localization.AtPrime (P.comap ψ)) ⟨π, hπ⟩}).map φ := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [h1, hS.2.2.1 hπ, Ideal.map_span, Set.image_singleton, map_prod, map_prod]
  have hspanB : Ideal.span (Set.range Z) = maximalIdeal (Localization.AtPrime P) := by
    rw [← hw.1, show Set.range Z = _ from _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.RegularFlatMaps.range_finAppend _ _, Ideal.span_union, Ideal.span_union]
    congr 1
    show Ideal.span (Set.range z') = Ideal.map φ (maximalIdeal (Localization.AtPrime (P.comap ψ)))
    rw [← hspanA, Ideal.map_span, ← Set.range_comp]
    rfl
  have hdimB : ringKrullDim (Localization.AtPrime P) = (d + e : ℕ) := by
    rw [hw.2, hdimA]
    push_cast
    rfl
  have hZc : ∀ j, Z (Fin.castAdd e j) = z' j := fun j => Fin.append_left _ _ j
  have himg : ∀ T : Finset (Fin d), z' '' (T : Set (Fin d)) = Z '' ((T.image (Fin.castAdd e) : Finset _) : Set _) := by
    intro T
    rw [Finset.coe_image, Set.image_image]
    simp only [hZc]
  have P1A : ∀ T : Finset (Fin d), T ⊆ S → (Ideal.span (y' '' (T : Set (Fin d)))).IsPrime :=
    fun T _ => _root_.Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hspanA hdimA T
  have P2A : ∀ T : Finset (Fin d), T ⊆ S → ∀ j ∈ S, j ∉ T → y' j ∉ Ideal.span (y' '' (T : Set (Fin d))) :=
    fun T _ j _ hj => _root_.Desingularization.NormalCrossings.CoordinateIdeals.apply_notMem_span_image_of_notMem hspanA hdimA T j hj
  have P1B : ∀ T : Finset (Fin d), T ⊆ S → (Ideal.span (z' '' (T : Set (Fin d)))).IsPrime := by
    intro T _
    rw [himg T]
    exact _root_.Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hspanB hdimB _
  have P2B : ∀ T : Finset (Fin d), T ⊆ S → ∀ j ∈ S, j ∉ T → z' j ∉ Ideal.span (z' '' (T : Set (Fin d))) := by
    intro T _ j _ hj
    rw [himg T, ← hZc j]
    refine _root_.Desingularization.NormalCrossings.CoordinateIdeals.apply_notMem_span_image_of_notMem hspanB hdimB _ _ ?_
    rw [Finset.mem_image]
    rintro ⟨i, hi, hij⟩
    exact hj (Fin.castAdd_injective d e hij ▸ hi)
  have hA := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.crossingCentre_span_prod y' S P1A P2A s
  have hB := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.crossingCentre_span_prod z' S P1B P2B s
  have hF := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.map_finset_inf_of_flat φ hl.2.1 (S.powerset.filter (fun T => s ≤ T.card))
    (fun T => Ideal.span (y' '' (T : Set (Fin d))))
  have hC : (S.powerset.filter (fun T => s ≤ T.card)).inf (fun T => Ideal.span (z' '' (T : Set (Fin d)))) =
      (S.powerset.filter (fun T => s ≤ T.card)).inf (fun T => (Ideal.span (y' '' (T : Set (Fin d)))).map φ) :=
    Finset.inf_congr rfl fun T _ => by rw [Ideal.map_span, Set.image_image]
  exact (congrArg (fun I => _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.crossingCentre I s) hEB).trans (hB.trans (hC.trans (hF.symm.trans
    (congrArg (Ideal.map φ) (hA.symm.trans (congrArg (fun I => _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.crossingCentre I s) hEA.symm))))))

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.RegularFlatMaps
