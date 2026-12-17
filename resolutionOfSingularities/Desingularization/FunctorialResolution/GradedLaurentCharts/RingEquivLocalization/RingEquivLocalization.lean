import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.RingEquivLocalization
universe u

section

variable {C R : Type u} [CommRing C] [CommRing R] (e : C ≃+* R) (Q : Ideal C) [Q.IsPrime] (P : Ideal R)
  [P.IsPrime] (hPQ : ∀ x, x ∈ Q ↔ e x ∈ P)

include hPQ in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.primeCompl_map_eq : Q.primeCompl.map e.toMonoidHom = P.primeCompl := by
  ext y
  constructor
  · intro hy
    refine hy.elim fun x hx => ?_
    rw [← hx.2]
    exact fun h => hx.1 ((hPQ x).2 h)
  · intro hy
    refine ⟨e.symm y, fun h => hy ?_, by simp⟩
    have := (hPQ _).1 h
    simpa using this

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv : Localization.AtPrime Q ≃+* Localization.AtPrime P :=
  IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) (Localization.AtPrime P) e
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.primeCompl_map_eq e Q P hPQ)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv_algebraMap (x : C) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv e Q P hPQ (algebraMap C _ x) = algebraMap R _ (e x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv_symm_algebraMap (z : R) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv e Q P hPQ).symm (algebraMap R _ z) = algebraMap C (Localization.AtPrime Q) (e.symm z) := by
  rw [RingEquiv.symm_apply_eq, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv_algebraMap, RingEquiv.apply_symm_apply]

include hPQ in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.isRegularLocalRing_transport (h : IsRegularLocalRing (Localization.AtPrime P)) :
    IsRegularLocalRing (Localization.AtPrime Q) :=
  IsRegularLocalRing.of_ringEquiv (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv e Q P hPQ).symm

include hPQ in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.regularParameters_transport {d : ℕ} (y : Fin d → R) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q (fun j => e.symm (y j)) := by
  refine ⟨?_, ?_⟩
  · have h2 : Ideal.map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv e Q P hPQ).symm
        (Ideal.span (Set.range fun j => algebraMap R (Localization.AtPrime P) (y j))) =
        Ideal.span (Set.range fun j => algebraMap C (Localization.AtPrime Q) (e.symm (y j))) := by
      rw [Ideal.map_span, ← Set.range_comp]
      congr 1
      ext a
      simp only [Set.mem_range, Function.comp_apply, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv_symm_algebraMap]
    rw [← h2, h.1]
    ext a
    rw [Ideal.map_symm, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  · rw [← h.2]
    exact ringKrullDim_eq_of_ringEquiv (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv e Q P hPQ)

include hPQ in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.map_comap_span_eq (J : Ideal R) (z : R)
    (h : J.map (algebraMap R (Localization.AtPrime P)) = Ideal.span {algebraMap R _ z}) :
    (J.comap e).map (algebraMap C (Localization.AtPrime Q)) = Ideal.span {algebraMap C _ (e.symm z)} := by
  have hh : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv e Q P hPQ).symm : Localization.AtPrime P →+* Localization.AtPrime Q).comp
      (algebraMap R _) = (algebraMap C _).comp (e.symm : R →+* C) := by
    ext z
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv_symm_algebraMap e Q P hPQ z
  have h1 : J.comap e = J.map (e.symm : R →+* C) := by
    rw [← Ideal.map_symm]; rfl
  rw [h1, Ideal.map_map, ← hh, ← Ideal.map_map, h, Ideal.map_span, Set.image_singleton]
  congr 1
  rw [Set.singleton_eq_singleton_iff]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.localizationEquiv_symm_algebraMap e Q P hPQ z

include hPQ in
theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.comap_le_iff (J : Ideal R) : J.comap e ≤ Q ↔ J ≤ P := by
  constructor
  · intro h f hf
    have h1 : e.symm f ∈ J.comap e := by
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]; exact hf
    have := (hPQ _).1 (h h1)
    rwa [RingEquiv.apply_symm_apply] at this
  · intro h x hx
    exact (hPQ x).2 (h hx)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.RingEquivLocalization.RingEquivLocalization
