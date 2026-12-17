import Mathlib
import Desingularization.Statements
import Together.Embedded.PLeaves
import Together.Embedded.PLeaves.IdealAt

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

theorem spread_exists_away_map_eq_span {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime]
    (Ap : Type u) [CommRing Ap] [Algebra A Ap] [IsLocalization.AtPrime Ap p]
    (I : Ideal A) (hI : I.FG) (h : A)
    (hIh : I.map (algebraMap A Ap) = Ideal.span {algebraMap A Ap h}) :
    ∃ t ∉ p, ∀ (At : Type u) [CommRing At] [Algebra A At] [IsLocalization.Away t At],
      I.map (algebraMap A At) = Ideal.span {algebraMap A At h} := by
  obtain ⟨G, rfl⟩ := hI
  have hmem : algebraMap A Ap h ∈ (Ideal.span (G : Set A)).map (algebraMap A Ap) := by
    rw [hIh]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨s₁, hs₁p, hs₁⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := p.primeCompl) (S := Ap) _ h).mp hmem
  have hg : ∀ g ∈ G, ∃ s ∈ p.primeCompl, s * g ∈ Ideal.span {h} := by
    intro g hg
    have hg' : algebraMap A Ap g ∈ (Ideal.span {h}).map (algebraMap A Ap) := by
      rw [Ideal.map_span, Set.image_singleton, ← hIh]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff (M := p.primeCompl) (S := Ap) _ g).mp hg'
  choose! s hsp hs using hg
  refine ⟨s₁ * ∏ g ∈ G, s g, ?_, ?_⟩
  · have ht : s₁ * ∏ g ∈ G, s g ∈ p.primeCompl :=
      p.primeCompl.mul_mem hs₁p (p.primeCompl.prod_mem fun g hg => hsp g hg)
    exact ht
  · intro At _ _ _
    have ht : IsUnit (algebraMap A At (s₁ * ∏ g ∈ G, s g)) := IsLocalization.Away.algebraMap_isUnit _
    have hunit : ∀ a, a ∣ s₁ * ∏ g ∈ G, s g → IsUnit (algebraMap A At a) :=
      fun a ha => isUnit_of_dvd_unit (map_dvd _ ha) ht
    apply le_antisymm
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have hu := hunit (s g) (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem s hg) _)
      rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul, ← Set.image_singleton,
        ← Ideal.map_span]
      exact Ideal.mem_map_of_mem _ (hs g hg)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hu := hunit s₁ (dvd_mul_right _ _)
      rw [SetLike.mem_coe, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
      exact Ideal.mem_map_of_mem _ hs₁

theorem stalkGeneratorSpreads : StalkGeneratorSpreads.{u} := by
  intro Y _ K U y hy h hgen
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  let _ := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.1)
  have hloc := U.2.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨t, htp, ht⟩ := spread_exists_away_map_eq_span (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
    (Y.presheaf.stalk y) (K.ideal U) (IsNoetherian.noetherian _) h
    (by rw [idealAt_eq_map_germ K U y hy] at hgen; exact hgen)
  have hyt : y ∈ Y.basicOpen t := by
    rw [Scheme.mem_basicOpen _ _ _ hy]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ _ t).mpr htp
  refine ⟨t, hyt, ?_⟩
  let _ : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen t) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op).hom.toAlgebra
  have hAway : IsLocalization.Away t Γ(Y, Y.basicOpen t) := U.2.isLocalization_basicOpen t
  rw [← K.map_ideal_basicOpen]
  exact ht _

end Together.Embedded
