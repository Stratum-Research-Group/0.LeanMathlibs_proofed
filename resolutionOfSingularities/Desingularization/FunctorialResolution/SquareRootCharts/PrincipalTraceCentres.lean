import Desingularization.FunctorialResolution.SquareRootCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.TraceIdeals
namespace Desingularization.FunctorialResolution.SquareRootCharts.PrincipalTraceCentres
universe u

section

open scoped Pointwise

section

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

lemma _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_mem_eq_mul_unit_of_mem_span {S : Set R} {x : R} (hx : x ≠ 0) (hxS : x ∈ Ideal.span S)
    (hdiv : ∀ s ∈ S, x ∣ s) : ∃ s ∈ S, ∃ u : R, IsUnit u ∧ s = x * u := by
  by_contra hne
  push Not at hne
  have hle : Ideal.span S ≤ Ideal.span {x} * IsLocalRing.maximalIdeal R := by
    refine Ideal.span_le.mpr fun s hs => ?_
    obtain ⟨c, rfl⟩ := hdiv s hs
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hne _ hs c hu rfl
  obtain ⟨c, hc, hxc⟩ := Ideal.mem_span_singleton_mul.mp (hle hxS)
  have h1 : c = 1 := mul_left_cancel₀ hx (by rw [hxc, mul_one])
  rw [h1, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hc
  exact hc isUnit_one

lemma _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_eq_span_singleton_of_mul_eq_span_singleton {J₁ J₂ : Ideal R} {x : R} (hx : x ≠ 0) (h : J₁ * J₂ = Ideal.span {x}) :
    ∃ g : R, g ≠ 0 ∧ J₁ = Ideal.span {g} := by
  have hxS : x ∈ Ideal.span ((J₁ : Set R) * (J₂ : Set R)) := by
    show x ∈ Submodule.span R ((J₁ : Set R) * (J₂ : Set R))
    rw [← Submodule.mul_eq_span_mul_set, h]
    exact Ideal.mem_span_singleton_self x
  have hdiv : ∀ s ∈ (J₁ : Set R) * (J₂ : Set R), x ∣ s := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [← Ideal.mem_span_singleton, ← h]
    exact Ideal.mul_mem_mul ha hb
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, u, hu, hab⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_mem_eq_mul_unit_of_mem_span hx hxS hdiv
  beta_reduce at hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, mul_eq_zero] at hab
    exact hab.elim hx hu.ne_zero
  refine ⟨a, ha0, le_antisymm (fun a' ha' => ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))⟩
  obtain ⟨c, hc⟩ : x ∣ a' * b := by
    rw [← Ideal.mem_span_singleton, ← h]
    exact Ideal.mul_mem_mul ha' hb
  have key : a' * u = a * c := mul_left_cancel₀ hx (by linear_combination (-a') * hab + a * hc)
  exact Ideal.mem_span_singleton.mpr ((hu.dvd_mul_right).mp ⟨c, key⟩)

lemma _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_map_eq_span_singleton_of_traceIdeal_map {B : Type u} [CommRing B] [IsDomain B] [Algebra B R]
    (hinj : Function.Injective (algebraMap B R)) (J : Ideal B) {x : R} (hx : x ≠ 0)
    (h : (_root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal J).map (algebraMap B R) = Ideal.span {x}) :
    ∃ g : R, g ≠ 0 ∧ J.map (algebraMap B R) = Ideal.span {g} := by
  have h' := h
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal, Ideal.map_span] at h'
  have hxS : x ∈ Ideal.span (algebraMap B R '' _) := h' ▸ Ideal.mem_span_singleton_self x
  have hdiv : ∀ s ∈ algebraMap B R '' _, x ∣ s := fun s hs => by
    rw [← Ideal.mem_span_singleton, ← h']
    exact Ideal.subset_span hs
  obtain ⟨_, ⟨t, ⟨a, ha, y, hy, ht⟩, rfl⟩, u, hu, htu⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_mem_eq_mul_unit_of_mem_span hx hxS hdiv
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, map_eq_zero_iff _ (IsFractionRing.injective B (FractionRing B))] at ht
    rw [ht, map_zero, eq_comm, mul_eq_zero] at htu
    exact htu.elim hx hu.ne_zero
  refine ⟨algebraMap B R a, (map_ne_zero_iff _ hinj).mpr ha0, le_antisymm ?_
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ ha)))⟩
  rw [Ideal.map_le_iff_le_comap]
  intro b hb
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  obtain ⟨d, hd⟩ := hy b hb
  have hdJ : d ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal J := _root_.Desingularization.FunctorialResolution.SquareRootCharts.mem_traceIdeal_of hb y hy d (by rw [← hd, mul_comm])
  have hbt : b * t = a * d := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, map_mul, ht, ← hd]
    ring
  obtain ⟨e, he⟩ : x ∣ algebraMap B R d := by
    rw [← Ideal.mem_span_singleton, ← h]
    exact Ideal.mem_map_of_mem _ hdJ
  have key : algebraMap B R b * u = algebraMap B R a * e := by
    apply mul_left_cancel₀ hx
    have := congrArg (algebraMap B R) hbt
    rw [map_mul, map_mul, htu, he] at this
    linear_combination this
  exact (hu.dvd_mul_right).mp ⟨e, key⟩

end

lemma _root_.Desingularization.FunctorialResolution.SquareRootCharts.map_eq_span_singleton_of_traceProductCenter_map_eq {A B R : Type u} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [CommRing R] [IsDomain R]
    [IsLocalRing R] [Algebra B R] [Algebra A R] (hAR : algebraMap A R = (algebraMap B R).comp (algebraMap A B))
    (hinj : Function.Injective (algebraMap B R)) {r : ℕ} (IS : Ideal A) (ID : Fin r → Ideal A) (I : Ideal A)
    {x : R} (hx : x ≠ 0) (h : (_root_.Desingularization.FunctorialResolution.SquareRootCharts.traceProductCenter (B := B) IS ID I).map (algebraMap B R) = Ideal.span {x}) :
    ∀ J ∈ ({IS, I} ∪ Set.range ID : Set (Ideal A)),
      ∃ g : R, g ≠ 0 ∧ Ideal.map (algebraMap A R) J = Ideal.span {g} := by
  classical
  have hmap : ∀ J : Ideal A, J.map (algebraMap A R) = (J.map (algebraMap A B)).map (algebraMap B R) := by
    intro J
    rw [Ideal.map_map, hAR]
  intro J hJ
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hJ
  rw [hmap]
  rcases hJ with (rfl | rfl) | ⟨D, rfl⟩
  · refine _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_eq_span_singleton_of_mul_eq_span_singleton hx (J₂ := ((∏ D, _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal ((ID D).map (algebraMap A B))) *
      _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal (I.map (algebraMap A B)) : Ideal B).map (algebraMap B R)) ?_
    rw [← Ideal.map_mul, ← mul_assoc]
    exact h
  · obtain ⟨g, hg, hJg⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_eq_span_singleton_of_mul_eq_span_singleton hx (J₁ := (_root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal (J.map (algebraMap A B))).map (algebraMap B R))
      (J₂ := (IS.map (algebraMap A B) * ∏ D, _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal ((ID D).map (algebraMap A B))).map (algebraMap B R))
      (by rw [← Ideal.map_mul, mul_comm]; exact h)
    exact _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_map_eq_span_singleton_of_traceIdeal_map hinj _ hg hJg
  · obtain ⟨g, hg, hJg⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_eq_span_singleton_of_mul_eq_span_singleton hx
      (J₁ := (_root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal ((ID D).map (algebraMap A B))).map (algebraMap B R))
      (J₂ := (IS.map (algebraMap A B) * (∏ D' ∈ Finset.univ.erase D, _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal ((ID D').map (algebraMap A B))) *
        _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceIdeal (I.map (algebraMap A B))).map (algebraMap B R)) (by
        rw [← Ideal.map_mul, ← h, _root_.Desingularization.FunctorialResolution.SquareRootCharts.traceProductCenter, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ D)]
        congr 1
        ring)
    exact _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_map_eq_span_singleton_of_traceIdeal_map hinj _ hg hJg

end

end Desingularization.FunctorialResolution.SquareRootCharts.PrincipalTraceCentres
