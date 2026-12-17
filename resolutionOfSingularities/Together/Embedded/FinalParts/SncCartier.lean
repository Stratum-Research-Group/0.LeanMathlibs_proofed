import Mathlib
import Desingularization.Statements
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Together.Embedded.FinalParts.Defs
import Together.Embedded.PLeaves
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.PLeaves.Spread
import Together.Embedded.PLeaves.Snc

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded

open Desingularization

open SemistableModelConstruction.ToricModels.KummerCovers

theorem sncCartier_prod_dvd_of_forall_dvd {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (hp : ∀ i, Prime (x i)) (hne : ∀ i j, i ≠ j → ¬ x i ∣ x j) (S : Finset (Fin n)) :
    ∀ z : R, (∀ i ∈ S, x i ∣ z) → ∏ i ∈ S, x i ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => intro z _; simp
  | insert j S hj ih =>
    intro z hz
    rw [Finset.prod_insert hj]
    obtain ⟨c, rfl⟩ := ih z (fun i hi => hz i (Finset.mem_insert_of_mem hi))
    have hjd : x j ∣ (∏ i ∈ S, x i) * c := hz j (Finset.mem_insert_self j S)
    rcases (hp j).dvd_or_dvd hjd with h | h
    · exfalso
      obtain ⟨i, hi, hdi⟩ := ((hp j).dvd_finsetProd_iff _).mp h
      refine hne j i ?_ hdi
      rintro rfl
      exact hj hi
    · obtain ⟨d, rfl⟩ := h
      exact ⟨d, by ring⟩

theorem sncCartier_radical_span_eq {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (hp : ∀ i, Prime (x i)) (hne : ∀ i j, i ≠ j → ¬ x i ∣ x j) (a : Fin n → ℕ) (e : Rˣ) :
    (Ideal.span {(e : R) * ∏ i, x i ^ a i}).radical =
      Ideal.span {∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), x i} := by
  classical
  rw [Ideal.span_singleton_mul_left_unit e.isUnit]
  apply le_antisymm
  · intro z hz
    obtain ⟨m, hm⟩ := hz
    rw [Ideal.mem_span_singleton] at hm ⊢
    apply sncCartier_prod_dvd_of_forall_dvd x hp hne
    intro i hi
    have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
    have h1 : x i ∣ ∏ j, x j ^ a j :=
      (dvd_pow_self (x i) hai).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact (hp i).dvd_of_dvd_pow (h1.trans hm)
  · rw [Ideal.span_singleton_le_iff_mem]
    refine ⟨∑ i, a i, ?_⟩
    rw [Ideal.mem_span_singleton, ← Finset.prod_pow]
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => a i ≠ 0)
      (fun i => x i ^ a i)
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ a i ≠ 0), x i ^ a i = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [Finset.mem_filter, not_not] at hi
      rw [hi.2, pow_zero]
    rw [h2, mul_one] at hsplit
    rw [← hsplit]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    exact pow_dvd_pow _ (Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i))

theorem sncOfCartierInsideSnc : SncOfCartierInsideSnc.{u} := by
  intro W _ B K hB hK hKB w
  obtain ⟨hreg, U, hwU, n, f, J, hrsop, hD⟩ := hB w
  refine ⟨hreg, ?_⟩
  have : IsDomain (W.presheaf.stalk w) := isDomain_of_isRegularLocalRing _
  obtain ⟨V, g, hwV, -, hKV⟩ := hK w
  have hKat : idealAt K w = Ideal.span {W.presheaf.germ V.1 w hwV g} := by
    rw [idealAt_eq_map_germ K V w hwV, hKV, Ideal.map_span, Set.image_singleton]
  have hle : Scheme.IdealSheafData.vanishingIdeal B ≤ K.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono hKB
  have hmemU : ∏ i ∈ J, f i ∈ (K.ideal U).radical := by
    have h := Scheme.IdealSheafData.le_def.mp hle U
    rw [hD, Scheme.IdealSheafData.radical_ideal] at h
    exact h (Ideal.mem_span_singleton_self _)
  let _ := W.presheaf.algebra_section_stalk (⟨w, hwU⟩ : U.1)
  have hloc := U.2.isLocalization_stalk ⟨w, hwU⟩
  have hmap : (K.ideal U).radical.map (W.presheaf.germ U.1 w hwU).hom = (idealAt K w).radical := by
    rw [idealAt_eq_map_germ K U w hwU]
    exact IsLocalization.map_radical (U.2.primeIdealOf ⟨w, hwU⟩).asIdeal.primeCompl
      (W.presheaf.stalk w) (K.ideal U)
  have hprod : ∏ i ∈ J, (fun i => W.presheaf.germ U.1 w hwU (f i)) i ∈
      (Ideal.span {W.presheaf.germ V.1 w hwV g}).radical := by
    rw [← hKat, ← hmap]
    have h := Ideal.mem_map_of_mem (W.presheaf.germ U.1 w hwU).hom hmemU
    rw [map_prod] at h
    exact h
  obtain ⟨a, e, -, hge⟩ := eq_unit_mul_prod_pow_of_prod_mem_radical hrsop J _ hprod
  have hp := prime_of_isRegularSystemOfParameters hrsop
  have hne : ∀ i j, i ≠ j → ¬ (fun i => W.presheaf.germ U.1 w hwU (f i)) i ∣
      (fun i => W.presheaf.germ U.1 w hwU (f i)) j := fun i j hij h =>
    not_mem_span_singleton_of_isRegularSystemOfParameters hrsop (Ne.symm hij)
      (Ideal.mem_span_singleton.mpr h)
  have hrad : idealAt K.radical w =
      Ideal.span {W.presheaf.germ U.1 w hwU (∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), f i)} := by
    rw [idealAt_eq_map_germ K.radical U w hwU, Scheme.IdealSheafData.radical_ideal, hmap, hKat, hge,
      sncCartier_radical_span_eq _ hp hne, map_prod]
  obtain ⟨t, hwt, ht⟩ := stalkGeneratorSpreads W K.radical U w hwU _ hrad
  obtain ⟨hrs', -⟩ := sncChartRestrictsToBasicOpen W (Scheme.IdealSheafData.vanishingIdeal B) w U hwU n f J
    hrsop hD t hwt
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  refine ⟨W.affineBasicOpen t, hwt, n, fun i => W.presheaf.map (homOfLE (W.basicOpen_le t)).op (f i),
    Finset.univ.filter (fun i => a i ≠ 0), hrs', ?_⟩
  rw [ht, map_prod]
  rfl

end Together.Embedded
