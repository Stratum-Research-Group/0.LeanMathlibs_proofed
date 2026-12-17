import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentIndependence
section

open IsLocalRing Module

section

variable {R : Type*} [CommRing R] [IsLocalRing R]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_add {a b : R} (ha : a ∈ maximalIdeal R) (hb : b ∈ maximalIdeal R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass a + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass b := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem (add_mem ha hb), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem hb, ← map_add]
  rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_mul (r : R) {a : R} (ha : a ∈ maximalIdeal R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (r * a) = (algebraMap R (ResidueField R) r) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass a := by
  rw [algebraMap_smul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem (Ideal.mul_mem_left _ r ha), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem ha, ← map_smul]
  rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_mem_span_of_mem_span {ι : Type*} (e : ι → R) (he : ∀ i, e i ∈ maximalIdeal R) {a : R}
    (ha : a ∈ Ideal.span (Set.range e)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass a ∈ Submodule.span (ResidueField R) (Set.range (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (e i))) := by
  have hle : Ideal.span (Set.range e) ≤ maximalIdeal R :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact he i)
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (0 : R) = 0 := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem (zero_mem _)]
      exact (maximalIdeal R).toCotangent.map_zero
    rw [h0]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_add (hle hx) (hle hy)]
    exact add_mem ihx ihy
  | smul r x hx ihx =>
    rw [smul_eq_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_mul r (hle hx)]
    exact Submodule.smul_mem _ _ ihx

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.notMem_span_image_of_cotangent_independent {ι : Type*} (e : ι → R) (he : ∀ i, e i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (e i))) {s : Set ι} {i : ι}
    (hi : i ∉ s) :
    e i ∉ Ideal.span (e '' s) := by
  intro h
  rw [Set.image_eq_range] at h
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_mem_span_of_mem_span (fun j : s => e j) (fun j => he j) h
  apply hli.notMem_span_image hi
  convert this using 2
  ext y
  simp

end

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_isPrime_of_cotangent_independent {c : ℕ} (e : Fin c → R) (he : ∀ i, e i ∈ maximalIdeal R)
    (hli : LinearIndependent (ResidueField R) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (e i))) :
    (Ideal.span (Set.range e)).IsPrime := by
  have hli' : LinearIndependent (ResidueField R)
      (fun j => (maximalIdeal R).toCotangent ⟨e j, he j⟩) := by
    convert hli using 1
    funext j
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem (he j)).symm
  obtain ⟨_, hreg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent e he hli'
  have : IsDomain (R ⧸ Ideal.span (Set.range e)) := inferInstance
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.le_height_span_of_cotangent_independent : ∀ {c : ℕ} (e : Fin c → R), (∀ i, e i ∈ maximalIdeal R) →
    LinearIndependent (ResidueField R) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (e i)) →
    (c : ℕ∞) ≤ (Ideal.span (Set.range e)).height
  | 0, _, _, _ => by simp
  | c + 1, e, he, hli => by
    have hli0 : LinearIndependent (ResidueField R) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass ((e ∘ Fin.castSucc) i)) :=
      hli.comp Fin.castSucc (Fin.castSucc_injective c)
    have ih := le_height_span_of_cotangent_independent (e ∘ Fin.castSucc) (fun i => he _) hli0
    have hp0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_isPrime_of_cotangent_independent (e ∘ Fin.castSucc) (fun i => he _) hli0
    have hp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_isPrime_of_cotangent_independent e he hli
    have hlt : Ideal.span (Set.range (e ∘ Fin.castSucc)) < Ideal.span (Set.range e) := by
      refine lt_of_le_of_ne (Ideal.span_mono (Set.range_comp_subset_range _ _)) fun h => ?_
      have hlast : Fin.last c ∉ Set.range (Fin.castSucc : Fin c → Fin (c + 1)) := by
        rintro ⟨j, hj⟩
        exact (Fin.castSucc_lt_last j).ne hj
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.notMem_span_image_of_cotangent_independent e he hli hlast
      rw [← Set.range_comp, h]
      exact Ideal.subset_span ⟨_, rfl⟩
    have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((c + 1 : ℕ) : ℕ∞) = (c : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (Ideal.span (Set.range (e ∘ Fin.castSucc))).height + 1 := by gcongr
      _ ≤ _ := this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.map_eq_span_of_cotangent_independent {A : Type*} [CommRing A] [Algebra A R] (P : Ideal A) [P.IsPrime]
    [IsLocalization.AtPrime R P] (J : Ideal A) {c : ℕ}
    (hpure : ∀ q ∈ J.minimalPrimes, q.height = c) (hJ : J.map (algebraMap A R) ≤ maximalIdeal R)
    (e : Fin c → A) (he : ∀ i, e i ∈ J)
    (hli : LinearIndependent (ResidueField R) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (algebraMap A R (e i)))) :
    J.map (algebraMap A R) = Ideal.span (Set.range (fun i => algebraMap A R (e i))) := by
  set E := Ideal.span (Set.range (fun i => algebraMap A R (e i))) with hE
  have hem : ∀ i, algebraMap A R (e i) ∈ maximalIdeal R :=
    fun i => hJ (Ideal.mem_map_of_mem _ (he i))
  have hEp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_isPrime_of_cotangent_independent _ hem hli
  have hEh := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.le_height_span_of_cotangent_independent _ hem hli
  have hEJ : E ≤ J.map (algebraMap A R) :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Ideal.mem_map_of_mem _ (he i))
  obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le hJ
  have hQp : Q.IsPrime := hQ.1.1
  have hQ' := hQ
  rw [IsLocalization.minimalPrimes_map P.primeCompl R J] at hQ'
  have hQh : Q.height = c := by
    rw [← IsLocalization.height_under P.primeCompl Q]
    exact hpure _ hQ'
  have hEQ : E = Q := by
    by_contra hne
    have hlt : E < Q := lt_of_le_of_ne (hEJ.trans hQ.1.2) hne
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [hQh] at h1
    have h2 : (c : ℕ∞) + 1 ≤ c := (add_le_add_left hEh 1).trans h1
    norm_cast at h2
    omega
  exact le_antisymm (hEQ ▸ hQ.1.2) hEJ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentIndependence
