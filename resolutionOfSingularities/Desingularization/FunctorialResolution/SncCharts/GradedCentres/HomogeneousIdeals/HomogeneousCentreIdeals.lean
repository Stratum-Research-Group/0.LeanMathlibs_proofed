import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.CrossingCentre
import Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.LocalizationOfCentres
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.HomogeneousSubidealPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.HomogeneousCentreIdeals
open IsLocalRing

universe u

section

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_bot (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R ⊥ := by
  intro f hf n h
  rw [Ideal.mem_bot] at hf ⊢
  subst hf
  apply Subtype.ext
  show (AddMonoidAlgebra.single n (((0 : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0
  simp

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_top (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R ⊤ := fun _ _ _ _ => Submodule.mem_top

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_inf (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {I J : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I) (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (I ⊓ J) := fun f hf n h => ⟨hI f hf.1 n h, hJ f hf.2 n h⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_sup (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I J : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I)
    (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (I ⊔ J) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR I hI, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneousIdeal_eq_span_homogeneous R hR J hJ, ← Ideal.span_union]
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span R hR _ ?_
  rintro x (hx | hx)
  · exact hx.2
  · exact hx.2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_of_mem_minimalPrimes (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I q : Ideal R}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I) (hq : q ∈ I.minimalPrimes) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R q := by
  haveI : q.IsPrime := hq.1.1
  have h1 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R q ≤ q := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal_le R q
  have h2 : q ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R q := hq.2 ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isPrime_homogeneousSubideal R hR q, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_homogeneousSubideal R hR hI hq.1.2⟩ h1
  have h3 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R q = q := le_antisymm h1 h2
  rw [← h3]
  exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_homogeneousSubideal R hR q

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_minimalPrimeCentre (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {E : Ideal R}
    (hE : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R E) (s : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre E s) := by
  classical
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre
  refine Finset.inf_induction (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_top R) (fun a ha b hb => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_inf R ha hb) ?_
  intro G hG
  refine Finset.sup_induction (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_bot R) (fun a ha b hb => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_sup R hR ha hb) ?_
  intro p hp
  have hG' := (Finset.mem_powerset.1 (Finset.mem_filter.1 hG).1) hp
  exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_of_mem_minimalPrimes R hR hE ((Set.Finite.mem_toFinset _).1 hG')

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.sInf_homogeneousPrimes_eq_radical (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {I : Ideal R} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I) :
    sInf {P : Ideal R | P.IsPrime ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P ∧ I ≤ P} = I.radical := by
  apply le_antisymm
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro q ⟨hIq, hq⟩
    have hq' : q.IsPrime := hq
    have hmem : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R q ∈ {P : Ideal R | P.IsPrime ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P ∧ I ≤ P} :=
      ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isPrime_homogeneousSubideal R hR q, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_homogeneousSubideal R hR q, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_homogeneousSubideal R hR hI hIq⟩
    exact (sInf_le hmem).trans (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal_le R q)
  · refine le_sInf ?_
    rintro P ⟨hP, -, hIP⟩
    exact (Ideal.IsPrime.radical_le_iff hP).2 hIP

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.gradedCentre_eq_radical (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (hπ : π ∈ R) (hh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π) (s : ℕ) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s = (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre (Ideal.span {(⟨π, hπ⟩ : R)}) s).radical := by
  have hE : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (Ideal.span {(⟨π, hπ⟩ : R)}) := by
    refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span R hR _ ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact hh
  rw [← _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.sInf_homogeneousPrimes_eq_radical R hR (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.isHomogeneousIdeal_minimalPrimeCentre R hR hE s)]
  unfold _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hP, hPh, hs⟩
    refine ⟨hP, hPh, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt R π hπ P] at hs
    exact (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre_le_iff _ s P).1 hs
  · rintro ⟨hP, hPh, hk⟩
    refine ⟨hP, hPh, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt R π hπ P]
    exact (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre_le_iff _ s P).2 hk

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.map_gradedCentre_localization (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (hπ : π ∈ R) (hh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π) (s : ℕ) {D : Type u} [CommRing D] [Algebra R D] (M : Submonoid R)
    [IsLocalization M D] :
    (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s).map (algebraMap R D) =
      _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.crossingCentre ((Ideal.span {(⟨π, hπ⟩ : R)}).map (algebraMap R D)) s := by
  set E := Ideal.span {(⟨π, hπ⟩ : R)}
  have hKD : ∀ (P : Ideal D) [P.IsPrime],
      s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt (E.map (algebraMap R D)) P ↔ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre E s).map (algebraMap R D) ≤ P := by
    intro P _
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_localization M, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.minimalPrimeCentre_le_iff, Ideal.map_le_iff_le_comap]
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.center_eq_radical _ _ s hKD, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.gradedCentre_eq_radical R hR π hπ hh s, IsLocalization.map_radical M]

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.map_algebraMap_inf_of_flat {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [Algebra A B]
    [Module.Flat A B] (I J : Ideal A) :
    (I ⊓ J).map (algebraMap A B) = I.map (algebraMap A B) ⊓ J.map (algebraMap A B) := by
  classical
  set f := algebraMap A B
  refine le_antisymm (Ideal.map_inf_le f) ?_
  have hIfg := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  have hJfg := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  refine hIfg.elim fun m hm => hm.elim fun a ha => ?_
  refine hJfg.elim fun n hn => hn.elim fun b hb => ?_
  intro x hx
  have hxI : x ∈ Ideal.span (Set.range (fun i => f (a i))) := by
    have h1 := hx.1
    rw [← ha, Ideal.map_span, ← Set.range_comp] at h1
    exact h1
  have hxJ : x ∈ Ideal.span (Set.range (fun i => f (b i))) := by
    have h1 := hx.2
    rw [← hb, Ideal.map_span, ← Set.range_comp] at h1
    exact h1
  have hcI := (Ideal.mem_span_range_iff_exists_fun).1 hxI
  have hcJ := (Ideal.mem_span_range_iff_exists_fun).1 hxJ
  refine hcI.elim fun cI hcI => hcJ.elim fun cJ hcJ => ?_
  have hsm : ∀ (t : A) (y : B), t • y = f t * y := fun t y => Algebra.smul_def t y
  have hrel : ∑ i, (Sum.elim a (fun l => - b l) : Fin m ⊕ Fin n → A) i •
      (Sum.elim cI cJ : Fin m ⊕ Fin n → B) i = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hsm, map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, sub_eq_zero]
    calc ∑ i, f (a i) * cI i = ∑ i, cI i * f (a i) := Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = x := hcI
      _ = ∑ i, cJ i * f (b i) := hcJ.symm
      _ = ∑ i, f (b i) * cJ i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have htriv := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B) (ι := Fin m ⊕ Fin n)
    (f := Sum.elim a (fun l => - b l)) (x := Sum.elim cI cJ) hrel
  refine htriv.elim fun q hq => hq.elim fun α hα => hα.elim fun y hy => ?_
  have hg : ∀ j, ∑ i, a i * α (Sum.inl i) j ∈ I ⊓ J := by
    intro j
    refine ⟨Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (ha ▸ Ideal.subset_span ⟨i, rfl⟩), ?_⟩
    have h0 := hy.2 j
    rw [Fintype.sum_sum_type] at h0
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at h0
    have h2 : ∑ i, a i * α (Sum.inl i) j = ∑ l, b l * α (Sum.inr l) j := by
      rw [← sub_eq_zero, sub_eq_add_neg]; exact h0
    rw [h2]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hb ▸ Ideal.subset_span ⟨l, rfl⟩)
  have hx' : x = ∑ j, f (∑ i, a i * α (Sum.inl i) j) * y j := by
    rw [← hcI]
    have e1 : ∀ i, cI i = ∑ j, α (Sum.inl i) j • y j := fun i => hy.1 (Sum.inl i)
    simp only [e1, hsm, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hx']
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f (hg j))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.map_inf_of_flat {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] (f : A →+* B)
    (hf : f.Flat) (I J : Ideal A) : (I ⊓ J).map f = I.map f ⊓ J.map f := by
  letI := f.toAlgebra
  have : Module.Flat A B := hf
  exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.map_algebraMap_inf_of_flat I J

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.map_finset_inf_of_flat {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] (f : A →+* B)
    (hf : f.Flat) {ι : Type*} [DecidableEq ι] (T : Finset ι) (F : ι → Ideal A) :
    (T.inf F).map f = T.inf (fun i => (F i).map f) := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty, Ideal.map_top]
  | insert i T hi ih => rw [Finset.inf_insert, Finset.inf_insert, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.map_inf_of_flat f hf, ih]

end

section

variable {C : Type u} [CommRing C] {m : ℕ} (z : Fin m → C) (S : Finset (Fin m))

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.mem_minimalPrimes_span_prod_iff
    (P1 : ∀ T : Finset (Fin m), T ⊆ S → (Ideal.span (z '' (T : Set (Fin m)))).IsPrime)
    (P2 : ∀ T : Finset (Fin m), T ⊆ S → ∀ j ∈ S, j ∉ T → z j ∉ Ideal.span (z '' (T : Set (Fin m))))
    (p : Ideal C) :
    p ∈ (Ideal.span {∏ j ∈ S, z j}).minimalPrimes ↔ ∃ j ∈ S, p = Ideal.span {z j} := by
  classical
  have hsing : ∀ j, Ideal.span (z '' ((({j} : Finset (Fin m))) : Set (Fin m))) = Ideal.span {z j} := by
    intro j; rw [Finset.coe_singleton, Set.image_singleton]
  have hpr : ∀ j ∈ S, (Ideal.span {z j}).IsPrime := fun j hj => by
    rw [← hsing]; exact P1 {j} (Finset.singleton_subset_iff.2 hj)
  have hsep : ∀ i ∈ S, ∀ j ∈ S, z i ∈ Ideal.span {z j} → i = j := by
    intro i hi j hj h
    by_contra hne
    have := P2 {j} (Finset.singleton_subset_iff.2 hj) i hi (by simpa using hne)
    rw [hsing] at this
    exact this h
  have hle : ∀ j ∈ S, Ideal.span {∏ i ∈ S, z i} ≤ Ideal.span {z j} := fun j hj =>
    (Ideal.span_singleton_le_span_singleton).2 (Finset.dvd_prod_of_mem z hj)
  have hex : ∀ q : Ideal C, q.IsPrime → Ideal.span {∏ i ∈ S, z i} ≤ q → ∃ j ∈ S, z j ∈ q := by
    intro q hq hEq
    have h1 : (∏ i ∈ S, z i) ∈ q := hEq (Ideal.mem_span_singleton_self _)
    exact hq.prod_mem_iff.1 h1
  constructor
  · intro hp
    have h := hex p hp.1.1 hp.1.2
    refine h.elim fun j hj => ⟨j, hj.1, ?_⟩
    have hjp : Ideal.span {z j} ≤ p := (Ideal.span_singleton_le_iff_mem _).2 hj.2
    exact le_antisymm (hp.2 ⟨hpr j hj.1, hle j hj.1⟩ hjp) hjp
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨hpr j hj, hle j hj⟩, ?_⟩
    rintro q ⟨hqp, hEq⟩ hqj
    have h := hex q hqp hEq
    refine h.elim fun i hi => ?_
    have hij : i = j := hsep i hi.1 j hj (hqj hi.2)
    rw [← hij]
    exact (Ideal.span_singleton_le_iff_mem _).2 hi.2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.minimalPrimeCountAt_span_prod
    (P1 : ∀ T : Finset (Fin m), T ⊆ S → (Ideal.span (z '' (T : Set (Fin m)))).IsPrime)
    (P2 : ∀ T : Finset (Fin m), T ⊆ S → ∀ j ∈ S, j ∉ T → z j ∉ Ideal.span (z '' (T : Set (Fin m))))
    (q : Ideal C) [q.IsPrime] [DecidablePred (· ∈ q)] :
    _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.minimalPrimeCountAt (Ideal.span {∏ j ∈ S, z j}) q = (S.filter (fun j => z j ∈ q)).card := by
  classical
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_eq]
  have hsing : ∀ j, Ideal.span (z '' ((({j} : Finset (Fin m))) : Set (Fin m))) = Ideal.span {z j} := by
    intro j; rw [Finset.coe_singleton, Set.image_singleton]
  have hset : {p | p ∈ (Ideal.span {∏ j ∈ S, z j}).minimalPrimes ∧ p ≤ q} =
      ↑((S.filter (fun j => z j ∈ q)).image (fun j => Ideal.span {z j})) := by
    ext p
    rw [Finset.mem_coe, Finset.mem_image]
    show (p ∈ _ ∧ p ≤ q) ↔ _
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.mem_minimalPrimes_span_prod_iff z S P1 P2]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hjq⟩
      exact ⟨j, Finset.mem_filter.2 ⟨hj, hjq (Ideal.mem_span_singleton_self _)⟩, rfl⟩
    · rintro ⟨j, hjf, rfl⟩
      exact ⟨⟨j, (Finset.mem_filter.1 hjf).1, rfl⟩, (Ideal.span_singleton_le_iff_mem _).2 (Finset.mem_filter.1 hjf).2⟩
  rw [hset, Set.ncard_coe_finset]
  refine Finset.card_image_of_injOn ?_
  intro i hi j hj hij
  have hi' := (Finset.mem_filter.1 hi).1
  have hj' := (Finset.mem_filter.1 hj).1
  by_contra hne
  have := P2 {j} (Finset.singleton_subset_iff.2 hj') i hi' (by simpa using hne)
  rw [hsing] at this
  exact this (by rw [← show Ideal.span {z i} = Ideal.span {z j} from hij]; exact Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.crossingCentre_span_prod
    (P1 : ∀ T : Finset (Fin m), T ⊆ S → (Ideal.span (z '' (T : Set (Fin m)))).IsPrime)
    (P2 : ∀ T : Finset (Fin m), T ⊆ S → ∀ j ∈ S, j ∉ T → z j ∉ Ideal.span (z '' (T : Set (Fin m)))) (s : ℕ) :
    _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.crossingCentre (Ideal.span {∏ j ∈ S, z j}) s =
      (S.powerset.filter (fun T => s ≤ T.card)).inf (fun T => Ideal.span (z '' (T : Set (Fin m)))) := by
  classical
  apply le_antisymm
  · refine Finset.le_inf fun T hT => ?_
    have hT' := Finset.mem_filter.1 hT
    have hTS : T ⊆ S := Finset.mem_powerset.1 hT'.1
    have := P1 T hTS
    refine sInf_le ⟨P1 T hTS, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.minimalPrimeCountAt_span_prod z S P1 P2]
    refine hT'.2.trans (Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨hTS hj, ?_⟩)
    exact Ideal.subset_span ⟨j, hj, rfl⟩
  · refine le_sInf ?_
    rintro Q ⟨hQ, hs⟩
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.minimalPrimeCountAt_span_prod z S P1 P2] at hs
    refine (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hs⟩)).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.1 hj).2

end

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousIdeals.HomogeneousCentreIdeals
