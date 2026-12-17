import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
import Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.LocalizationOfCentres
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousSubideal.HomogeneousSubidealPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.RadicalsOfParameterProducts
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreInParameterSpan
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_le_span_parameters (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (h : π ∈ R) (hπh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π) (s : ℕ) (P : Ideal R) [P.IsPrime] (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) {d : ℕ}
    (y : Fin d → R) (S : Finset (Fin d)) (hyh : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y)
    (hπ : Ideal.span {algebraMap R (Localization.AtPrime P) ⟨π, h⟩} =
      Ideal.span {algebraMap R (Localization.AtPrime P) (∏ j ∈ S, y j)}) (hS : S.card = s) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s, algebraMap R (Localization.AtPrime P) x ∈
      Ideal.span ((fun j => algebraMap R (Localization.AtPrime P) (y j)) '' (S : Set (Fin d))) := by
  classical
  set A := Localization.AtPrime P
  set z : Fin d → A := fun j => algebraMap R A (y j) with hz
  haveI : IsRegularLocalRing A := _root_.Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.isRegularLocalRing_of_span_eq_maximalIdeal z hy.1 hy.2
  set E : Ideal R := Ideal.span {(⟨π, h⟩ : R)} with hE
  have hIS : (Ideal.span (z '' (S : Set (Fin d)))).IsPrime := _root_.Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hy.1 hy.2 S
  set pS : Ideal R := (Ideal.span (z '' (S : Set (Fin d)))).comap (algebraMap R A) with hpS
  haveI : pS.IsPrime := Ideal.comap_isPrime _ _
  haveI hcP : (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R pS).IsPrime := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isPrime_homogeneousSubideal R hR pS
  have hEmap : E.map (algebraMap R A) = Ideal.span {∏ i ∈ S, z i} := by
    rw [hE, Ideal.map_span, Set.image_singleton, hπ, map_prod]
  have hq : ∀ j ∈ S, (Ideal.span {z j}).comap (algebraMap R A) ∈ E.minimalPrimes := by
    intro j hj
    have h2 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCount.span_singleton_mem_minimalPrimes_prod z hy.1 hy.2 S hj
    rw [← hEmap, IsLocalization.minimalPrimes_map P.primeCompl A E] at h2
    exact h2
  have hEhom : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R E := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_span R hR _ (by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact hπh)
  have hqc : ∀ j ∈ S, (Ideal.span {z j}).comap (algebraMap R A) ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R pS := by
    intro j hj
    have hqm := hq j hj
    haveI : ((Ideal.span {z j}).comap (algebraMap R A)).IsPrime := hqm.1.1
    have h1 : E ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R ((Ideal.span {z j}).comap (algebraMap R A)) := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_homogeneousSubideal R hR hEhom hqm.1.2
    have h2 := hqm.2 ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isPrime_homogeneousSubideal R hR _, h1⟩ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal_le R _)
    have h3 : (Ideal.span {z j}).comap (algebraMap R A) ≤ pS :=
      Ideal.comap_mono (Ideal.span_mono (Set.singleton_subset_iff.2 ⟨j, hj, rfl⟩))
    have h4 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R ((Ideal.span {z j}).comap (algebraMap R A)) := by
      have := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_homogeneousSubideal R hR ((Ideal.span {z j}).comap (algebraMap R A))
      rwa [le_antisymm (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal_le R _) h2] at this
    exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_homogeneousSubideal R hR h4 h3
  have hinj : Set.InjOn (fun j => (Ideal.span {z j}).comap (algebraMap R A)) (S : Set (Fin d)) := by
    intro i _ j _ hij
    by_contra hne
    have hi : y i ∈ (Ideal.span {z i}).comap (algebraMap R A) :=
      Ideal.mem_comap.2 (Ideal.mem_span_singleton_self _)
    have hij' : (Ideal.span {z i}).comap (algebraMap R A) =
        (Ideal.span {z j}).comap (algebraMap R A) := hij
    rw [hij'] at hi
    exact _root_.Desingularization.LogResolution.LocallyPrincipalBlowup.RegularParameters.notMem_span_singleton_of_ne z hy.1 hy.2 (Ne.symm hne) (Ideal.mem_comap.1 hi)
  have hnbr : s ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R pS) := by
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_minimalPrimeCountAt R π h, _root_.Desingularization.FunctorialResolution.SncCharts.CrossingCountCentres.Localization.minimalPrimeCountAt_eq, ← hS]
    have hfin : {p | p ∈ E.minimalPrimes ∧ p ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R pS}.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R E).subset (fun p hp => hp.1)
    calc S.card = ((fun j => (Ideal.span {z j}).comap (algebraMap R A)) '' (S : Set (Fin d))).ncard := by
          rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset]
      _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨j, hj, rfl⟩; exact ⟨hq j hj, hqc j hj⟩) hfin
  intro x hx
  have h1 : x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal R pS := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_le_of_le_divisorBranchCount R π s _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_homogeneousSubideal R hR pS) hnbr hx
  exact Ideal.mem_comap.1 (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.homogeneousSubideal_le R pS h1)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.mem_gradedCentre_pow (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing R] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) {t : ℕ} (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    (s : ℕ) (hgood : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R π e) (hb : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount R π P ≤ s)
    (h : π ∈ R) : (⟨π, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s ^ s := by
  classical
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hgood.1
  have hπh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous π := hgood.2.2.2.1
  set Zs : Ideal R := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s ^ s with hZs
  set I : Ideal R := Zs.colon (Ideal.span {(⟨π, h⟩ : R)}) with hI
  have hmemI : ∀ a, a ∈ I ↔ a * ⟨π, h⟩ ∈ Zs := fun a => by
    rw [hI, Submodule.mem_colon_span_singleton, smul_eq_mul]
  have hIhom : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R I := by
    intro f hf m hm
    rw [hmemI] at hf ⊢
    exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.component_mul_mem R hR (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_pow R hR (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_gradedCentre R π s) s) (x := ⟨π, h⟩) hπh hf m
  have hItop : I = ⊤ := by
    by_contra hne
    obtain ⟨P, hPp, hPh, hIP⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_homogeneous_prime_le R hR hIhom hne
    haveI := hPp
    obtain ⟨-, d, y, S, hyh, hy, hπS, -⟩ := hgood.2.2.2.2.2 P hPh
    have hπS' := hπS h
    have hcS := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_card R π h P y S hy hπS'
    have hcard : S.card ≤ s := hcS ▸ hb P hPh
    rcases lt_or_eq_of_le hcard with hlt | heq
    · obtain ⟨x, hxZ, hxP⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_mem_gradedCentre_notMem R π s P (by rw [hcS]; exact hlt)
      have hx : x ^ s ∈ I := (hmemI _).2 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxZ s))
      exact hxP (hPp.mem_of_pow_mem s (hIP hx))
    · have hres : ∀ j ∈ S, ∃ t : R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∧ t ∉ P ∧ t * y j ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s :=
        fun j hj => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_homogeneous_mul_mem_gradedCentre R hR π h s P y S hy hπS' heq j hj (hyh j)
      choose! tt htt using hres
      have hmem : algebraMap R (Localization.AtPrime P) ⟨π, h⟩ ∈
          Ideal.span {algebraMap R (Localization.AtPrime P) (∏ j ∈ S, y j)} :=
        hπS' ▸ Ideal.mem_span_singleton_self _
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hmem
      obtain ⟨⟨a1, b1⟩, hab⟩ := IsLocalization.surj P.primeCompl a
      have heq2 : algebraMap R (Localization.AtPrime P) (a1 * ∏ j ∈ S, y j) =
          algebraMap R (Localization.AtPrime P) (b1 * ⟨π, h⟩) := by
        rw [map_mul, map_mul, ← ha]
        simp only at hab
        rw [← hab]; ring
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) heq2
      have hT : (c : R) * b1 * ∏ j ∈ S, tt j ∈ I := by
        rw [hmemI]
        have he : (c : R) * b1 * (∏ j ∈ S, tt j) * ⟨π, h⟩ = c * a1 * ∏ j ∈ S, (tt j * y j) := by
          rw [Finset.prod_mul_distrib]
          linear_combination (∏ j ∈ S, tt j) * hc.symm
        rw [he]
        refine Ideal.mul_mem_left _ _ ?_
        have hp : ∏ j ∈ S, (tt j * y j) ∈ ∏ j ∈ S, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s :=
          Ideal.prod_mem_prod (fun j hj => (htt j hj).2.2)
        rwa [Finset.prod_const, heq] at hp
      have hTP : (c : R) * b1 * ∏ j ∈ S, tt j ∉ P := by
        intro hm
        rcases hPp.mem_or_mem hm with h1 | h1
        · rcases hPp.mem_or_mem h1 with h2 | h2
          · exact c.2 h2
          · exact b1.2 h2
        · obtain ⟨j, hj, hjP⟩ := hPp.prod_mem_iff.1 h1
          exact (htt j hj).2.1 hjP
      exact hTP (hIP hT)
  have h1 : (1 : R) ∈ I := hItop ▸ Submodule.mem_top
  rw [hmemI, one_mul] at h1
  exact h1

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreInParameterSpan
