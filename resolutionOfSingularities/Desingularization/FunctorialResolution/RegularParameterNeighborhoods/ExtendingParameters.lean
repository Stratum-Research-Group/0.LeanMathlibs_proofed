import Desingularization.FunctorialResolution.RegularParameterNeighborhoods.PrimeLoci
import Desingularization.FunctorialResolution.RegularParameterNeighborhoods.QuotientRegularity
import Desingularization.FunctorialResolution.RegularParameterNeighborhoods.Saturation
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Mathlib
namespace Desingularization.FunctorialResolution.RegularParameterNeighborhoods.ExtendingParameters
open IsLocalRing

section

universe u

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_open_nbhd_regular_parameters_extend {k : Type u} [Field k] [PerfectField k] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (p : PrimeSpectrum A) (Lp : Type*) [CommRing Lp] [Algebra A Lp]
    [IsLocalization.AtPrime Lp p.asIdeal] [IsLocalRing Lp] {m : ℕ} (z : Fin m → A)
    (hgen : Ideal.span (Set.range (fun i => algebraMap A Lp (z i))) = maximalIdeal Lp)
    (hdim : ringKrullDim Lp = m) :
    ∃ N : Set (PrimeSpectrum A), IsOpen N ∧ p ∈ N ∧ ∀ q ∈ N, ∀ (L : Type u) [CommRing L] [Algebra A L]
      [IsLocalization.AtPrime L q.asIdeal] [IsLocalRing L], ∃ (d : ℕ) (w : Fin d → L)
        (e : {t // z t ∈ q.asIdeal} → Fin d), Function.Injective e ∧ (∀ t, w (e t) = algebraMap A L (z t.1)) ∧
        Ideal.span (Set.range w) = maximalIdeal L ∧ ringKrullDim L = d := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  choose P s O hP hJP hs hsP hnot hO hpO hreg using fun T => _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_prime_locus_of_parameter_subset (k := k) p Lp z hgen hdim T
  refine ⟨⋂ T : Finset (Fin m), (O T ∪ (PrimeSpectrum.zeroLocus (P T : Set A))ᶜ) ∩
      (PrimeSpectrum.basicOpen (s T) : Set (PrimeSpectrum A)), ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun T =>
      ((hO T).union (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).inter (PrimeSpectrum.basicOpen _).isOpen
  · exact Set.mem_iInter.mpr fun T => ⟨Or.inl (hpO T), hs T⟩
  intro q hqN L _ _ _ _
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing q.asIdeal.primeCompl L inferInstance
  have hq := fun T => Set.mem_iInter.mp hqN T
  set T0 : Finset (Fin m) := Finset.univ.filter (fun t => z t ∈ q.asIdeal) with hT0
  set w : Fin m → L := fun i => algebraMap A L (z i) with hw
  have hmap : ∀ T : Finset (Fin m), Ideal.span (w '' ↑T) = (Ideal.span (z '' ↑T)).map (algebraMap A L) := by
    intro T
    rw [Ideal.map_span, ← Set.image_comp]
    rfl
  have hsat : ∀ T ⊆ T0, P T ≤ q.asIdeal ∧ Ideal.span (w '' ↑T) = (P T).map (algebraMap A L) := by
    intro T hT
    have hJq : Ideal.span (z '' ↑T) ≤ q.asIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨t, ht, rfl⟩
      exact (Finset.mem_filter.mp (hT ht)).2
    obtain ⟨h1, h2⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.le_and_map_eq_of_saturation_multiplier (Ideal.span (z '' ↑T)) (P T) q.asIdeal (s T) (hq T).2 (hsP T) (hJP T) hJq L
    exact ⟨h1, (hmap T).trans h2⟩
  have hdisj : ∀ T ⊆ T0, Disjoint (q.asIdeal.primeCompl : Set A) (P T) := by
    intro T hT
    rw [Set.disjoint_left]
    intro x hx hxP
    exact hx ((hsat T hT).1 hxP)
  have hprime : ∀ T ⊆ T0, (Ideal.span (w '' ↑T)).IsPrime := by
    intro T hT
    rw [(hsat T hT).2]
    have := hP T
    exact IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl L (P T) (hP T) (hdisj T hT)
  have hnot' : ∀ T ⊆ T0, ∀ a ∈ T0, a ∉ T → w a ∉ Ideal.span (w '' ↑T) := by
    intro T hT a _ haT hwa
    rw [(hsat T hT).2] at hwa
    have := hP T
    have h3 := IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl L (hP T) (hdisj T hT)
    have h2 : z a ∈ ((P T).map (algebraMap A L)).under A := hwa
    rw [h3] at h2
    exact hnot T a haT h2
  have hdrop := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.ringKrullDim_quotient_add_card_le w T0 hprime hnot'
  set R := L ⧸ Ideal.span (w '' ↑T0) with hR
  have hRreg : IsRegularLocalRing R := by
    have hP0 := (hsat T0 subset_rfl).1
    have hqO : q ∈ O T0 := by
      rcases (hq T0).1 with h | h
      · exact h
      · exact absurd (show q ∈ PrimeSpectrum.zeroLocus (P T0 : Set A) from hP0) h
    have := hreg T0 q hqO hP0 L
    exact IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq (hsat T0 subset_rfl).2).symm
  obtain ⟨G, hGcard, hGspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal R))
  set g : Fin G.card → R := fun i => (G.equivFin.symm i).1 with hg
  set lift : R → L := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span (w '' ↑T0))) with hlift
  have hlift_spec : ∀ r : R, Ideal.Quotient.mk _ (lift r) = r :=
    Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span (w '' ↑T0)))
  set wf : Fin (T0.card + G.card) → L :=
    Fin.append (fun i => w (T0.equivFin.symm i).1) (fun i => lift (g i)) with hwf
  have hwfT : ∀ (t : Fin m) (ht : t ∈ T0), wf (Fin.castAdd G.card (T0.equivFin ⟨t, ht⟩)) = w t := by
    intro t ht
    rw [hwf, Fin.append_left]
    simp
  have hspan : Ideal.span (Set.range wf) = maximalIdeal L := by
    set K := Ideal.span (Set.range wf) with hK
    have hker : Ideal.span (w '' ↑T0) ≤ K := by
      rw [Ideal.span_le]
      rintro _ ⟨t, ht, rfl⟩
      exact Ideal.subset_span ⟨_, hwfT t ht⟩
    have hmapK : K.map (Ideal.Quotient.mk (Ideal.span (w '' ↑T0))) = maximalIdeal R := by
      rw [hK, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [hwf, Fin.append_left]
          have : Ideal.Quotient.mk (Ideal.span (w '' ↑T0)) (w (T0.equivFin.symm j).1) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_, (T0.equivFin.symm j).2, rfl⟩)
          rw [this]
          exact zero_mem _
        · rw [hwf, Fin.append_right, hlift_spec]
          rw [← hGspan]
          exact Submodule.subset_span (G.equivFin.symm j).2
      · rw [← hGspan, Submodule.span_le]
        intro r hr
        refine Ideal.subset_span ⟨wf (Fin.natAdd T0.card (G.equivFin ⟨r, hr⟩)), ⟨_, rfl⟩, ?_⟩
        rw [hwf, Fin.append_right, hlift_spec]
        simp [hg]
    have hcomap : K = (maximalIdeal R).comap (Ideal.Quotient.mk (Ideal.span (w '' ↑T0))) := by
      rw [← hmapK, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hker]
    rw [hcomap]
    exact IsLocalRing.eq_maximalIdeal
      (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have hup : ringKrullDim L ≤ ((T0.card + G.card : ℕ) : WithBot ℕ∞) := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal L).trans ?_
    rw [← hspan]
    have : Set.range wf = ↑(Finset.univ.image wf) := by simp
    rw [this]
    have h1 := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le (Finset.univ.image wf)
    have h2 : (Finset.univ.image wf).card ≤ T0.card + G.card := Finset.card_image_le.trans (by simp)
    exact_mod_cast h1.trans h2
  have hRdim : ringKrullDim R = G.card := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hGcard]
  have hlow : ((T0.card + G.card : ℕ) : WithBot ℕ∞) ≤ ringKrullDim L + ((0 : ℕ) : WithBot ℕ∞) := by
    rw [hRdim] at hdrop
    push_cast
    rw [add_zero, add_comm]
    exact hdrop
  obtain ⟨d, hd, hd1, hd2⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_nat_eq_of_le_of_le_add hup hlow
  refine ⟨T0.card + G.card, wf, fun t => Fin.castAdd G.card (T0.equivFin ⟨t.1, by simp [hT0, t.2]⟩), ?_, ?_,
    hspan, ?_⟩
  · intro t1 t2 h
    have h1 := Fin.castAdd_injective _ _ h
    have h2 := T0.equivFin.injective h1
    have h3 : t1.1 = t2.1 := by simpa using congrArg Subtype.val h2
    exact Subtype.ext h3
  · intro t
    exact hwfT t.1 _
  · rw [hd]
    congr 1
    omega

end

end Desingularization.FunctorialResolution.RegularParameterNeighborhoods.ExtendingParameters
