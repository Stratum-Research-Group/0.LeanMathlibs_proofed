import Mathlib
namespace Desingularization.FunctorialResolution.RegularParameterNeighborhoods.Saturation
open IsLocalRing

section

variable {A : Type*} [CommRing A]

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.saturation_isPrime_and_bounds (p : Ideal A) [p.IsPrime] (Lp : Type*) [CommRing Lp] [Algebra A Lp]
    [IsLocalization.AtPrime Lp p] (J : Ideal A) (hJ : (J.map (algebraMap A Lp)).IsPrime) :
    ((J.map (algebraMap A Lp)).comap (algebraMap A Lp)).IsPrime ∧
      J ≤ (J.map (algebraMap A Lp)).comap (algebraMap A Lp) ∧
      (J.map (algebraMap A Lp)).comap (algebraMap A Lp) ≤ p := by
  have : IsLocalRing Lp := IsLocalization.AtPrime.isLocalRing Lp p
  refine ⟨Ideal.comap_isPrime _ _, Ideal.le_comap_map, ?_⟩
  have h1 : J.map (algebraMap A Lp) ≤ maximalIdeal Lp := le_maximalIdeal hJ.ne_top
  calc (J.map (algebraMap A Lp)).comap (algebraMap A Lp)
        ≤ (maximalIdeal Lp).comap (algebraMap A Lp) := Ideal.comap_mono h1
    _ = p := IsLocalization.AtPrime.under_maximalIdeal Lp p

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_mul_mem_of_mem_saturation (p : Ideal A) [p.IsPrime] (Lp : Type*) [CommRing Lp] [Algebra A Lp]
    [IsLocalization.AtPrime Lp p] (J : Ideal A) {g : A}
    (hg : g ∈ (J.map (algebraMap A Lp)).comap (algebraMap A Lp)) : ∃ c ∉ p, c * g ∈ J := by
  rw [Ideal.mem_comap] at hg
  obtain ⟨⟨j, s⟩, hjs⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl Lp).mp hg
  simp only at hjs
  rw [← map_mul] at hjs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl Lp).mp hjs
  refine ⟨c * s, fun h => ?_, ?_⟩
  · rcases (‹p.IsPrime›).mem_or_mem h with h | h
    · exact c.2 h
    · exact s.2 h
  · have : (c : A) * (g * s) = c * j := hc
    have h2 : (c : A) * s * g = c * j := by rw [← this]; ring
    rw [h2]
    exact J.mul_mem_left _ j.2

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_uniform_saturation_multiplier [IsNoetherianRing A] (p : Ideal A) [p.IsPrime] (Lp : Type*) [CommRing Lp]
    [Algebra A Lp] [IsLocalization.AtPrime Lp p] (J : Ideal A) :
    ∃ s ∉ p, ∀ x ∈ (J.map (algebraMap A Lp)).comap (algebraMap A Lp), s * x ∈ J := by
  classical
  set P := (J.map (algebraMap A Lp)).comap (algebraMap A Lp)
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian P : P.FG)
  have hc : ∀ g : A, ∃ c ∉ p, g ∈ P → c * g ∈ J := by
    intro g
    by_cases hgP : g ∈ P
    · obtain ⟨c, hc, hcg⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_mul_mem_of_mem_saturation p Lp J hgP
      exact ⟨c, hc, fun _ => hcg⟩
    · exact ⟨1, fun h => (‹p.IsPrime›).ne_top ((Ideal.eq_top_iff_one _).mpr h),
        fun h => absurd h hgP⟩
  choose c hcp hcJ using hc
  refine ⟨∏ g ∈ G, c g, ?_, ?_⟩
  · exact (Submonoid.prod_mem p.primeCompl (fun g _ => hcp g) : (∏ g ∈ G, c g) ∈ p.primeCompl)
  · intro x hx
    rw [← hG] at hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      have hgP : g ∈ P := hG ▸ Submodule.subset_span hg
      have : (∏ g' ∈ G, c g') * g = (c g * g) * ∏ g' ∈ G.erase g, c g' := by
        rw [← Finset.mul_prod_erase G c hg]; ring
      rw [this]
      exact J.mul_mem_right _ (hcJ g hgP)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact J.add_mem hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, mul_left_comm]
      exact J.mul_mem_left a hx

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.le_and_map_eq_of_saturation_multiplier (J P q : Ideal A) [q.IsPrime] (s : A) (hs : s ∉ q) (hsP : ∀ x ∈ P, s * x ∈ J)
    (hJP : J ≤ P) (hJq : J ≤ q) (L : Type*) [CommRing L] [Algebra A L]
    [IsLocalization.AtPrime L q] :
    P ≤ q ∧ J.map (algebraMap A L) = P.map (algebraMap A L) := by
  refine ⟨fun x hx => ?_, le_antisymm (Ideal.map_mono hJP) ?_⟩
  · rcases (‹q.IsPrime›).mem_or_mem (hJq (hsP x hx)) with h | h
    · exact absurd h hs
    · exact h
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    have hu : IsUnit (algebraMap A L s) := IsLocalization.map_units L (⟨s, hs⟩ : q.primeCompl)
    rw [← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
    exact Ideal.mem_map_of_mem _ (hsP x hx)

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.nonempty_quotient_localization_equiv (P : Ideal A) (q : Ideal A) [q.IsPrime] (Q : PrimeSpectrum (A ⧸ P))
    (hQ : Q.asIdeal.comap (Ideal.Quotient.mk P) = q) (L : Type*) [CommRing L] [Algebra A L]
    [IsLocalization.AtPrime L q] :
    Nonempty (L ⧸ P.map (algebraMap A L) ≃+* Localization.AtPrime Q.asIdeal) := by
  have h1 : IsLocalization (Algebra.algebraMapSubmonoid (A ⧸ P) q.primeCompl)
      (L ⧸ P.map (algebraMap A L)) := inferInstance
  have heq : Algebra.algebraMapSubmonoid (A ⧸ P) q.primeCompl = Q.asIdeal.primeCompl := by
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    constructor
    · rintro ⟨x', hx', hxx'⟩ hQx
      have h2 : Ideal.Quotient.mk P x' ∈ Q.asIdeal :=
        (show Ideal.Quotient.mk P x' = Ideal.Quotient.mk P x from hxx') ▸ hQx
      have h3 : x' ∈ q := hQ ▸ (Ideal.mem_comap.mpr h2)
      exact hx' h3
    · intro hx
      refine ⟨x, ?_, rfl⟩
      intro hxq
      apply hx
      have h2 : x ∈ Q.asIdeal.comap (Ideal.Quotient.mk P) := hQ ▸ hxq
      exact h2
  rw [heq] at h1
  exact ⟨(IsLocalization.algEquiv Q.asIdeal.primeCompl (L ⧸ P.map (algebraMap A L))
    (Localization.AtPrime Q.asIdeal)).toRingEquiv⟩

end

end Desingularization.FunctorialResolution.RegularParameterNeighborhoods.Saturation
