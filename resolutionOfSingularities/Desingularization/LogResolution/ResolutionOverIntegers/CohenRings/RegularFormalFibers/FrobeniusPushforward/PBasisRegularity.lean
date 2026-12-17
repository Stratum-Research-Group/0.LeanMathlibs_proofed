import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteness
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness TensorProduct Module
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness
variable {p : ℕ} [hp : Fact p.Prime]

theorem isRegularLocalRing_of_isPBasis_span_eq_maximalIdeal {R : Type u} [CommRing R] [CharP R p] [IsNoetherianRing R] [IsLocalRing R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (ht : IsPBasis p t) {d : ℕ} (e : Fin d → ι)
    (he : Function.Injective e) (hm : Ideal.span (Set.range (t ∘ e)) = maximalIdeal R) : IsRegularLocalRing R := by
  classical
  have hle : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
    have a := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range (t ∘ e))
    have b : (Set.range (t ∘ e)).ncard ≤ d := by
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    rw [← hm]
    exact_mod_cast a.trans b
  let I : Fin (d + 1) → Ideal R := fun j => Ideal.span ((t ∘ e) '' {i | i.val < j.val})
  have hI : ∀ j, (I j).IsPrime := fun j => (Desingularization.LogResolution.ThickLocalUniformization.ChartPrimeIdeals.isPrime_span_image_and_not_mem t ht e he hm fun i => i.val < j.val).1
  have hs : ∀ j : Fin d, I j.castSucc < I j.succ := fun j => by
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨Ideal.span_mono (Set.image_mono fun i hi => ?_), t (e j), Ideal.subset_span ⟨j, by simp, rfl⟩,
      (Desingularization.LogResolution.ThickLocalUniformization.ChartPrimeIdeals.isPrime_span_image_and_not_mem t ht e he hm fun i => i.val < j.castSucc.val).2 j (by simp)⟩
    simp only [Set.mem_setOf_eq, Fin.val_castSucc, Fin.val_succ] at hi ⊢
    omega
  let l : LTSeries (PrimeSpectrum R) := { length := d, toFun := fun j => ⟨I j, hI j⟩, step := fun j => hs j }
  have hge : (d : WithBot ℕ∞) ≤ ringKrullDim R := Order.LTSeries.length_le_krullDim l
  exact IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hle.trans hge)

theorem isResiduePSpanning_of_isPBasis_residue {R : Type u} [CommRing R] [IsLocalRing R] {m : ℕ} (W : Fin m → R) (hW : IsPBasis p (residue R ∘ W)) :
    ResiduePIndependence.IsResiduePSpanning p W := fun f => by
  obtain ⟨c, hc, -⟩ := hW (residue R f)
  choose a ha using fun J => IsLocalRing.residue_surjective (R := R) (c J)
  refine ⟨a, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, map_sum]
  simp only [map_mul, map_pow, ResiduePIndependence.map_pMonomial, ha]
  rw [← hc, sub_self]

theorem exists_isPBasis_residue_of_frobenius_finite {R : Type u} [CommRing R] [CharP R p] [IsLocalRing R] (hF : (frobenius R p).Finite) :
    ∃ (_ : CharP (ResidueField R) p) (m : ℕ) (W : Fin m → R), IsPBasis p (residue R ∘ W) := by
  have hc : CharP (ResidueField R) p := charP_of_ringHom (residue R)
  have hk : (frobenius (ResidueField R) p).Finite :=
    frobenius_finite_of_finiteType (residue R) (RingHom.FiniteType.of_surjective _ residue_surjective) hF
  obtain ⟨⟨m, w, hw⟩, -⟩ := PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p) (ResidueField R) hk
  choose W hW using fun i => residue_surjective (R := R) (w i)
  exact ⟨hc, m, W, by rwa [show residue R ∘ W = w from funext hW]⟩

theorem exists_span_eq_maximalIdeal_finrank_cotangentSpace (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ∃ u : Fin (finrank (ResidueField R) (CotangentSpace R)) → R, Ideal.span (Set.range u) = maximalIdeal R := by
  have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hsp⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at hs
  let e := (Finset.equivFinOfCardEq hs).symm
  refine ⟨fun i => e i, ?_⟩
  refine Eq.trans ?_ hsp
  show Submodule.span R _ = _
  congr 1
  ext x
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

theorem isRegularLocalRing_of_isPBasis {R : Type u} [CommRing R] [CharP R p] [IsNoetherianRing R] [IsLocalRing R]
    {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → R} (hv : IsPBasis p v) : IsRegularLocalRing R := by
  classical
  have hF := frobenius_finite_of_isPBasis hv
  obtain ⟨_, m, W, hW⟩ := exists_isPBasis_residue_of_frobenius_finite hF
  obtain ⟨d, hd⟩ : ∃ d, d = finrank (ResidueField R) (CotangentSpace R) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin d → R, Ideal.span (Set.range u) = maximalIdeal R := hd ▸ exists_span_eq_maximalIdeal_finrank_cotangentSpace R
  have hsp := ResiduePIndependence.exists_eq_sum_pMonomial_of_sub_mem_span_pow hF (Sum.elim u W) u (fun k => hu ▸ Ideal.subset_span ⟨k, rfl⟩) (ResiduePIndependence.exists_sub_sum_pMonomial_sum_elim_mem_span_pow d R u hu W (isResiduePSpanning_of_isPBasis_residue W hW))
  obtain ⟨b, -⟩ := PBasisComponents.kaehlerBasisOfPBasis (p := p) R v hv
  have hfin : Module.Finite R Ω[R⁄ℤ] := Module.Finite.of_basis b
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  have h1 := PBasisComponents.KaehlerDifferentialPBasis.finrank_residueField_tensor_kaehlerDifferential p (PBasisComponents.formallySmoothOfPBasis (p := p)) R _ hW
  rw [PBasisComponents.KaehlerDifferentialPBasis.finrank_kaehlerDifferential_int_of_hasPDegree p (ResidueField R) m ⟨_, hW⟩, finrank_eq_card_basis (b.baseChange (ResidueField R))] at h1
  have hc : Fintype.card (Fin d ⊕ Fin m) = Fintype.card ι := by simp [h1, hd]
  let e := Fintype.equivOfCardEq hc
  have hv' : IsPBasis p (v ∘ e) := by simpa using PBasisComponents.isPBasis_comp_equiv_symm p e.symm hv
  exact isRegularLocalRing_of_isPBasis_span_eq_maximalIdeal (Sum.elim u W) (isPBasis_of_forall_eq_sum_pMonomial_mul_pow hv' hsp) Sum.inl Sum.inl_injective (by simpa using hu)

theorem isRegularLocalRing_localization_of_isPBasis {R : Type u} [CommRing R] [CharP R p] [IsNoetherianRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → R} (hv : IsPBasis p v) (Q : Ideal R) [Q.IsPrime] : IsRegularLocalRing (Localization.AtPrime Q) := by
  have : CharP (Localization.AtPrime Q) p := charP_of_ringHom (algebraMap R _)
  have : IsNoetherianRing (Localization.AtPrime Q) := IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  exact isRegularLocalRing_of_isPBasis (isPBasis_algebraMap_of_isLocalization Q.primeCompl hv)

theorem isPIndependent_algebraMap_of_isLocalization {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → A}
    (h : ∀ b : (ι → Fin p) → A, ∑ I, pMonomial p t I * b I ^ p = 0 → ∀ I, algebraMap A S (b I) = 0) :
    IsPIndependent p (algebraMap A S ∘ t) := by
  classical
  intro a ha I
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite M a
  choose b hb using hm
  have h0 : algebraMap A S (∑ I, pMonomial p t I * b I ^ p) = 0 := by
    simp only [map_sum, map_mul, map_pow, ResiduePIndependence.map_pMonomial, hb, Algebra.smul_def, mul_pow]
    rw [← mul_zero (algebraMap A S m ^ p), ← ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨n, hn⟩ := (IsLocalization.map_eq_zero_iff M S _).1 h0
  have h1 : ∑ I, pMonomial p t I * ((n : A) * b I) ^ p = 0 := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
    have : ∑ I, pMonomial p t I * ((n : A) * b I) ^ p = (n : A) ^ q * ((n : A) * ∑ I, pMonomial p t I * b I ^ p) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [mul_pow, show (n : A) ^ p = (n : A) ^ q * n by rw [hq, pow_succ]]; ring
    rw [this, hn, mul_zero]
  have h2 := h _ h1 I
  rw [map_mul, hb, Algebra.smul_def] at h2
  exact ((IsLocalization.map_units S m).mul_right_eq_zero).1 (((IsLocalization.map_units S n).mul_right_eq_zero).1 h2)

theorem exists_isPBasis_of_isRegularLocalRing {S : Type u} [CommRing S] [CharP S p] (hS : IsRegularLocalRing S) (hF : (frobenius S p).Finite) :
    ∃ (n : ℕ) (t : Fin n → S), IsPBasis p t := by
  obtain ⟨_, m, W, hW⟩ := exists_isPBasis_residue_of_frobenius_finite hF
  obtain ⟨u, hu⟩ := exists_span_eq_maximalIdeal_finrank_cotangentSpace S
  exact ⟨_, _, ResiduePIndependence.isPBasisRegularParamsAppendResidueLift (p := p) S hS hF _ m u W hu
    ((IsRegularLocalRing.iff_finrank_cotangentSpace S).1 hS).symm hW⟩

theorem exists_isPBasis_algebraMap_of_isLocalization {B S : Type u} [CommRing B] [CommRing S] [Algebra B S] [CharP S p] [IsNoetherianRing S] (M : Submonoid B)
    [IsLocalization M S] {n : ℕ} {t : Fin n → S} (ht : IsPBasis p t) : ∃ τ : Fin n → B, IsPBasis p (algebraMap B S ∘ τ) := by
  choose a w m hw ha using fun i => exists_eq_pow_mul_algebraMap_of_isLocalization (p := p) M (t i)
  refine ⟨a, isPBasis_of_forall_eq_sum_pMonomial_mul_pow ht fun f => ?_⟩
  obtain ⟨c, rfl, -⟩ := ht f
  refine ⟨fun I => pMonomial p w I * c I, Finset.sum_congr rfl fun I _ => ?_⟩
  have : pMonomial p t I = pMonomial p (algebraMap B S ∘ a) I * pMonomial p w I ^ p := by
    unfold pMonomial
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [ha i, Function.comp_apply]; ring
  rw [this]; ring

theorem isOpen_regularLocus_of_frobenius_finite {B : Type u} [CommRing B] [CharP B p] [IsNoetherianRing B] (hF : (frobenius B p).Finite) :
    IsOpen {Q : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  set S := Localization.AtPrime q.asIdeal
  have : CharP S p := charP_of_ringHom (algebraMap B S)
  have hS : IsRegularLocalRing S := hq
  obtain ⟨n, t, ht⟩ := exists_isPBasis_of_isRegularLocalRing hS (frobenius_finite_of_isLocalization q.asIdeal.primeCompl hF)
  obtain ⟨τ, hτ⟩ := exists_isPBasis_algebraMap_of_isLocalization q.asIdeal.primeCompl ht
  obtain ⟨s, hs⟩ := exists_finset_sum_pow_mul_of_frobenius_finite hF
  have h1 : ∀ a : B, ∃ g : q.asIdeal.primeCompl, ∃ c : (Fin n → Fin p) → B,
      (g : B) ^ p * a = ∑ I, pMonomial p τ I * c I ^ p := fun a => by
    obtain ⟨x, hx, -⟩ := hτ (algebraMap B S a)
    obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite q.asIdeal.primeCompl x
    choose b hb using hm
    have h0 : algebraMap B S ((m : B) ^ p * a) = algebraMap B S (∑ I, pMonomial p τ I * b I ^ p) := by
      simp only [map_sum, map_mul, map_pow, ResiduePIndependence.map_pMonomial, hb, Algebra.smul_def, mul_pow]
      rw [hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨k, hk⟩ := (IsLocalization.eq_iff_exists q.asIdeal.primeCompl S).1 h0
    refine ⟨k * m, fun I => k * b I, ?_⟩
    obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
    have e : (k : B) ^ p = (k : B) ^ r * k := by rw [hr, pow_succ]
    calc _ = (k : B) ^ r * ((k : B) * ((m : B) ^ p * a)) := by rw [Submonoid.coe_mul, mul_pow, e]; ring
      _ = _ := by
        rw [hk, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [mul_pow, e]; ring
  choose g c hc using h1
  obtain ⟨K, hK⟩ : (RingHom.ker (algebraMap B S)).FG := IsNoetherian.noetherian _
  have h2 : ∀ x ∈ K, ∃ m : q.asIdeal.primeCompl, (m : B) * x = 0 := fun x hx =>
    (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl S x).1 (by rw [← RingHom.mem_ker, ← hK]; exact Ideal.subset_span hx)
  choose! z hz using h2
  let G : q.asIdeal.primeCompl := (∏ a ∈ s, g a) * ∏ x ∈ K, z x
  have hzK : ∀ x, algebraMap B S x = 0 → ((∏ x ∈ K, z x : q.asIdeal.primeCompl) : B) * x = 0 := fun x hx => by
    have hx' : x ∈ Ideal.span (K : Set B) := hK ▸ hx
    induction hx' using Submodule.span_induction with
    | mem y hy => rw [← Finset.mul_prod_erase K z hy, Submonoid.coe_mul, mul_right_comm, hz y hy, zero_mul]
    | zero => simp
    | add y y' hy hy' i1 i2 =>
      rw [mul_add, i1 (by rw [← RingHom.mem_ker, ← hK]; exact hy), i2 (by rw [← RingHom.mem_ker, ← hK]; exact hy'), add_zero]
    | smul r y hy i1 => rw [smul_eq_mul, mul_left_comm, i1 (by rw [← RingHom.mem_ker, ← hK]; exact hy), mul_zero]
  refine ⟨PrimeSpectrum.basicOpen (G : B), fun q' hq' => ?_, (PrimeSpectrum.basicOpen _).isOpen, G.2⟩
  set S' := Localization.AtPrime q'.asIdeal
  have : CharP S' p := charP_of_ringHom (algebraMap B S')
  have : IsNoetherianRing S' := IsLocalization.isNoetherianRing q'.asIdeal.primeCompl _ inferInstance
  have hG : IsUnit (algebraMap B S' G) := IsLocalization.map_units S' (⟨G, hq'⟩ : q'.asIdeal.primeCompl)
  simp only [G, Submonoid.coe_mul, map_mul] at hG
  have hG1 := isUnit_of_mul_isUnit_left hG
  have hG2 := isUnit_of_mul_isUnit_right hG
  have hga : ∀ a ∈ s, IsUnit (algebraMap B S' (g a)) := fun a ha => by
    rw [← Finset.mul_prod_erase s g ha, Submonoid.coe_mul, map_mul] at hG1
    exact isUnit_of_mul_isUnit_left hG1
  refine isRegularLocalRing_of_isPBasis (p := p) (v := algebraMap B S' ∘ τ) (ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (isPIndependent_algebraMap_of_isLocalization q'.asIdeal.primeCompl fun b hb I => ?_) fun x => ?_)
  · have h0 := congrArg (algebraMap B S) hb
    simp only [map_sum, map_mul, map_pow, ResiduePIndependence.map_pMonomial, map_zero] at h0
    have h3 := congrArg (algebraMap B S') (hzK _ (PBasisComponents.isPIndependent_of_isPBasis p hτ _ h0 I))
    rw [map_mul, map_zero] at h3
    exact hG2.mul_right_eq_zero.1 h3
  · obtain ⟨y, w, -, -, rfl⟩ := exists_eq_pow_mul_algebraMap_of_isLocalization (p := p) q'.asIdeal.primeCompl x
    obtain ⟨e, rfl⟩ := hs y
    let N : Set S' := {f | ∃ a : (Fin n → Fin p) → S', f = ∑ I, pMonomial p (algebraMap B S' ∘ τ) I * a I ^ p}
    have hmul : ∀ r f, f ∈ N → r ^ p * f ∈ N := by
      rintro r f ⟨a, rfl⟩
      exact ⟨fun I => r * a I, by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
    refine hmul _ _ ?_
    rw [map_sum]
    refine Finset.sum_induction _ (· ∈ N) ?_ ⟨0, by simp [hp.out.ne_zero]⟩ fun a ha => ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by rw [Pi.add_apply, add_pow_char, mul_add]⟩
    · rw [map_mul, map_pow]
      refine hmul _ _ ?_
      obtain ⟨r, hr⟩ := (hga a ha).exists_left_inv
      have e1 : algebraMap B S' a = r ^ p * algebraMap B S' ((g a : B) ^ p * a) := by
        rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, hr, one_pow, one_mul]
      rw [e1, hc]
      exact hmul _ _ ⟨fun I => algebraMap B S' (c a I), by simp only [map_sum, map_mul, map_pow, ResiduePIndependence.map_pMonomial]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness
