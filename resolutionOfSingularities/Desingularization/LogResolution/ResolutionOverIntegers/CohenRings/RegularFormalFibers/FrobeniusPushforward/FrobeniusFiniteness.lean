import Mathlib
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerDifferentialRank
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness
variable {p : ℕ} [hp : Fact p.Prime]

theorem charP_of_ringHom {A B : Type*} [CommRing A] [CommRing B] [CharP A p] [Nontrivial B] (f : A →+* B) : CharP B p :=
  (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero])

theorem frobenius_comp_ringHom {A B : Type*} [CommRing A] [CommRing B] [CharP A p] [CharP B p] (f : A →+* B) :
    (frobenius B p).comp f = f.comp (frobenius A p) := by
  ext x; simp [frobenius_def]

theorem frobenius_finite_of_finiteType {A B : Type*} [CommRing A] [CommRing B] [CharP A p] [CharP B p] (f : A →+* B) (hf : f.FiniteType)
    (hA : (frobenius A p).Finite) : (frobenius B p).Finite := by
  have h1 : ((frobenius B p).comp f).FiniteType := by
    rw [frobenius_comp_ringHom]; exact hf.comp hA.to_finiteType
  have h2 : (frobenius B p).IsIntegral := fun x =>
    ⟨Polynomial.X ^ p - Polynomial.C x, Polynomial.monic_X_pow_sub_C x hp.out.ne_zero, by simp [frobenius_def]⟩
  exact h2.to_finite (RingHom.FiniteType.of_comp_finiteType h1)

theorem exists_finset_sum_pow_mul_of_frobenius_finite {A : Type*} [CommRing A] [CharP A p] (hA : (frobenius A p).Finite) :
    ∃ s : Finset A, ∀ x : A, ∃ c : A → A, x = ∑ a ∈ s, c a ^ p * a := by
  letI := (frobenius A p).toAlgebra.toModule
  obtain ⟨s, hs⟩ : (⊤ : Submodule A A).FG := hA.fg_top
  refine ⟨s, fun x => ?_⟩
  have hx : x ∈ Submodule.span A (s : Set A) := hs ▸ Submodule.mem_top
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hx
  exact ⟨c, hc.symm⟩

theorem frobenius_finite_of_forall_eq_sum_pow_mul {A : Type*} [CommRing A] [CharP A p] {ι : Type*} (s : Finset ι) (g : ι → A)
    (h : ∀ x : A, ∃ c : ι → A, x = ∑ a ∈ s, c a ^ p * g a) : (frobenius A p).Finite := by
  classical
  letI := (frobenius A p).toAlgebra.toModule
  refine ⟨⟨s.image g, eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨c, rfl⟩ := h x
  refine Submodule.sum_mem _ fun a ha => ?_
  exact Submodule.smul_mem _ (c a) (Submodule.subset_span (by simp; exact ⟨a, ha, rfl⟩))

theorem exists_eq_pow_mul_algebraMap_of_isLocalization {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A) [IsLocalization M S] (x : S) :
    ∃ (a : A) (u : S) (m : M), u * algebraMap A S m = 1 ∧ x = u ^ p * algebraMap A S a := by
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  obtain ⟨u, hu⟩ := (IsLocalization.map_units S m).exists_left_inv
  refine ⟨a * m ^ (p - 1), u, m, hu, ?_⟩
  have h1 : IsLocalization.mk' S a m = u * algebraMap A S a := by
    have := IsLocalization.mk'_spec S a m
    calc _ = u * algebraMap A S m * IsLocalization.mk' S a m := by rw [hu, one_mul]
      _ = _ := by rw [← this]; ring
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  simp only [h1, map_mul, map_pow]
  rw [hq, Nat.add_sub_cancel]
  calc _ = (u * algebraMap A S m) ^ q * (u * algebraMap A S a) := by rw [hu, one_pow, one_mul]
    _ = _ := by ring

theorem frobenius_finite_of_isLocalization {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] [CharP A p] [CharP S p] (M : Submonoid A)
    [IsLocalization M S] (hA : (frobenius A p).Finite) : (frobenius S p).Finite := by
  obtain ⟨s, hs⟩ := exists_finset_sum_pow_mul_of_frobenius_finite hA
  refine frobenius_finite_of_forall_eq_sum_pow_mul s (algebraMap A S) fun x => ?_
  obtain ⟨a, u, -, -, rfl⟩ := exists_eq_pow_mul_algebraMap_of_isLocalization (p := p) M x
  obtain ⟨c, rfl⟩ := hs a
  refine ⟨fun a => u * algebraMap A S (c a), ?_⟩
  simp only [map_sum, map_mul, map_pow, Finset.mul_sum, mul_pow, mul_assoc]

theorem frobenius_finite_of_essFiniteType {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [CharP A p] [CharP B p] [Algebra.EssFiniteType A B]
    (hA : (frobenius A p).Finite) : (frobenius B p).Finite := by
  haveI : CharP (Algebra.EssFiniteType.subalgebra A B) p :=
    (Algebra.EssFiniteType.subalgebra A B).val.toRingHom.charP Subtype.val_injective p
  exact frobenius_finite_of_isLocalization (Algebra.EssFiniteType.submonoid A B)
    (frobenius_finite_of_finiteType (algebraMap A (Algebra.EssFiniteType.subalgebra A B)) (RingHom.finiteType_algebraMap.2 inferInstance) hA)

theorem frobenius_finite_of_isPBasis {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R}
    (ht : IsPBasis p t) : (frobenius R p).Finite :=
  frobenius_finite_of_forall_eq_sum_pow_mul Finset.univ (pMonomial p t) fun x => by
    obtain ⟨a, ha, -⟩ := ht x
    exact ⟨a, ha.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)⟩

theorem isPBasis_algebraMap_of_isLocalization {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] [CharP S p] (M : Submonoid A) [IsLocalization M S]
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → A} (ht : IsPBasis p t) : IsPBasis p (algebraMap A S ∘ t) := by
  classical
  have hp0 := hp.out.ne_zero
  refine ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (fun a ha I => ?_) fun x => ?_
  · obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite M a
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
    have h2 := congrArg (algebraMap A S) (PBasisComponents.isPIndependent_of_isPBasis p ht _ h1 I)
    rw [map_mul, hb, Algebra.smul_def, map_zero] at h2
    exact ((IsLocalization.map_units S m).mul_right_eq_zero).1 (((IsLocalization.map_units S n).mul_right_eq_zero).1 h2)
  · obtain ⟨a, u, -, -, rfl⟩ := exists_eq_pow_mul_algebraMap_of_isLocalization (p := p) M x
    obtain ⟨c, rfl, -⟩ := ht a
    refine ⟨fun I => u * algebraMap A S (c I), ?_⟩
    simp only [map_sum, map_mul, map_pow, ResiduePIndependence.map_pMonomial, Finset.mul_sum, mul_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem isPBasis_of_forall_eq_sum_pMonomial_mul_pow {R : Type u} [CommRing R] [CharP R p] [IsNoetherianRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {v t : ι → R} (hv : IsPBasis p v) (hs : ∀ f : R, ∃ a : (ι → Fin p) → R, f = ∑ I, pMonomial p t I * a I ^ p) :
    IsPBasis p t := by
  choose co hco huq using hv
  let Φ : ((ι → Fin p) → R) → R := fun a => ∑ I, pMonomial p t I * a I ^ p
  have hadd : ∀ (w : ι → R) (a b : (ι → Fin p) → R), ∑ I, pMonomial p w I * (a + b) I ^ p =
      ∑ I, pMonomial p w I * a I ^ p + ∑ I, pMonomial p w I * b I ^ p := fun w a b => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [Pi.add_apply, add_pow_char, mul_add]
  have hsm : ∀ (w : ι → R) (c : R) (a : (ι → Fin p) → R), ∑ I, pMonomial p w I * (c • a) I ^ p =
      c ^ p * ∑ I, pMonomial p w I * a I ^ p := fun w c a => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]; ring
  let Ψ : ((ι → Fin p) → R) →ₗ[R] ((ι → Fin p) → R) :=
    { toFun := fun a => co (Φ a)
      map_add' := fun a b => (huq _ _ (by beta_reduce; rw [hadd, ← hco, ← hco]; exact hadd t a b)).symm
      map_smul' := fun c a => (huq _ _ (by beta_reduce; rw [RingHom.id_apply, hsm, ← hco]; exact hsm t c a)).symm }
  have hsurj : Function.Surjective Ψ := fun b => by
    obtain ⟨a, ha⟩ := hs (∑ I, pMonomial p v I * b I ^ p)
    exact ⟨a, (huq _ _ ha.symm).symm⟩
  have hinj := IsNoetherian.injective_of_surjective_endomorphism Ψ hsurj
  refine ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (fun a ha I => ?_) hs
  have : Ψ a = Ψ 0 := by
    show co (Φ a) = co (Φ 0)
    congr 1
    simp [Φ, ha, hp.out.ne_zero]
  exact congrFun (hinj this) I

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness
