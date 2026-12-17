import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.HomogeneousSingularLocusIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.PBasisRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FiberLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularityDescent
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
open LaurentPolynomial
open scoped LaurentPolynomial
universe u

namespace WeightCoaction

variable {A : Type u} [CommRing A]

theorem isRegularLocalRing_of_comap_C (q : Ideal A[T;T⁻¹]) [q.IsPrime] (h : IsRegularLocalRing (Localization.AtPrime (q.comap C))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let P := q.comap (algebraMap (Polynomial A) A[T;T⁻¹])
  have e : q.comap C = P.comap Polynomial.C := by
    ext a; simp [P, algebraMap_eq_toLaurent]
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_polynomial_of_comap P (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq e h)
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.powers (Polynomial.X : Polynomial A)) (Localization.AtPrime q) q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (Localization.AtPrime q)).toRingEquiv

theorem isRegularLocalRing_comap_C_of_isRegularLocalRing [IsNoetherianRing A] (q : Ideal A[T;T⁻¹]) [q.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime q)) :
    IsRegularLocalRing (Localization.AtPrime (q.comap C)) := by
  let _ : Algebra (Localization.AtPrime (q.comap C)) (Localization.AtPrime q) :=
    (Localization.localRingHom (q.comap C) q C rfl).toAlgebra
  have : IsScalarTower A (Localization.AtPrime (q.comap C)) (Localization.AtPrime q) :=
    .of_algebraMap_eq fun c => (Localization.localRingHom_to_map (q.comap C) q C rfl c).symm
  have : IsLocalHom (algebraMap (Localization.AtPrime (q.comap C)) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom (q.comap C) q C rfl
  have : Module.Flat A (Localization.AtPrime q) := Module.Flat.trans A A[T;T⁻¹] _
  have : Module.Flat (Localization.AtPrime (q.comap C)) (Localization.AtPrime q) :=
    (Module.flat_iff_of_isLocalization _ (q.comap C).primeCompl _).2 this
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.regularOfFlatLocalHom _ _ h

noncomputable def unitT (A : Type u) [CommRing A] : A[T;T⁻¹]ˣ := (isUnit_T (R := A) 1).unit

theorem unitT_zpow (n : ℤ) : ((unitT A ^ n : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = T n := by
  have h1 : ∀ m : ℕ, ((unitT A ^ m : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = T m := fun m => by simp [unitT, T_pow]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, h1]
  · rw [zpow_neg, zpow_natCast]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [h1, ← T_add, add_neg_cancel, T_zero])

theorem ringHom_ext {B : Type u} [CommRing B] {f g : A[T;T⁻¹] →+* B} (h1 : ∀ a, f (C a) = g (C a))
    (h2 : f (T 1) = g (T 1)) :
    f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A)) (Polynomial.ringHom_ext
    (fun a => by simpa [algebraMap_eq_toLaurent] using h1 a) (by simpa [algebraMap_eq_toLaurent] using h2))

theorem isRegularLocalRing_comap_C_of_comap_eval₂_inverse [IsNoetherianRing A] (ρ ρ' : A →+* A[T;T⁻¹]) (h : ∀ a, eval₂ ρ' (unitT A) (ρ a) = C a)
    (h' : ∀ a, eval₂ ρ (unitT A) (ρ' a) = C a) (q : Ideal A[T;T⁻¹]) [q.IsPrime]
    (hr : IsRegularLocalRing (Localization.AtPrime (q.comap ρ))) :
    IsRegularLocalRing (Localization.AtPrime (q.comap C)) := by
  let Φ : A[T;T⁻¹] ≃+* A[T;T⁻¹] := RingEquiv.ofRingHom (eval₂ ρ (unitT A)) (eval₂ ρ' (unitT A))
    (ringHom_ext (fun a => by simp [h']) (by simp [unitT])) (ringHom_ext (fun a => by simp [h]) (by simp [unitT]))
  have e : q.comap ρ = (q.comap Φ).comap C := by ext a; simp [Φ]
  have h1 := isRegularLocalRing_of_comap_C (q.comap Φ) (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq e hr)
  exact isRegularLocalRing_comap_C_of_isRegularLocalRing q (IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (q.comap Φ)) (Localization.AtPrime q) Φ (Φ.map_primeCompl_comap_eq q)))

open MvPolynomial in
noncomputable def weightCoaction {κ : Type u} [CommRing κ] {σ : Type} (w : σ → ℤ) (g : MvPolynomial σ κ →+* A) :
    MvPolynomial σ κ →+* A[T;T⁻¹] :=
  eval₂Hom (LaurentPolynomial.C.comp (g.comp MvPolynomial.C)) fun i => LaurentPolynomial.C (g (X i)) * T (w i)

section
variable {κ : Type u} [CommRing κ] {σ : Type} (w : σ → ℤ) (g : MvPolynomial σ κ →+* A)

theorem weightCoaction_monomial (m : σ →₀ ℕ) (a : κ) :
    weightCoaction w g (MvPolynomial.monomial m a) = C (g (MvPolynomial.monomial m a)) * T (Finsupp.weight w m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [weightCoaction]
  | add m m' h h' =>
    have e : ∀ m', weightCoaction w g (MvPolynomial.monomial m' 1) =
        C (g (MvPolynomial.monomial m' 1)) * T (Finsupp.weight w m') :=
      fun m' => by
        induction m' using Finsupp.induction_linear with
        | zero => simp [weightCoaction]
        | add x y hx hy =>
          rw [← mul_one (1 : κ), ← MvPolynomial.monomial_mul, map_mul, hx, hy, map_mul, map_mul, map_add, T_add]
          ring
        | single i n =>
          rw [← MvPolynomial.X_pow_eq_monomial, map_pow, map_pow, map_pow, Finsupp.weight_single, nsmul_eq_mul,
            ← T_pow, ← mul_pow]
          simp [weightCoaction]
    rw [← mul_one a, ← MvPolynomial.monomial_mul, map_mul, h, e, map_mul, map_mul, map_add, T_add]
    ring
  | single i n =>
    rw [← MvPolynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      Finsupp.weight_single, nsmul_eq_mul, ← T_pow, mul_assoc, ← mul_pow]
    simp [weightCoaction]

theorem weightCoaction_coeff (y : MvPolynomial σ κ) (e : ℤ) :
    (weightCoaction w g y).coeff e = g (MvPolynomial.weightedHomogeneousComponent w e y) := by
  induction y using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [weightCoaction_monomial, ← single_eq_C_mul_T, MvPolynomial.weightedHomogeneousComponent_of_mem
      (MvPolynomial.isWeightedHomogeneous_monomial w m a rfl), AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : Finsupp.weight w m = e
    · simp [h]
    · simp [h, Ne.symm h]
  | add x y hx hy => simp [hx, hy]

end

open MvPolynomial in
theorem weightedHomogeneousComponent_mem_of_not_isRegularLocalRing {κ : Type u} [Field κ] {σ : Type} [Finite σ] (w : σ → ℤ) (I : Ideal (MvPolynomial σ κ)) {ι : Type}
    (f : ι → MvPolynomial σ κ) (hI : I = Ideal.span (Set.range f))
    (hf : ∀ k, ∃ e, IsWeightedHomogeneous w (f k) e)
    {y : MvPolynomial σ κ} (hy : ∀ (q : Ideal (MvPolynomial σ κ ⧸ I)) [q.IsPrime],
      ¬ IsRegularLocalRing (Localization.AtPrime q) → Ideal.Quotient.mk I y ∈ q) (e : ℤ)
    (q : Ideal (MvPolynomial σ κ ⧸ I)) [q.IsPrime] (hq : ¬ IsRegularLocalRing (Localization.AtPrime q)) :
    Ideal.Quotient.mk I (weightedHomogeneousComponent w e y) ∈ q := by
  have hk : ∀ w : σ → ℤ, (∀ k, ∃ e, IsWeightedHomogeneous w (f k) e) →
      ∀ a ∈ I, weightCoaction w (Ideal.Quotient.mk I) a = 0 :=
    fun w hw a ha => by
      refine (Ideal.span_le (I := RingHom.ker (weightCoaction w (Ideal.Quotient.mk I)))).2 ?_ (hI ▸ ha)
      rintro _ ⟨k, rfl⟩
      obtain ⟨d, hd⟩ := hw k
      show weightCoaction w _ (f k) = 0
      ext n
      rw [weightCoaction_coeff, weightedHomogeneousComponent_of_mem hd]
      split_ifs
      · simpa using Ideal.Quotient.eq_zero_iff_mem.2 (hI ▸ Ideal.subset_span ⟨k, rfl⟩)
      · simp
  have hf' : ∀ k, ∃ e, IsWeightedHomogeneous (-w) (f k) e := fun k => by
    obtain ⟨d, hd⟩ := hf k
    refine ⟨-d, fun m hm => ?_⟩
    rw [← hd hm]; simp [Finsupp.weight_apply, Finsupp.sum]
  let ρ := Ideal.Quotient.lift I _ (hk w hf)
  let ρ' := Ideal.Quotient.lift I _ (hk (-w) hf')
  have inv : ∀ (w w' : σ → ℤ) h h', w + w' = 0 → ∀ a,
      LaurentPolynomial.eval₂ (Ideal.Quotient.lift I _ (hk w' h')) (unitT _)
        (Ideal.Quotient.lift I _ (hk w h) a) = LaurentPolynomial.C a := fun w w' h h' hw a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [Ideal.Quotient.lift_mk, weightCoaction_monomial, eval₂_C_mul_T, Ideal.Quotient.lift_mk, weightCoaction_monomial, unitT_zpow,
        mul_assoc, ← T_add]
      have : Finsupp.weight w' m + Finsupp.weight w m = 0 := by
        rw [eq_neg_of_add_eq_zero_right hw]; simp [Finsupp.weight_apply, Finsupp.sum]
      rw [this, T_zero, mul_one]
    | add x y hx hy => simp only [RingHom.map_add, hx, hy]
  let θ := LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (Ideal.Quotient.mk q))
    (unitT ((MvPolynomial σ κ ⧸ I) ⧸ q))
  have : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
  have e1 : (RingHom.ker θ).comap LaurentPolynomial.C = q := by
    ext a
    rw [Ideal.mem_comap, RingHom.mem_ker, LaurentPolynomial.eval₂_C, ← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => by simpa using congrArg (fun z => z.coeff 0) h, fun h => by simp [h]⟩
  have h2 := hy ((RingHom.ker θ).comap ρ) fun hr => hq (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq e1
    (isRegularLocalRing_comap_C_of_comap_eval₂_inverse ρ ρ' (inv w (-w) hf hf' (by simp)) (inv (-w) w hf' hf (by simp)) _ hr))
  have e2 : θ.comp (weightCoaction w (Ideal.Quotient.mk I)) = weightCoaction w ((Ideal.Quotient.mk q).comp (Ideal.Quotient.mk I)) :=
    MvPolynomial.ringHom_ext (fun a => by simp [θ, weightCoaction]) fun i => by simp [θ, weightCoaction, unitT_zpow]
  have h3 : weightCoaction w ((Ideal.Quotient.mk q).comp (Ideal.Quotient.mk I)) y = 0 := e2 ▸ h2
  have h4 := weightCoaction_coeff w ((Ideal.Quotient.mk q).comp (Ideal.Quotient.mk I)) y e
  rw [h3] at h4
  exact Ideal.Quotient.eq_zero_iff_mem.1 h4.symm

end WeightCoaction

open MvPolynomial in
theorem existsHomogeneousSingularLocusIdeal (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (hF : (frobenius κ p).Finite) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart.ExistsHomogeneousSingularLocusIdeal κ := by
  classical
  intro σ _ n c w f d1 hf _
  let I := Ideal.span (Set.range f)
  let π := Ideal.Quotient.mk I
  let Z := {q : PrimeSpectrum (MvPolynomial σ κ ⧸ I) | IsRegularLocalRing (Localization.AtPrime q.asIdeal)}ᶜ
  have hJ : ∀ y, y ∈ (PrimeSpectrum.vanishingIdeal Z).comap π ↔
      ∀ (q : Ideal (MvPolynomial σ κ ⧸ I)) [q.IsPrime],
      ¬ IsRegularLocalRing (Localization.AtPrime q) → π y ∈ q := fun y => by
    rw [Ideal.mem_comap, PrimeSpectrum.mem_vanishingIdeal]
    exact ⟨fun h q hq hr => h ⟨q, hq⟩ hr, fun h q hq => h q.asIdeal hq⟩
  refine ⟨(PrimeSpectrum.vanishingIdeal Z).comap π, fun y hy e => ?_, fun P _ hP _ => ?_⟩
  · have key : ∀ S : Finset (Fin n), ∃ z ∈ (PrimeSpectrum.vanishingIdeal Z).comap π, ∀ m,
        coeff m z = if ∀ j ∈ S, Finsupp.weight w m j = e j then coeff m y else 0 := fun S => by
      induction S using Finset.induction_on with
      | empty => exact ⟨y, hy, by simp⟩
      | insert j S _ ih =>
        obtain ⟨z, hz, hc⟩ := ih
        have hw : ∀ m, Finsupp.weight (fun i => w i j) m = Finsupp.weight w m j := fun m => by
          simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun x _ =>
            (map_nsmul (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) j) (m x) (w x)).symm
        refine ⟨weightedHomogeneousComponent (fun i => w i j) (e j) z, (hJ _).2 fun q _ hq =>
          WeightCoaction.weightedHomogeneousComponent_mem_of_not_isRegularLocalRing _ I f rfl (fun k => ?_) ((hJ z).1 hz) _ q hq, fun m => ?_⟩
        · obtain ⟨d, hd⟩ := hf k
          exact ⟨d j, fun m hm => by rw [hw, hd hm]⟩
        · rw [coeff_weightedHomogeneousComponent, hw, hc]
          by_cases h : Finsupp.weight w m j = e j <;> simp [h]
    obtain ⟨z, hz, hc⟩ := key Finset.univ
    convert hz using 1
    ext m
    rw [coeff_weightedHomogeneousComponent, hc]
    simp [_root_.funext_iff]
  · have hIP : I ≤ P := Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hP k)
    have : (P.map π).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have : Nontrivial (MvPolynomial σ κ ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.2 fun h => Ideal.IsPrime.ne_top ‹P.IsPrime› (top_le_iff.1 (h ▸ hIP))
    have : CharP (MvPolynomial σ κ ⧸ I) p := charP_of_injective_algebraMap (algebraMap κ _).injective p
    have hZ : IsClosed Z := (GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.isOpen_regularLocus_of_frobenius_finite (GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.frobenius_finite_of_finiteType (algebraMap κ _)
      (RingHom.finiteType_algebraMap.2 inferInstance) hF)).isClosed_compl
    have hc : (P.map π).comap π = P := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        sup_eq_left.2 hIP]
    have h1 : (PrimeSpectrum.vanishingIdeal Z).comap π ≤ P ↔
        (⟨P.map π, inferInstance⟩ : PrimeSpectrum _) ∈ Z := by
      conv_rhs => rw [← hZ.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      rw [PrimeSpectrum.mem_zeroLocus,
        SetLike.coe_subset_coe, ← Ideal.comap_le_comap_iff_of_surjective π Ideal.Quotient.mk_surjective, hc]
    rw [h1]
    have E := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.FormalFiber.localizationQuotientKerEquiv π Ideal.Quotient.mk_surjective (P.map π)
    generalize_proofs at E
    have hs : ∀ (Q : Ideal (MvPolynomial σ κ)) [Q.IsPrime], Q = P →
        ((Localization.AtPrime Q ⧸ (RingHom.ker π).map (algebraMap _ (Localization.AtPrime Q))) ≃+*
          Localization.AtPrime (P.map π)) → (IsRegularLocalRing (Localization.AtPrime (P.map π)) ↔
        IsRegularLocalRing (Localization.AtPrime P ⧸
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange fun k => algebraMap _ (Localization.AtPrime P) (f k))) := by
      rintro Q _ rfl E
      have e : (RingHom.ker π).map (algebraMap _ (Localization.AtPrime Q)) =
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange fun k => algebraMap _ (Localization.AtPrime Q) (f k) := by
        rw [Ideal.mk_ker, Ideal.map_span, ← Set.range_comp]; rfl
      exact ⟨fun _ => .of_ringEquiv (E.symm.trans (Ideal.quotEquivOfEq e)),
        fun _ => .of_ringEquiv ((Ideal.quotEquivOfEq e).symm.trans E)⟩
    exact not_congr (hs _ hc E)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
