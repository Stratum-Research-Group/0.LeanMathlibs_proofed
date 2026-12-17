import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.HomogeneousComponentPoly
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ}

theorem homogeneousComponentPoly_neg (n : ℕ) (f : MvPowerSeries (Fin N) A) : homogeneousComponentPoly n (-f) = -homogeneousComponentPoly n f := by
  ext e
  simp only [coeff_homogeneousComponentPoly, MvPolynomial.coeff_neg, map_neg]
  split_ifs <;> simp

theorem homogeneousComponentPoly_sub (n : ℕ) (f g : MvPowerSeries (Fin N) A) :
    homogeneousComponentPoly n (f - g) = homogeneousComponentPoly n f - homogeneousComponentPoly n g := by
  rw [sub_eq_add_neg, homogeneousComponentPoly_add, homogeneousComponentPoly_neg, ← sub_eq_add_neg]

theorem homogeneousComponentPoly_mul_of_isHomogeneous (k : ℕ) (Z : MvPowerSeries (Fin N) A) {q : MvPolynomial (Fin N) A} {n : ℕ}
    (hq : q.IsHomogeneous n) :
    homogeneousComponentPoly k (Z * (q : MvPowerSeries (Fin N) A)) = if n ≤ k then homogeneousComponentPoly (k - n) Z * q else 0 := by
  classical
  ext e
  rw [coeff_homogeneousComponentPoly, MvPowerSeries.coeff_mul]
  split_ifs with h1 h2 h2
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_homogeneousComponentPoly, MvPolynomial.coeff_coe]
    by_cases h0 : MvPolynomial.coeff x.2 q = 0
    · rw [h0, mul_zero, mul_zero]
    · have hdeg : x.2.degree = n := by
        have := hq h0; rwa [Finsupp.degree_eq_weight_one]
      have hd : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [if_pos (by omega)]
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_coe]
    by_cases h0 : MvPolynomial.coeff x.2 q = 0
    · rw [h0, mul_zero]
    · have hdeg : x.2.degree = n := by
        have := hq h0; rwa [Finsupp.degree_eq_weight_one]
      have hd : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      omega
  · rw [MvPolynomial.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_homogeneousComponentPoly]
    by_cases h0 : MvPolynomial.coeff x.2 q = 0
    · rw [h0, mul_zero]
    · have hdeg : x.2.degree = n := by
        have := hq h0; rwa [Finsupp.degree_eq_weight_one]
      have hd : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [if_neg (by omega), zero_mul]
  · simp

theorem exists_ne_zero_mem_conductor_of_finite_integralClosure {R : Type u} [CommRing R] [IsDomain R]
    (hfin : Module.Finite R (integralClosure R (FractionRing R))) :
    ∃ c : R, c ≠ 0 ∧ ∀ z ∈ integralClosure R (FractionRing R),
      ∃ w : R, algebraMap R (FractionRing R) c * z = algebraMap R (FractionRing R) w := by
  classical
  obtain ⟨G, hG⟩ := hfin.fg_top
  have hd : ∀ g : integralClosure R (FractionRing R), ∃ u v : R, v ∈ nonZeroDivisors R ∧
      algebraMap R (FractionRing R) u / algebraMap R (FractionRing R) v = (g : FractionRing R) :=
    fun g => IsFractionRing.div_surjective (A := R) (g : FractionRing R)
  choose u v hv huv using hd
  refine ⟨∏ g ∈ G, v g, Finset.prod_ne_zero_iff.2 fun g _ => nonZeroDivisors.ne_zero (hv g), ?_⟩
  intro z hz
  have hzs : (⟨z, hz⟩ : integralClosure R (FractionRing R)) ∈ Submodule.span R (G : Set _) := by
    rw [hG]; trivial
  suffices h : ∀ z' : integralClosure R (FractionRing R), z' ∈ Submodule.span R (G : Set _) →
      ∃ w : R, algebraMap R (FractionRing R) (∏ g ∈ G, v g) * (z' : FractionRing R) =
        algebraMap R (FractionRing R) w from h _ hzs
  intro z' hz'
  induction hz' using Submodule.span_induction with
  | mem g hg =>
    refine ⟨u g * ∏ g' ∈ G.erase g, v g', ?_⟩
    rw [← Finset.mul_prod_erase G v hg, map_mul, map_mul, ← huv g, mul_comm (algebraMap R _ (v g)),
      mul_assoc, mul_div_cancel₀]
    · ring
    · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hv g)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w1, h1⟩ := hx
    obtain ⟨w2, h2⟩ := hy
    exact ⟨w1 + w2, by rw [Subalgebra.coe_add, mul_add, h1, h2, map_add]⟩
  | smul r x _ hx =>
    obtain ⟨w, hw⟩ := hx
    refine ⟨r * w, ?_⟩
    rw [Subalgebra.coe_smul, Algebra.smul_def, mul_left_comm, hw, map_mul]

section

variable [IsNoetherianRing A] {S : Type u} [CommRing S] [IsDomain S] [Algebra A S]
  (φ : MvPolynomial (Fin N) A →ₐ[A] S) (hφ : Function.Surjective φ)

noncomputable def mvPolynomialToGradedCompletion : MvPolynomial (Fin N) A →+* GradedCompletion A N (RingHom.ker φ.toRingHom) :=
  (Ideal.Quotient.mk _).comp MvPolynomial.coeToMvPowerSeries.ringHom

noncomputable def toGradedCompletion : S →+* GradedCompletion A N (RingHom.ker φ.toRingHom) :=
  (Ideal.Quotient.lift (RingHom.ker φ.toRingHom) (mvPolynomialToGradedCompletion φ) fun _ ha =>
    show mvPolynomialToGradedCompletion φ _ = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)).comp
    (RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hφ).symm.toRingHom

theorem toGradedCompletion_apply (q : MvPolynomial (Fin N) A) :
    toGradedCompletion φ hφ (φ q) = Ideal.Quotient.mk _ (q : MvPowerSeries (Fin N) A) := by
  have e := RingHom.quotientKerEquivOfSurjective_symm_apply (f := φ.toRingHom) hφ q
  simp only [toGradedCompletion, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  change Ideal.Quotient.lift _ _ _ ((RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hφ).symm
    (φ.toRingHom q)) = _
  rw [e]
  exact Ideal.Quotient.lift_mk _ _ _

theorem toGradedCompletion_injective (hhom : (RingHom.ker φ.toRingHom).IsHomogeneous
    (MvPolynomial.homogeneousSubmodule (Fin N) A)) : Function.Injective (toGradedCompletion φ hφ) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨q, rfl⟩ := hφ s
  rw [toGradedCompletion_apply, Ideal.Quotient.eq_zero_iff_mem] at hs
  have h := homogeneousComponentPoly_mem_of_mem_map _ hhom hs
  have hq : q ∈ RingHom.ker φ.toRingHom := by
    rw [← MvPolynomial.sum_homogeneousComponent q]
    exact Ideal.sum_mem _ fun n _ => by rw [← homogeneousComponentPoly_coe]; exact h n
  exact hq

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HomogeneousExpansion

attribute [local instance] MvPolynomial.gradedAlgebra

theorem integralClosureFiniteOfGradedCompletion_of_homogeneousFractions (hHomogeneousFractionsSpan : IntegralClosureSpannedByHomogeneousFractions.{u}) : IntegralClosureFiniteOfGradedCompletion.{u} := by
  intro A _ _ N S _ _ _ φ hφ hhom _ hfin
  classical
  set J := (RingHom.ker φ.toRingHom).map (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial (Fin N) A →+* MvPowerSeries (Fin N) A) with hJ
  obtain ⟨ĉ, hĉ0, hĉ⟩ := exists_ne_zero_mem_conductor_of_finite_integralClosure hfin
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective ĉ
  have hFJ : F ∉ (RingHom.ker φ.toRingHom).map (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial (Fin N) A →+* MvPowerSeries (Fin N) A) :=
    fun h => hĉ0 (Ideal.Quotient.eq_zero_iff_mem.2 h)
  obtain ⟨γ, hγ⟩ : ∃ γ, homogeneousComponentPoly γ F ∉ RingHom.ker φ.toRingHom := by
    by_contra h
    push Not at h
    exact hFJ (mem_map_coe_of_homogeneousComponentPoly_mem _ hhom h)
  have hc0 : φ (homogeneousComponentPoly γ F) ≠ 0 := fun h => hγ (by rw [RingHom.mem_ker]; exact h)
  have hθ := toGradedCompletion_injective φ hφ hhom
  have hinj : Function.Injective ((algebraMap (GradedCompletion A N (RingHom.ker φ.toRingHom))
      (FractionRing (GradedCompletion A N (RingHom.ker φ.toRingHom)))).comp (toGradedCompletion φ hφ)) :=
    (IsFractionRing.injective _ _).comp hθ
  let ψ : FractionRing S →+* FractionRing (GradedCompletion A N (RingHom.ker φ.toRingHom)) := IsFractionRing.lift hinj
  have hψ : ∀ s, ψ (algebraMap S (FractionRing S) s) =
      algebraMap (GradedCompletion A N (RingHom.ker φ.toRingHom)) _ (toGradedCompletion φ hφ s) :=
    fun s => IsFractionRing.lift_algebraMap hinj s
  have key : ∀ y ∈ {y : FractionRing S | IsIntegral S y ∧
      ∃ (m n : ℕ) (p q : MvPolynomial (Fin N) A), p.IsHomogeneous m ∧ q.IsHomogeneous n ∧ φ q ≠ 0 ∧
        y * algebraMap S (FractionRing S) (φ q) = algebraMap S (FractionRing S) (φ p)},
      ∃ w : S, algebraMap S (FractionRing S) (φ (homogeneousComponentPoly γ F)) * y = algebraMap S (FractionRing S) w := by
    rintro y ⟨hyint, m, n, p, q, hp, hq, hq0, hy⟩
    have hint : IsIntegral (GradedCompletion A N (RingHom.ker φ.toRingHom)) (ψ y) :=
      IsIntegral.map_of_comp_eq (toGradedCompletion φ hφ) ψ (by ext s; exact (hψ s).symm) hyint
    obtain ⟨w, hw⟩ := hĉ (ψ y) hint
    obtain ⟨Z, rfl⟩ := Ideal.Quotient.mk_surjective w
    have heq : Ideal.Quotient.mk ((RingHom.ker φ.toRingHom).map (MvPolynomial.coeToMvPowerSeries.ringHom :
        MvPolynomial (Fin N) A →+* MvPowerSeries (Fin N) A)) (F * (p : MvPowerSeries (Fin N) A)) =
        Ideal.Quotient.mk _ (Z * (q : MvPowerSeries (Fin N) A)) := by
      apply IsFractionRing.injective (GradedCompletion A N (RingHom.ker φ.toRingHom))
        (FractionRing (GradedCompletion A N (RingHom.ker φ.toRingHom)))
      have e1 : ψ y * algebraMap _ (FractionRing (GradedCompletion A N (RingHom.ker φ.toRingHom)))
          (Ideal.Quotient.mk J (q : MvPowerSeries (Fin N) A)) =
          algebraMap _ _ (Ideal.Quotient.mk J (p : MvPowerSeries (Fin N) A)) := by
        rw [← toGradedCompletion_apply φ hφ, ← toGradedCompletion_apply φ hφ, ← hψ, ← hψ, ← map_mul, hy]
      rw [map_mul, map_mul, map_mul, map_mul, ← e1, ← mul_assoc, hw]
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at heq
    have h1 := homogeneousComponentPoly_mem_of_mem_map _ hhom heq (γ + m)
    rw [homogeneousComponentPoly_sub, homogeneousComponentPoly_mul_of_isHomogeneous _ _ hp, homogeneousComponentPoly_mul_of_isHomogeneous _ _ hq, if_pos (by omega),
      Nat.add_sub_cancel] at h1
    have h2 : (if n ≤ γ + m then homogeneousComponentPoly (γ + m - n) Z * q else 0) =
        (if n ≤ γ + m then homogeneousComponentPoly (γ + m - n) Z else 0) * q := by
      split_ifs <;> simp
    rw [h2, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero] at h1
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    refine ⟨φ (if n ≤ γ + m then homogeneousComponentPoly (γ + m - n) Z else 0), ?_⟩
    have hq0' : algebraMap S (FractionRing S) (φ q) ≠ 0 :=
      fun h => hq0 (IsFractionRing.injective S (FractionRing S) (by rw [h, map_zero]))
    apply mul_right_cancel₀ hq0'
    rw [mul_assoc, hy, ← RingHom.map_mul (algebraMap S (FractionRing S)),
      ← RingHom.map_mul (algebraMap S (FractionRing S)), h1]
  have hall : ∀ x ∈ integralClosure S (FractionRing S), ∃ w : S,
      algebraMap S (FractionRing S) (φ (homogeneousComponentPoly γ F)) * x = algebraMap S (FractionRing S) w := by
    intro x hx
    have hspan := hHomogeneousFractionsSpan A N S φ hφ hhom x hx
    clear hx
    induction hspan using Submodule.span_induction with
    | mem y hy => exact key y hy
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨w1, h1⟩ := hx
      obtain ⟨w2, h2⟩ := hy
      exact ⟨w1 + w2, by rw [mul_add, h1, h2, map_add]⟩
    | smul r x _ hx =>
      obtain ⟨w, hw⟩ := hx
      exact ⟨r * w, by rw [Algebra.smul_def, mul_left_comm, hw, map_mul]⟩
  have : IsNoetherianRing S := isNoetherianRing_of_surjective _ S φ.toRingHom hφ
  choose W hW using hall
  let g : integralClosure S (FractionRing S) →ₗ[S] LinearMap.range (Algebra.linearMap S (FractionRing S)) :=
    { toFun := fun z => ⟨algebraMap S (FractionRing S) (φ (homogeneousComponentPoly γ F)) * z, W z z.2, (hW z z.2).symm⟩
      map_add' := fun a b => Subtype.ext (by simp [mul_add])
      map_smul' := fun r a => Subtype.ext (by
        change _ * ((r • a : integralClosure S (FractionRing S)) : FractionRing S) =
          r • (_ * (a : FractionRing S))
        rw [SetLike.val_smul, Algebra.smul_def, Algebra.smul_def]
        ring) }
  have hc0' : algebraMap S (FractionRing S) (φ (homogeneousComponentPoly γ F)) ≠ 0 :=
    fun h => hc0 (IsFractionRing.injective S (FractionRing S) (by rw [h, map_zero]))
  have hg : Function.Injective g := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (mul_left_cancel₀ hc0' this)
  exact Module.Finite.of_injective g hg

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
