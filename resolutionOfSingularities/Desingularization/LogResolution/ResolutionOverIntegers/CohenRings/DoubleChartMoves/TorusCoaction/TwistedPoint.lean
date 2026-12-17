import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TorusCoactionPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryTube
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace TwistedTorusPoint

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {k K : Type u} [CommRing k] [Field K] [Algebra k K] {nt : ℕ} {t : Fin nt → k} {r : ℕ}

noncomputable def coeffToFractionRing (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (r : ℕ) : MvPolynomial (Fin r) P.R →+* FractionRing (MvPolynomial (Fin r) K) :=
  (algebraMap (MvPolynomial (Fin r) K) _).comp (MvPolynomial.map P.R.val.toRingHom)

noncomputable def evalAtUnits (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (e : Fin r → (UntiltField Vp P.ξ)ˣ) : MvPolynomial (Fin r) P.R →+* UntiltField Vp P.ξ :=
  MvPolynomial.eval₂Hom P.η (fun m => (e m : UntiltField Vp P.ξ))

def IsFractionPresentation (c : K →ₐ[k] FractionRing (MvPolynomial (Fin r) K)) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (e : Fin r → (UntiltField Vp P.ξ)ˣ) (x : K)
    (F G : MvPolynomial (Fin r) P.R) : Prop :=
  evalAtUnits P e G ≠ 0 ∧ c x * coeffToFractionRing P r G = coeffToFractionRing P r F

theorem coeffToFractionRing_injective (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) : Function.Injective (coeffToFractionRing P r) :=
  (IsFractionRing.injective (MvPolynomial (Fin r) K) _).comp (MvPolynomial.map_injective _ Subtype.val_injective)

theorem coeffToFractionRing_C (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (y : P.R) :
    coeffToFractionRing P r (MvPolynomial.C y) = algebraMap K (FractionRing (MvPolynomial (Fin r) K)) (y : K) := by
  rw [coeffToFractionRing, RingHom.comp_apply, MvPolynomial.map_C, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin r) K)
    (FractionRing (MvPolynomial (Fin r) K)), MvPolynomial.algebraMap_eq]
  rfl

theorem coeffToFractionRing_X (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (m : Fin r) :
    coeffToFractionRing P r (MvPolynomial.X m) = algebraMap (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K)) (MvPolynomial.X m) := by
  rw [coeffToFractionRing, RingHom.comp_apply, MvPolynomial.map_X]

theorem evalAtUnits_C (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (e : Fin r → (UntiltField Vp P.ξ)ˣ) (y : P.R) : evalAtUnits P e (MvPolynomial.C y) = P.η y := by
  rw [evalAtUnits, MvPolynomial.eval₂Hom_C]

theorem evalAtUnits_X (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (e : Fin r → (UntiltField Vp P.ξ)ˣ) (m : Fin r) : evalAtUnits P e (MvPolynomial.X m) = (e m : UntiltField Vp P.ξ) := by
  rw [evalAtUnits, MvPolynomial.eval₂Hom_X']

variable {c : K →ₐ[k] FractionRing (MvPolynomial (Fin r) K)} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t} {e : Fin r → (UntiltField Vp P.ξ)ˣ}

theorem evalAtUnits_mul_eq_of_isFractionPresentation {x : K} {F G F' G'} (h1 : IsFractionPresentation c P e x F G) (h2 : IsFractionPresentation c P e x F' G') :
    evalAtUnits P e F * evalAtUnits P e G' = evalAtUnits P e F' * evalAtUnits P e G := by
  have : F * G' = F' * G := coeffToFractionRing_injective P (by rw [map_mul, map_mul, ← h1.2, ← h2.2]; ring)
  rw [← map_mul, ← map_mul, this]

section
variable [IsDomain (UntiltRing Vp P.ξ)]

theorem isFractionPresentation_mul {x y : K} {F G F' G'} (h : IsFractionPresentation c P e x F G) (h' : IsFractionPresentation c P e y F' G') :
    IsFractionPresentation c P e (x * y) (F * F') (G * G') :=
  ⟨by rw [map_mul]; exact mul_ne_zero h.1 h'.1, by rw [map_mul, map_mul, map_mul, ← h.2, ← h'.2]; ring⟩

theorem isFractionPresentation_add {x y : K} {F G F' G'} (h : IsFractionPresentation c P e x F G) (h' : IsFractionPresentation c P e y F' G') :
    IsFractionPresentation c P e (x + y) (F * G' + F' * G) (G * G') :=
  ⟨by rw [map_mul]; exact mul_ne_zero h.1 h'.1, by
    rw [map_add, map_add, map_mul, map_mul, map_mul, ← h.2, ← h'.2]; ring⟩

theorem isFractionPresentation_algebraMap (a : k) : IsFractionPresentation c P e (algebraMap k K a) (MvPolynomial.C (algebraMap k P.R a)) 1 := by
  refine ⟨by rw [map_one]; exact one_ne_zero, ?_⟩
  rw [map_one, mul_one, coeffToFractionRing_C, AlgHom.commutes, Subalgebra.coe_algebraMap,
    ← IsScalarTower.algebraMap_apply]

theorem isFractionPresentation_zero : IsFractionPresentation c P e 0 0 1 :=
  ⟨by rw [map_one]; exact one_ne_zero, by rw [map_zero, map_zero, zero_mul]⟩

theorem isFractionPresentation_one : IsFractionPresentation c P e 1 1 1 :=
  ⟨by rw [map_one]; exact one_ne_zero, by rw [map_one, map_one, one_mul]⟩

def twistedSupport (c : K →ₐ[k] FractionRing (MvPolynomial (Fin r) K)) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (e : Fin r → (UntiltField Vp P.ξ)ˣ)
    [IsDomain (UntiltRing Vp P.ξ)] : Subalgebra k K where
  carrier := {x | ∃ F G, IsFractionPresentation c P e x F G}
  mul_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, isFractionPresentation_mul h h'⟩
  add_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => ⟨_, _, isFractionPresentation_add h h'⟩
  algebraMap_mem' a := ⟨_, _, isFractionPresentation_algebraMap a⟩

theorem mem_twistedSupport_iff {x : K} : x ∈ twistedSupport c P e ↔ ∃ F G, IsFractionPresentation c P e x F G := Iff.rfl

noncomputable def twistedValue (x : twistedSupport c P e) : UntiltField Vp P.ξ :=
  evalAtUnits P e (Classical.choose (mem_twistedSupport_iff.1 x.2)) / evalAtUnits P e (Classical.choose (Classical.choose_spec (mem_twistedSupport_iff.1 x.2)))

theorem twistedValue_eq_of_isFractionPresentation (x : twistedSupport c P e) (F G) (h : IsFractionPresentation c P e x F G) : twistedValue x = evalAtUnits P e F / evalAtUnits P e G := by
  have hs := Classical.choose_spec (Classical.choose_spec (mem_twistedSupport_iff.1 x.2))
  rw [twistedValue, div_eq_div_iff hs.1 h.1]
  exact evalAtUnits_mul_eq_of_isFractionPresentation hs h

noncomputable def twistedValueHom : twistedSupport c P e →+* UntiltField Vp P.ξ where
  toFun := twistedValue
  map_one' := by rw [twistedValue_eq_of_isFractionPresentation 1 1 1 isFractionPresentation_one, div_self (by rw [map_one]; exact one_ne_zero)]
  map_zero' := by rw [twistedValue_eq_of_isFractionPresentation 0 0 1 isFractionPresentation_zero, map_zero, zero_div]
  map_mul' x y := by
    obtain ⟨F, G, h⟩ := mem_twistedSupport_iff.1 x.2
    obtain ⟨F', G', h'⟩ := mem_twistedSupport_iff.1 y.2
    rw [twistedValue_eq_of_isFractionPresentation x F G h, twistedValue_eq_of_isFractionPresentation y F' G' h', twistedValue_eq_of_isFractionPresentation (x * y) _ _ (isFractionPresentation_mul h h'), map_mul, map_mul, div_mul_div_comm]
  map_add' x y := by
    obtain ⟨F, G, h⟩ := mem_twistedSupport_iff.1 x.2
    obtain ⟨F', G', h'⟩ := mem_twistedSupport_iff.1 y.2
    rw [twistedValue_eq_of_isFractionPresentation x F G h, twistedValue_eq_of_isFractionPresentation y F' G' h', twistedValue_eq_of_isFractionPresentation (x + y) _ _ (isFractionPresentation_add h h'), div_add_div _ _ h.1 h'.1,
      map_add, map_mul, map_mul, map_mul]
    congr 1; ring

theorem twistedValueHom_eq_of_isFractionPresentation (x : twistedSupport c P e) (F G) (h : IsFractionPresentation c P e x F G) : twistedValueHom x = evalAtUnits P e F / evalAtUnits P e G := twistedValue_eq_of_isFractionPresentation x F G h

theorem twistedValueHom_algebraMap (a : k) : twistedValueHom (algebraMap k (twistedSupport c P e) a) = P.η (algebraMap k P.R a) := by
  rw [twistedValueHom_eq_of_isFractionPresentation _ _ _ (isFractionPresentation_algebraMap a), evalAtUnits_C, map_one, div_one]

theorem twistedValueHom_eq_zero_iff (x : twistedSupport c P e) : twistedValueHom x = 0 ↔ ¬ IsUnitIn (twistedSupport c P e) (x : K) := by
  constructor
  · rintro h0 ⟨-, hx0, hinv⟩
    have h1 : x * ⟨(x : K)⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have := congrArg twistedValueHom h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  · intro hU
    by_contra hne
    apply hU
    obtain ⟨F, G, h⟩ := mem_twistedSupport_iff.1 x.2
    have hF : evalAtUnits P e F ≠ 0 := by
      intro hF; apply hne; rw [twistedValueHom_eq_of_isFractionPresentation x F G h, hF, zero_div]
    have hx0 : (x : K) ≠ 0 := by
      intro hx; apply hne
      have : x = 0 := Subtype.ext hx
      rw [this, map_zero]
    refine ⟨x.2, hx0, mem_twistedSupport_iff.2 ⟨G, F, hF, ?_⟩⟩
    rw [map_inv₀, ← h.2, inv_mul_cancel_left₀ ((map_ne_zero c).2 hx0)]

noncomputable def twistedPoint (c : K →ₐ[k] FractionRing (MvPolynomial (Fin r) K)) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (e : Fin r → (UntiltField Vp P.ξ)ˣ)
    [IsDomain (UntiltRing Vp P.ξ)] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t where
  ξ := P.ξ
  dist := P.dist
  R := twistedSupport c P e
  η := twistedValueHom
  ker := twistedValueHom_eq_zero_iff
  adm i := by rw [twistedValueHom_algebraMap]; exact P.adm i
  bdd a := by rw [twistedValueHom_algebraMap]; exact P.bdd a

end

theorem mem_support_of_mul_coeffToFractionRing_eq {x : K} {F G : MvPolynomial (Fin r) P.R} (hG : evalAtUnits P e G ≠ 0)
    (h : algebraMap K (FractionRing (MvPolynomial (Fin r) K)) x * coeffToFractionRing P r G = coeffToFractionRing P r F) : x ∈ P.R := by
  have h2 : MvPolynomial.C x * MvPolynomial.map P.R.val.toRingHom G = MvPolynomial.map P.R.val.toRingHom F := by
    apply IsFractionRing.injective (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K))
    rw [map_mul, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact h
  obtain ⟨d, hd⟩ : ∃ d, P.η (G.coeff d) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hG
    rw [evalAtUnits, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    exact Finset.sum_eq_zero (fun d _ => by rw [hall d, zero_mul])
  have hU : IsUnitIn P.R ((G.coeff d : P.R) : K) := by
    by_contra hn; exact hd ((P.ker _).2 hn)
  have hc : x * ((G.coeff d : P.R) : K) = ((F.coeff d : P.R) : K) := by
    have := congrArg (MvPolynomial.coeff d) h2
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map] at this
    exact this
  have hx : x = ((F.coeff d : P.R) : K) * ((G.coeff d : P.R) : K)⁻¹ := by
    rw [← hc, mul_inv_cancel_right₀ hU.2.1]
  rw [hx]; exact P.R.mul_mem (F.coeff d).2 hU.2.2

theorem zpow_mul_pow_toNat_neg {F : Type*} [Field F] {z : F} (hz : z ≠ 0) (v : ℤ) : z ^ v * z ^ (-v).toNat = z ^ v.toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz]; congr 1; omega

theorem algebraMap_X_ne_zero (m : Fin r) :
    algebraMap (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K)) (MvPolynomial.X m) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero m)

end TwistedTorusPoint

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.TwistedTorusPoint in
theorem existsTwistedUntiltPoint {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) :
    ExistsTwistedUntiltPoint Vp := by
  intro k K _ _ _ mt t r c P e
  have := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist).2.1
  refine ⟨twistedPoint c P e, rfl, ?_, ?_⟩
  · intro x hcx
    have hgood : ∀ hx : x ∈ P.R, IsFractionPresentation c P e x (MvPolynomial.C ⟨x, hx⟩) 1 := fun hx =>
      ⟨by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one, hcx, coeffToFractionRing_C]⟩
    refine ⟨⟨fun hm => ?_, fun hx => mem_twistedSupport_iff.2 ⟨_, _, hgood hx⟩⟩, fun hx hx' => ?_⟩
    · obtain ⟨F, G, h⟩ := mem_twistedSupport_iff.1 hm
      exact mem_support_of_mul_coeffToFractionRing_eq h.1 (by rw [← hcx]; exact h.2)
    · show twistedValueHom ⟨x, hx⟩ = _
      rw [twistedValueHom_eq_of_isFractionPresentation _ _ _ (hgood hx'), evalAtUnits_C, map_one, div_one]
  · intro x v hx hcx
    have hgood : IsFractionPresentation c P e x (MvPolynomial.C ⟨x, hx⟩ * ∏ m, MvPolynomial.X m ^ (v m).toNat)
        (∏ m, MvPolynomial.X m ^ (-v m).toNat) := by
      refine ⟨?_, ?_⟩
      · rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 (fun m _ => by rw [map_pow, evalAtUnits_X]; exact pow_ne_zero _ (e m).ne_zero)
      · rw [hcx, map_mul, map_prod, map_prod, coeffToFractionRing_C]
        simp only [map_pow, coeffToFractionRing_X]
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl (fun m _ => zpow_mul_pow_toNat_neg (algebraMap_X_ne_zero m) (v m))
    refine ⟨mem_twistedSupport_iff.2 ⟨_, _, hgood⟩, ?_⟩
    show twistedValueHom ⟨x, _⟩ = _
    rw [twistedValueHom_eq_of_isFractionPresentation _ _ _ hgood, map_mul, evalAtUnits_C, map_prod, map_prod]
    simp only [map_pow, evalAtUnits_X]
    rw [mul_div_assoc, Units.coe_prod]
    congr 1
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun m _ => ?_)
    rw [Units.val_zpow_eq_zpow_val, div_eq_iff (pow_ne_zero _ (e m).ne_zero)]
    exact (zpow_mul_pow_toNat_neg (e m).ne_zero (v m)).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
