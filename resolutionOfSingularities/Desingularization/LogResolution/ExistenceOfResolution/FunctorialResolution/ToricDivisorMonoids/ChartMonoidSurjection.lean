import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.UnitExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.ChartMonoidSurjection
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.exists_surjection_from_chart_monoid {p : ℕ} [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials.{u} p) (V : Scheme.{u}) (f : Γ(V, ⊤))
    {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
    (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ)
    (f' : K) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (hfA : f' ∈ A)
    (hrad : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f'}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α})
    (y : V) (P : Ideal A) (hP : P.IsPrime) (e' : V.presheaf.stalk y ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P)
    (hgf : ((e' (V.presheaf.germ ⊤ y trivial f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) : K) = f') :
    (∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) ∧
    ∃ φ : Multiplicative Q →* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y, Function.Surjective φ ∧ ∀ a b, φ a = φ b ↔
      ∃ c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) Q e, ∃ d ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.unitExponents (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) Q e,
        ((Multiplicative.toAdd a : Q) : Fin r → ℤ) + c = (Multiplicative.toAdd b : Q) + d := by
  obtain ⟨c1, c2, c3⟩ := hC K A Q e α f' hT hfA hrad (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) ⟨P, hP, rfl⟩
  refine ⟨fun q hq => (c1 q hq).1, ?_⟩
  let u : Q → V.presheaf.stalk y := fun q => e'.symm ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q, (c1 q q.2).1⟩
  have hu_mem : ∀ q : Q, Associates.mk (u q) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y := by
    intro q
    obtain ⟨n, h, hh, hn⟩ := (c1 q q.2).2
    show ∃ n : ℕ, _ ∣ Associates.mk _ ^ n
    refine ⟨n, ?_⟩
    rw [← Associates.mk_pow, Associates.mk_dvd_mk]
    refine ⟨e'.symm ⟨h, hh⟩, ?_⟩
    apply e'.injective
    rw [map_pow, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hgf, hn]
    rfl
  have hu0 : u 0 = 1 := by
    show e'.symm _ = 1
    rw [← map_one e'.symm]
    congr 1
    apply Subtype.ext
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e ((0 : Q) : Fin r → ℤ) = 1
    rw [ZeroMemClass.coe_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.monomial_zero]
  have hu_add : ∀ a b : Q, u (a + b) = u a * u b := by
    intro a b
    show e'.symm _ = e'.symm _ * e'.symm _
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e ((a + b : Q) : Fin r → ℤ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b
    rw [AddSubmonoid.coe_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.monomial_add]
  let φ : Multiplicative Q →* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f y :=
    { toFun := fun a => ⟨Associates.mk (u (Multiplicative.toAdd a)), hu_mem _⟩,
      map_one' := by
        apply Subtype.ext
        show Associates.mk (u (Multiplicative.toAdd 1)) = 1
        rw [toAdd_one, hu0, Associates.mk_one],
      map_mul' := fun a b => by
        apply Subtype.ext
        show Associates.mk (u (Multiplicative.toAdd (a * b))) =
          Associates.mk (u (Multiplicative.toAdd a)) * Associates.mk (u (Multiplicative.toAdd b))
        rw [toAdd_mul, hu_add, Associates.mk_mul_mk] }
  refine ⟨φ, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    obtain ⟨a, rfl⟩ := Associates.mk_surjective m
    obtain ⟨n, hn⟩ := hm
    rw [← Associates.mk_pow, Associates.mk_dvd_mk] at hn
    obtain ⟨b, hb⟩ := hn
    have hK : f' ^ n = ((e' a : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) : K) * ((e' b : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) : K) := by
      have := congrArg (fun z => ((e' z : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) : K)) hb
      simp only [map_pow, map_mul, SubmonoidClass.coe_pow, hgf] at this
      rw [this]; rfl
    obtain ⟨q, hq, w, hw, hwq⟩ := c2 ((e' a : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) : K) (e' a).2 ⟨n, _, (e' b).2, hK⟩
    refine ⟨Multiplicative.ofAdd ⟨q, hq⟩, Subtype.ext ?_⟩
    show Associates.mk (u ⟨q, hq⟩) = Associates.mk a
    rw [Associates.mk_eq_mk_iff_associated, ← e'.symm_apply_apply a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.associated_map_ringEquiv_iff e'.symm]
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.associated_iff_exists_unitIn_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) _ _).2 ⟨w, hw, hwq⟩).symm
  · intro a b
    rw [Subtype.ext_iff]
    show Associates.mk (u _) = Associates.mk (u _) ↔ _
    rw [Associates.mk_eq_mk_iff_associated, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.associated_map_ringEquiv_iff e'.symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.associated_iff_exists_unitIn_mul]
    have h3 := c3 _ (Multiplicative.toAdd a).2 _ (Multiplicative.toAdd b).2
    constructor
    · intro h
      obtain ⟨c, hc, d, hd, hcu, hdu, hcd⟩ := h3.1 h
      exact ⟨c, ⟨hc, hcu⟩, d, ⟨hd, hdu⟩, hcd⟩
    · rintro ⟨c, ⟨hc, hcu⟩, d, ⟨hd, hdu⟩, hcd⟩
      exact h3.2 ⟨c, hc, d, hd, hcu, hdu, hcd⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricDivisorMonoids.ChartMonoidSurjection
