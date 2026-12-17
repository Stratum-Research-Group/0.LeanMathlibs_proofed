import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

@[instance_reducible] noncomputable def algebraMonoidAlgebra (T : ToroidalChart p A Q e α) : Algebra (AddMonoidAlgebra k Q) T.S :=
  ((algebraMap (ToricPolynomialRing k Q T.c) T.S).comp MvPolynomial.C).toAlgebra

attribute [local instance] algebraMonoidAlgebra

theorem monomial_eq_algebraMap_toricMonomial (T : ToroidalChart p A Q e α) (q : Q) :
    monomial k Q T.S q = algebraMap (ToricPolynomialRing k Q T.c) T.S (toricMonomial k Q T.c q) := rfl

theorem const_eq_algebraMap_toricConst (T : ToroidalChart p A Q e α) (a : k) :
    const k Q T.S a = algebraMap (ToricPolynomialRing k Q T.c) T.S (toricConst k Q T.c a) := rfl

theorem evalHom_mem (T : ToroidalChart p A Q e α) (s : T.S) : T.σ s ∈ A := by
  have h : T.σ s ∈ Set.range T.σ := ⟨s, rfl⟩
  rw [T.range] at h
  exact h

noncomputable def chartMapRestrict (T : ToroidalChart p A Q e α) : T.S →+* A := T.σ.codRestrict A (evalHom_mem T)

@[simp] theorem coe_chartMapRestrict (T : ToroidalChart p A Q e α) (s : T.S) : ((chartMapRestrict T s : A) : K) = T.σ s := rfl

noncomputable def comapPrime (T : ToroidalChart p A Q e α) (P : Ideal A) : Ideal T.S := P.comap (chartMapRestrict T)

instance instIsPrimeComapPrime (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] : (comapPrime T P).IsPrime :=
  Ideal.comap_isPrime _ _

def chartEquation (T : ToroidalChart p A Q e α) : T.S := (p : T.S) - T.G

theorem evalHom_chartEquation (T : ToroidalChart p A Q e α) : T.σ (chartEquation T) = 0 := by
  have h : chartEquation T ∈ RingHom.ker T.σ := by
    rw [T.ker]
    exact Ideal.mem_span_singleton_self _
  exact h

theorem evalHom_ne_zero_of_mem_primeCompl (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (s : T.S)
    (hs : s ∈ (comapPrime T P).primeCompl) : T.σ s ≠ 0 := by
  intro h
  apply hs
  show chartMapRestrict T s ∈ P
  have h0 : chartMapRestrict T s = 0 := Subtype.ext h
  rw [h0]
  exact P.zero_mem

noncomputable def localizationLift (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] : LocalizationAt (comapPrime T P) →+* K :=
  IsLocalization.lift (M := (comapPrime T P).primeCompl) (S := Localization.AtPrime (comapPrime T P)) (g := T.σ)
    (fun s => (evalHom_ne_zero_of_mem_primeCompl T P s s.2).isUnit)

theorem localizationLift_algebraMap (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (s : T.S) :
    localizationLift T P (algebraMap T.S (LocalizationAt (comapPrime T P)) s) = T.σ s :=
  IsLocalization.lift_eq _ _

noncomputable def quotientLift (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] : LocalizationQuotient (comapPrime T P) (chartEquation T) →+* K :=
  Ideal.Quotient.lift _ (localizationLift T P) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, localizationLift_algebraMap, evalHom_chartEquation, mul_zero])

theorem quotientLift_mk (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (x : LocalizationAt (comapPrime T P)) :
    quotientLift T P (Ideal.Quotient.mk _ x) = localizationLift T P x := rfl

theorem localizationLift_mk_eq_evalHom_mul_inv (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (a : T.S) (s : (comapPrime T P).primeCompl) :
    localizationLift T P (IsLocalization.mk' (Localization.AtPrime (comapPrime T P)) a s) = T.σ a * (T.σ s)⁻¹ := by
  have h := congrArg (localizationLift T P) (IsLocalization.mk'_spec (Localization.AtPrime (comapPrime T P)) a s)
  rw [map_mul, localizationLift_algebraMap, localizationLift_algebraMap] at h
  rw [← h, mul_assoc, mul_inv_cancel₀ (evalHom_ne_zero_of_mem_primeCompl T P s s.2), mul_one]

theorem quotientLift_injective (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] : Function.Injective (quotientLift T P) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (comapPrime T P).primeCompl y
  rw [quotientLift_mk, localizationLift_mk_eq_evalHom_mul_inv] at hx
  have ha : T.σ a = 0 := by
    rcases mul_eq_zero.1 hx with h | h
    · exact h
    · exact absurd (inv_eq_zero.1 h) (evalHom_ne_zero_of_mem_primeCompl T P s s.2)
  have ha' : a ∈ RingHom.ker T.σ := ha
  rw [T.ker] at ha'
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
  rw [Ideal.Quotient.eq_zero_iff_mem]
  show IsLocalization.mk' (Localization.AtPrime (comapPrime T P)) (c * chartEquation T) s ∈ _
  rw [mul_comm, ← IsLocalization.mul_mk'_eq_mk'_of_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem quotientLift_mem_localizationAt (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (o : LocalizationQuotient (comapPrime T P) (chartEquation T)) :
    quotientLift T P o ∈ localizationAt A P := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective o
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (comapPrime T P).primeCompl y
  show localizationLift T P (IsLocalization.mk' _ a s) ∈ _
  rw [localizationLift_mk_eq_evalHom_mul_inv]
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (evalHom_mem T a))) ?_
  exact Algebra.subset_adjoin (Or.inr ⟨chartMapRestrict T s, s.2, rfl⟩)

theorem quotientLift_mk_algebraMap (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (s : T.S) :
    quotientLift T P (Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt (comapPrime T P)) s)) = T.σ s := localizationLift_algebraMap T P s

noncomputable def quotientLiftRange (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] : Subalgebra k K where
  carrier := Set.range (quotientLift T P)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
  algebraMap_mem' c := ⟨Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt (comapPrime T P))
      (algebraMap (ToricPolynomialRing k Q T.c) T.S (toricConst k Q T.c c))), by rw [quotientLift_mk_algebraMap, T.σconst]⟩

theorem exists_quotientLift_eq (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] {x : K} (hx : x ∈ localizationAt A P) :
    ∃ o, quotientLift T P o = x := by
  have hle : localizationAt A P ≤ quotientLiftRange T P := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨b, hb, rfl⟩)
    · have h1 : y ∈ Set.range T.σ := by rw [T.range]; exact hy
      obtain ⟨s, rfl⟩ := h1
      exact ⟨_, quotientLift_mk_algebraMap T P s⟩
    · have h1 : (b : K) ∈ Set.range T.σ := by rw [T.range]; exact b.2
      obtain ⟨s, hs⟩ := h1
      have hsb : chartMapRestrict T s = b := Subtype.ext hs
      have hsz : s ∈ (comapPrime T P).primeCompl := by
        show chartMapRestrict T s ∉ P
        rw [hsb]
        exact hb
      refine ⟨Ideal.Quotient.mk _ (IsLocalization.mk' _ (1 : T.S) (⟨s, hsz⟩ : (comapPrime T P).primeCompl)), ?_⟩
      show localizationLift T P _ = _
      rw [localizationLift_mk_eq_evalHom_mul_inv, map_one, one_mul]
      simp [hs]
  exact hle hx

theorem mem_localizationAt_iff_exists_quotientLift_eq (T : ToroidalChart p A Q e α) (P : Ideal A) [P.IsPrime] (x : K) :
    x ∈ localizationAt A P ↔ ∃ o, quotientLift T P o = x :=
  ⟨exists_quotientLift_eq T P, fun ⟨o, ho⟩ => ho ▸ quotientLift_mem_localizationAt T P o⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion
