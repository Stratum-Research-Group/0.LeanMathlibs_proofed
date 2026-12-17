import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))

noncomputable def monomial (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (q : Q) : T :=
  algebraMap (AddMonoidAlgebra k Q) T (AddMonoidAlgebra.single q 1)

noncomputable def monomialOrZero (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (a : Fin r → ℤ) : T := by
  classical
  exact if h : a ∈ Q then monomial k Q T ⟨a, h⟩ else 0

noncomputable def const (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (a : k) : T :=
  algebraMap (AddMonoidAlgebra k Q) T (AddMonoidAlgebra.single 0 a)

def monomialIdeal (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (E : Set (Fin r → ℤ)) : Ideal T :=
  Ideal.span {t | ∃ q : Q, (q : Fin r → ℤ) ∈ E ∧ t = monomial k Q T q}

def unitFace (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (z : Ideal T) : Set (Fin r → ℤ) :=
  {a | ∃ h : a ∈ Q, monomial k Q T ⟨a, h⟩ ∉ z}

def nonUnitExponents (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra k Q) T] (z : Ideal T) : Set (Fin r → ℤ) :=
  (Q : Set (Fin r → ℤ)) \ unitFace k Q T z
end

def IsAntichainModFace {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (F : Set (Fin r → ℤ)) (s : Finset (Fin r → ℤ)) : Prop :=
  ∀ q ∈ s, ∀ q' ∈ s, (∃ b ∈ Q, ∃ f ∈ F, q' + f = q + b) → q = q'

abbrev LocalizationAt {S : Type u} [CommRing S] (z : Ideal S) [z.IsPrime] : Type u := Localization.AtPrime z

abbrev LocalizationQuotient {S : Type u} [CommRing S] (z : Ideal S) [z.IsPrime] (FF : S) : Type u :=
  Localization.AtPrime z ⧸ Ideal.span {algebraMap S (Localization.AtPrime z) FF}

structure FlatToricBoundaryHypotheses (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (p : k) (S : Type u) [CommRing S]
    [Algebra (AddMonoidAlgebra k Q) S] (z : Ideal S) [z.IsPrime] (FF : S) : Prop where
  dom : IsDomain k
  noethk : IsNoetherianRing k
  p0 : p ≠ 0
  pmax : (Ideal.span {p}).IsMaximal
  toric : IsToric Q
  noeth : IsNoetherianRing S
  flat : Module.Flat (AddMonoidAlgebra k Q) S
  FFz : FF ∈ z
  bdry : (nonUnitExponents k Q S z).Nonempty
  sub_const_mem_monomialIdeal : FF - const k Q S p ∈ monomialIdeal k Q S (nonUnitExponents k Q S z)
  pnzd : ∀ x : LocalizationAt z, const k Q (LocalizationAt z) p * x ∈ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z) → x ∈ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z)
  dom0 : IsDomain (LocalizationAt z ⧸ (Ideal.span {const k Q (LocalizationAt z) p} ⊔ monomialIdeal k Q (LocalizationAt z) (nonUnitExponents k Q S z)))

variable (k : Type u) [CommRing k]

def QuotientMonomialIdealProperties : Prop := ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (p : k) (S : Type u) [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] (z : Ideal S) [z.IsPrime] (FF : S), FlatToricBoundaryHypotheses k Q p S z FF →
  (∀ E, IsMonoidIdeal Q E → ∀ x : LocalizationAt z, algebraMap S (LocalizationAt z) FF * x ∈ monomialIdeal k Q (LocalizationAt z) E → x ∈ monomialIdeal k Q (LocalizationAt z) E) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ q : Q,
    monomial k Q (LocalizationQuotient z FF) q ∈ monomialIdeal k Q (LocalizationQuotient z FF) E ↔ ∃ f ∈ unitFace k Q S z, (q : Fin r → ℤ) + f ∈ E) ∧
  (∀ E E', IsMonoidIdeal Q E → IsMonoidIdeal Q E' →
    monomialIdeal k Q (LocalizationQuotient z FF) E ⊓ monomialIdeal k Q (LocalizationQuotient z FF) E' = monomialIdeal k Q (LocalizationQuotient z FF) (E ∩ E') ∧
    ∀ q : Q, ∀ f : LocalizationQuotient z FF, monomial k Q (LocalizationQuotient z FF) q * f ∈ monomialIdeal k Q (LocalizationQuotient z FF) E ↔
      f ∈ monomialIdeal k Q (LocalizationQuotient z FF) {b | b ∈ Q ∧ (q : Fin r → ℤ) + b ∈ E}) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → LocalizationQuotient z FF),
    (↑s ⊆ (Q : Set (Fin r → ℤ))) → IsAntichainModFace Q (unitFace k Q S z) s →
    (∀ q ∈ s, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z)) →
    ((∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) ∈ monomialIdeal k Q (LocalizationQuotient z FF) E ↔ ∀ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q ∈ monomialIdeal k Q (LocalizationQuotient z FF) E))

def QuotientIsDomainWithMonomialValuations : Prop := ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (p : k) (S : Type u) [CommRing S]
  [Algebra (AddMonoidAlgebra k Q) S] (z : Ideal S) [z.IsPrime] (FF : S), FlatToricBoundaryHypotheses k Q p S z FF →
  IsDomain (LocalizationQuotient z FF) ∧
  (∀ f : LocalizationQuotient z FF, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → LocalizationQuotient z FF),
    (↑s ⊆ (Q : Set (Fin r → ℤ))) ∧ IsAntichainModFace Q (unitFace k Q S z) s ∧
    (∀ q ∈ s, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z)) ∧ f = ∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) ∧
  (∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ unitFace k Q S z, lam q = 0) →
    (∀ q ∈ nonUnitExponents k Q S z, 0 < lam q) →
    ∃ v : LocalizationQuotient z FF → WithTop ℤ, (∀ f g, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → LocalizationQuotient z FF), (↑s ⊆ (Q : Set (Fin r → ℤ))) →
        IsAntichainModFace Q (unitFace k Q S z) s → (∀ q ∈ s, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z)) →
        v (∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ))) ∧
  (∀ m m' : LocalizationQuotient z FF, ∀ q₀ : Q, m * m' = monomial k Q (LocalizationQuotient z FF) q₀ →
    ∃ q : Q, ∃ w : (LocalizationQuotient z FF)ˣ, m = (w : LocalizationQuotient z FF) * monomial k Q (LocalizationQuotient z FF) q)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
