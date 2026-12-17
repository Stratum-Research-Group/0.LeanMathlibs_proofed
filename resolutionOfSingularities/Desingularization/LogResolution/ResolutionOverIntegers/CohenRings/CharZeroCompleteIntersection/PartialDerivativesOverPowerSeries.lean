import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.CenteredResolution
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

section
variable {R : Type u} [CommRing R]

theorem IntDerivation.map_one (d : IntDerivation R) : d.1 1 = 0 := by
  have h := d.2 1 1
  rw [one_mul, one_mul] at h
  exact (add_eq_left.1 h.symm)

noncomputable def trivSqZeroExtHomOfDer {S : Type u} [CommRing S] (f : R →+* S) (d : IntDerivation R) : R →+* TrivSqZeroExt S S where
  toFun r := TrivSqZeroExt.inl (f r) + TrivSqZeroExt.inr (f (d.1 r))
  map_one' := by ext <;> simp [IntDerivation.map_one]
  map_mul' a b := by ext <;> simp [d.2, mul_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

def zeroDer : IntDerivation R := ⟨0, by simp⟩

variable {σ : Type}
noncomputable def extendDerMvPolynomialHom (d : IntDerivation R) (x : σ → MvPolynomial σ R) :
    MvPolynomial σ R →+* TrivSqZeroExt (MvPolynomial σ R) (MvPolynomial σ R) :=
  eval₂Hom (trivSqZeroExtHomOfDer C d) fun k => TrivSqZeroExt.inl (X k) + TrivSqZeroExt.inr (x k)

theorem extendDerMvPolynomialHom_fst (d : IntDerivation R) (x : σ → MvPolynomial σ R) (G : MvPolynomial σ R) : (extendDerMvPolynomialHom d x G).fst = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [extendDerMvPolynomialHom, trivSqZeroExtHomOfDer]
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf => rw [map_mul, TrivSqZeroExt.fst_mul, hf]; simp [extendDerMvPolynomialHom]

noncomputable def extendDerMvPolynomial (d : IntDerivation R) (x : σ → MvPolynomial σ R) : IntDerivation (MvPolynomial σ R) :=
  ⟨{ toFun := fun G => (extendDerMvPolynomialHom d x G).snd, map_zero' := by simp, map_add' := by simp }, fun a b => by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, extendDerMvPolynomialHom_fst]
    simp [mul_comm]⟩

theorem extendDerMvPolynomial_C (d : IntDerivation R) (x : σ → MvPolynomial σ R) (r : R) : (extendDerMvPolynomial d x).1 (C r) = C (d.1 r) := by
  simp [extendDerMvPolynomial, extendDerMvPolynomialHom, trivSqZeroExtHomOfDer]

theorem extendDerMvPolynomial_X (d : IntDerivation R) (x : σ → MvPolynomial σ R) (k : σ) : (extendDerMvPolynomial d x).1 (X k) = x k := by
  simp [extendDerMvPolynomial, extendDerMvPolynomialHom]

end

def derOfDerivation {A R : Type u} [CommRing A] [CommRing R] [Algebra A R] (D : Derivation A R R) : IntDerivation R :=
  ⟨D.toLinearMap.toAddMonoidHom, fun a b => by
    change D (a * b) = a * D b + b * D a
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩

noncomputable def mvPowerSeriesPDeriv (κ : Type u) [Field κ] {m : ℕ} (i : Fin m) : IntDerivation (FormalPowerSeriesRing κ m) :=
  derOfDerivation (MvPowerSeries.pderiv (R := κ) i)

noncomputable def pderivOverPowerSeries (κ : Type u) [Field κ] (m N : ℕ) : Fin m ⊕ Fin N → IntDerivation (MvPolynomialOverPowerSeries κ m N)
  | Sum.inl i => extendDerMvPolynomial (mvPowerSeriesPDeriv κ i) 0
  | Sum.inr j => extendDerMvPolynomial zeroDer (Pi.single j 1)

noncomputable def pderivOverPolynomial (κ : Type u) [Field κ] (m N : ℕ) : Fin m ⊕ Fin N → IntDerivation (MvPolynomialOverPolynomial κ m N)
  | Sum.inl i => extendDerMvPolynomial (derOfDerivation (MvPolynomial.pderiv (R := κ) i)) 0
  | Sum.inr j => extendDerMvPolynomial zeroDer (Pi.single j 1)

noncomputable def elkikIdealPDeriv (κ : Type u) [Field κ] (m N : ℕ) (J : Ideal (MvPolynomialOverPowerSeries κ m N)) : Ideal (MvPolynomialOverPowerSeries κ m N) :=
  Ideal.span {x | ∃ (l : ℕ) (F : Fin l → MvPolynomialOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (h : MvPolynomialOverPowerSeries κ m N),
    (∀ i, F i ∈ J) ∧ (∀ g ∈ J, h * g ∈ Ideal.span (Set.range F)) ∧ x = h * jacobianDet (pderivOverPowerSeries κ m N ∘ s) F}

def WeakJacobianCondition {R : Type u} [CommRing R] {ι : Type} (d : ι → IntDerivation R) : Prop :=
  ∀ (q : Ideal R) [q.IsPrime] (x : R), x ∈ q → (∀ k, (d k).1 x ∈ q) → ∃ s ∉ q, s * x ∈ q ^ 2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero
