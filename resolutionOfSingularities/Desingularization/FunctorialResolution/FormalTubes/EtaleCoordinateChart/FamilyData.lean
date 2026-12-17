import Mathlib
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes

abbrev HahnRing (κ : Type u) [Field κ] := HahnSeries NNReal κ

open Classical in
noncomputable def hahnNorm {κ : Type u} [Field κ] (x : HahnRing κ) : ℝ :=
  if x = 0 then 0 else Real.exp (-((x.order : NNReal) : ℝ))

def residue {κ : Type u} [Field κ] (x : HahnRing κ) : κ := x.coeff 0

section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {A : Type u} [CommRing A] [Algebra k A]

noncomputable abbrev polynomialAlgebraOf {S : Type u} [CommRing S] [Algebra k S] (t : S) : Algebra k[X] S :=
  (Polynomial.aeval t).toRingHom.toAlgebra

structure HahnArc (k κ A : Type u) [Field k] [Field κ] [Algebra k κ] [CommRing A] [Algebra k A] (T : A) where
  toAlgHom : A →ₐ[k] HahnRing κ
  parameter_ne_zero : toAlgHom T ≠ 0
  hahnNorm_parameter_lt_one : hahnNorm (toAlgHom T) < 1

noncomputable def supNorm {T : A} (P : HahnArc k κ A T) (S : Set A) : ℝ := sSup ((fun a => hahnNorm (P.toAlgHom a)) '' S)

def SameResidues (P Q : A →ₐ[k] HahnRing κ) : Prop := ∀ a, residue (P a) = residue (Q a)

open Classical in
noncomputable def arcDist {R : ℕ} (y : Fin R → A) (P Q : A →ₐ[k] HahnRing κ) : ℝ :=
  if SameResidues P Q then ⨆ i, hahnNorm (P (y i) - Q (y i)) else 1

def ExtendsOverSubalgebra {s : A} (y : A →ₐ[k] HahnRing κ) (S : Subalgebra A (Localization.Away s)) : Prop :=
  y s ≠ 0 ∧ ∀ (a : A) (n : ℕ), algebraMap A _ a * IsLocalization.Away.invSelf s ^ n ∈ S → y s ^ n ∣ y a

end

def fittingIdeal (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (j : ℕ) : Ideal R :=
  ⨆ (n : ℕ) (m : Fin n → M) (_ : Submodule.span R (Set.range m) = ⊤),
    Ideal.span {x | ∃ (r : Fin (n - j) → Fin n → R) (c : Fin (n - j) ↪ Fin n),
      (∀ a, ∑ i, r a i • m i = 0) ∧ x = (Matrix.of fun a b => r a (c b)).det}

def IsAdicCompleteNonZeroDivisor (R : Type u) [CommRing R] (T : R) : Prop :=
  T ∈ nonZeroDivisors R ∧ IsAdicComplete (Ideal.span {T}) R

def MatrixNewtonLemma : Prop :=
  ∀ (R : Type u) [CommRing R] (T : R) (c : ℕ) (Am : Matrix (Fin c) (Fin c) R) (δ' : R) (h μ : ℕ)
    (G : (Fin c → R) → (Fin c → R)) (e₀ : Fin c → R),
    IsAdicCompleteNonZeroDivisor R T → Am.det * δ' = T ^ h → h < μ →
    Am.adjugate.mulVec (G 0) = (Am.det * T ^ μ) • e₀ →
    (∀ (n : ℕ) (ζ ζ' : Fin c → R), (∀ i, ζ i - ζ' i ∈ Ideal.span {T ^ n}) →
      ∀ i, (G (T ^ μ • ζ) - G (T ^ μ • ζ') - Am.mulVec (T ^ μ • (ζ - ζ'))) i ∈ Ideal.span {T ^ (2 * μ + n)}) →
    ∃! ζ : Fin c → R, G (T ^ μ • ζ) = 0 ∧ ∀ i, ζ i + e₀ i ∈ Ideal.span {T ^ (μ - h)}

abbrev ParameterCompletion (S : Type u) [CommRing S] (t : S) := AdicCompletion (Ideal.span {t}) S

section

variable {k : Type u} [Field k]

structure GenericallySmoothFamily (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B] where
  parameter : B
  relativeDimension : ℕ
  fittingExponent : ℕ
  reduced : IsReduced B
  parameter_mem_nonZeroDivisors : parameter ∈ nonZeroDivisors B
  finiteType : letI := polynomialAlgebraOf (k := k) parameter
    Algebra.FiniteType k[X] B
  smooth_away_parameter : letI := polynomialAlgebraOf (k := k) parameter
    Algebra.Smooth k[X] (Localization.Away parameter)
  finrank_kaehler_eq : letI := polynomialAlgebraOf (k := k) parameter
    ∀ p : PrimeSpectrum (Localization.Away parameter),
      Module.finrank p.asIdeal.ResidueField (TensorProduct (Localization.Away parameter)
        p.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away parameter))) = relativeDimension
  parameter_pow_mem_fittingIdeal : letI := polynomialAlgebraOf (k := k) parameter
    parameter ^ fittingExponent ∈ fittingIdeal B (KaehlerDifferential k[X] B) relativeDimension

structure EtaleCoordinateChart {B : Type u} [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (A : Type u) [CommRing A] [Algebra k A] where
  parameter : A
  numCoords : ℕ
  coord : Fin numCoords → A
  derivation : Fin numCoords → Derivation k A A
  restriction : A →ₐ[k] B
  etale_coordinates : @Algebra.Etale (MvPolynomial (Fin (numCoords + 1)) k) A _ _
    (MvPolynomial.aeval (Fin.cons parameter coord : Fin (numCoords + 1) → A)).toRingHom.toAlgebra
  derivation_parameter : ∀ j, derivation j parameter = 0
  derivation_coord : ∀ j i, derivation j (coord i) = if i = j then 1 else 0
  restriction_parameter : restriction parameter = F.parameter
  surjective_mod_parameter : ∀ b : B, ∃ a : A, b - restriction a ∈ Ideal.span {F.parameter}
  relativeDimension_le_numCoords : F.relativeDimension ≤ numCoords

variable {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B} {A : Type u} [CommRing A] [Algebra k A]

namespace EtaleCoordinateChart
variable (E : EtaleCoordinateChart F A)

abbrev codim : ℕ := E.numCoords - F.relativeDimension

def vanishingIdeal (N : ℕ) : Ideal A := Ideal.comap E.restriction.toRingHom (Ideal.span {F.parameter ^ N})

def jacobianMatrix (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) : Matrix (Fin E.codim) (Fin E.codim) A :=
  Matrix.of fun i j => E.derivation (J j) (g i)

def jacobianDet (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) : A := (E.jacobianMatrix g J).det

def newtonVector (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) : Fin E.codim → A := (E.jacobianMatrix g J).adjugate.mulVec g

def jacobianDets (N : ℕ) : Set A := {x | ∃ g : Fin E.codim → A, (∀ i, g i ∈ E.vanishingIdeal N) ∧ ∃ J, x = E.jacobianDet g J}

def newtonEntries (N : ℕ) : Set A := {x | ∃ g : Fin E.codim → A, (∀ i, g i ∈ E.vanishingIdeal N) ∧ ∃ J, ∃ i, x = E.newtonVector g J i}

def jacobianIdeal (N : ℕ) : Ideal A := E.vanishingIdeal N ⊔ Ideal.span (E.jacobianDets N) ⊔ Ideal.span {E.parameter ^ (F.fittingExponent + 1)}

def newtonIdeal (N : ℕ) : Ideal A := Ideal.span (E.newtonEntries N)

noncomputable def ambientChart (N M₄ M : ℕ) (δ : A) : Subalgebra A (Localization.Away (E.parameter * δ)) :=
  let u : Localization.Away (E.parameter * δ) := IsLocalization.Away.invSelf (E.parameter * δ)
  let S : Subalgebra A (Localization.Away (E.parameter * δ)) := Algebra.adjoin A
    ({x | ∃ i ∈ E.vanishingIdeal M₄, x = algebraMap A _ (i * δ ^ M₄) * u ^ M₄} ∪
     {x | ∃ j ∈ E.jacobianIdeal N, x = algebraMap A _ (j * E.parameter) * u} ∪
     {x | ∃ n' ∈ E.newtonIdeal N, x = algebraMap A _ (n' * E.parameter * δ ^ M) * u ^ (M + 1)})
  (integralClosure S (Localization.Away (E.parameter * δ))).restrictScalars A

noncomputable def fittingChart (δ : A) : Subalgebra B (Localization.Away (F.parameter * E.restriction δ)) :=
  letI := polynomialAlgebraOf (k := k) F.parameter
  let u : Localization.Away (F.parameter * E.restriction δ) := IsLocalization.Away.invSelf (F.parameter * E.restriction δ)
  let S : Subalgebra B (Localization.Away (F.parameter * E.restriction δ)) := Algebra.adjoin B
    {x | ∃ f ∈ fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension, x = algebraMap B _ (f * F.parameter) * u}
  (integralClosure S (Localization.Away (F.parameter * E.restriction δ))).restrictScalars B

noncomputable abbrev ambientChartAt (N M₄ M : ℕ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) := E.ambientChart N M₄ M (E.jacobianDet g J)

noncomputable abbrev fittingChartAt (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) := E.fittingChart (E.jacobianDet g J)

noncomputable abbrev chartPolynomials (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) := MvPolynomial (Fin E.codim) (E.fittingChartAt g J)

noncomputable abbrev constantMap (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) : A →+* E.chartPolynomials g J :=
  MvPolynomial.C.comp ((algebraMap B (E.fittingChartAt g J)).comp E.restriction.toRingHom)

noncomputable abbrev chartParameter (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) : E.chartPolynomials g J := E.constantMap g J E.parameter

noncomputable abbrev completedChartPolynomials (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) := ParameterCompletion (E.chartPolynomials g J) (E.chartParameter g J)

def IsTaylorShift (N M₄ M : ℕ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (θ : E.ambientChartAt N M₄ M g J →+* E.completedChartPolynomials g J) : Prop :=
  let θA : A →+* E.completedChartPolynomials g J := θ.comp (algebraMap A (E.ambientChartAt N M₄ M g J))
  let P : A →+* E.completedChartPolynomials g J := (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp (E.constantMap g J)
  let t : E.completedChartPolynomials g J := algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J)
  (∀ r : k, θA (algebraMap k A r) = P (algebraMap k A r)) ∧ θA E.parameter = t ∧
    (∀ j : Fin E.codim, θA (E.coord (J j)) = P (E.coord (J j)) + t ^ M * algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.X j)) ∧
    (∀ i, i ∉ Set.range J → θA (E.coord i) = P (E.coord i)) ∧
    ∀ a, θA a - P a ∈ Ideal.span {t}

end EtaleCoordinateChart

noncomputable def blowupChart {S : Type u} [CommRing S] (J : Ideal S) (j : S) : Subalgebra S (Localization.Away j) :=
  Algebra.adjoin S {x | ∃ a ∈ J, x = algebraMap S _ a * IsLocalization.Away.invSelf j}

def RegularOverParameter {S : Type u} [CommRing S] (J : Ideal S) (t : S) : Prop :=
  ∀ j ∈ J, ∀ Q : PrimeSpectrum (blowupChart J j), algebraMap S _ t ∈ Q.asIdeal →
    IsRegularLocalRing (Localization.AtPrime Q.asIdeal)

end

def TaylorExpansion : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A] (T : A) (R : ℕ) (y : Fin R → A)
    (d : Fin R → Derivation k A A),
    @Algebra.Etale (MvPolynomial (Fin (R + 1)) k) A _ _
      (MvPolynomial.aeval (Fin.cons T y : Fin (R + 1) → A)).toRingHom.toAlgebra →
    (∀ j, d j T = 0) → (∀ j i, d j (y i) = if i = j then 1 else 0) →
    ∀ (S : Type u) [CommRing S] [Algebra k S] (y₀ : A →ₐ[k] S) (z : Fin R → S),
    IsAdicCompleteNonZeroDivisor S (y₀ T) → (∀ i, z i ∈ Ideal.span {y₀ T}) →
    ∃! y' : A →ₐ[k] S, y' T = y₀ T ∧ (∀ i, y' (y i) = y₀ (y i) + z i) ∧
      ∀ a, y' a - y₀ a ∈ Ideal.span {y₀ T} ∧ ∀ n : ℕ,
        y' a - y₀ a - ∑ i, z i * y₀ (d i a) ∈ Ideal.span (Set.range z) ^ 2 ⊔ Ideal.span {y₀ T ^ n}

def AdmissibleExponents (h h₃ M₄ M N : ℕ) : Prop := 3 * h + h₃ + 2 ≤ M₄ ∧ M₄ ≤ M ∧ 2 * M + h + 2 ≤ N

def ArcApproximation {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}
    (E : EtaleCoordinateChart F A) (M₄ M N : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ] (y : HahnArc k κ A E.parameter), IsAlgClosed κ →
    _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal M₄) ≤ hahnNorm (y.toAlgHom E.parameter) ^ M₄ →
    let ψ := _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N)
    hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent ≤ ψ ∧
    (∀ P' : HahnArc k κ B F.parameter, P'.toAlgHom F.parameter = y.toAlgHom E.parameter →
      arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) < hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent →
        (letI := polynomialAlgebraOf (k := k) F.parameter
         _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm P' (fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension)) = ψ) ∧
    (∃ P : HahnArc k κ B F.parameter, P.toAlgHom F.parameter = y.toAlgHom E.parameter ∧
      arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) ≤ hahnNorm (y.toAlgHom E.parameter) ^ (M₄ - F.fittingExponent) ∧
      (∀ P' : HahnArc k κ B F.parameter, P'.toAlgHom F.parameter = y.toAlgHom E.parameter →
        max (arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction)) (hahnNorm (y.toAlgHom E.parameter) ^ M) ≤ max (arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction)) (hahnNorm (y.toAlgHom E.parameter) ^ M)) ∧
      max (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.newtonIdeal N)) (ψ * hahnNorm (y.toAlgHom E.parameter) ^ M) = ψ * max (arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction)) (hahnNorm (y.toAlgHom E.parameter) ^ M)) ∧
    ((∃ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords), (∀ i, g i ∈ E.vanishingIdeal N) ∧ ExtendsOverSubalgebra y.toAlgHom (E.ambientChartAt N M₄ M g J)) ↔
      ∃ P : HahnArc k κ B F.parameter, P.toAlgHom F.parameter = y.toAlgHom E.parameter ∧ arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) ≤ hahnNorm (y.toAlgHom E.parameter) ^ M)

def AmbientChartCompletionComparison {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}
    (E : EtaleCoordinateChart F A) (M₄ M N : ℕ) : Prop :=
  ∀ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords), (∀ i, g i ∈ E.vanishingIdeal N) →
    ∃ θ : E.ambientChartAt N M₄ M g J →+* E.completedChartPolynomials g J, E.IsTaylorShift N M₄ M g J θ ∧ ∀ n : ℕ,
      (∀ x : E.completedChartPolynomials g J, ∃ b : E.ambientChartAt N M₄ M g J,
        x - θ b ∈ Ideal.span {algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) ^ n}) ∧
      ∀ b : E.ambientChartAt N M₄ M g J, θ b ∈ Ideal.span {algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) ^ n} →
        b ∈ Ideal.span {algebraMap A (E.ambientChartAt N M₄ M g J) E.parameter ^ n}

def ChartRegularityTransfer {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}
    (E : EtaleCoordinateChart F A) (M₄ M N : ℕ) : Prop :=
  ∀ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords), (∀ i, g i ∈ E.vanishingIdeal N) →
    ∀ θ : E.ambientChartAt N M₄ M g J →+* E.completedChartPolynomials g J, E.IsTaylorShift N M₄ M g J θ →
    ∀ (Jt : Ideal (E.ambientChartAt N M₄ M g J)) (J₁ : Ideal (E.fittingChartAt g J)) (m : ℕ),
      algebraMap A (E.ambientChartAt N M₄ M g J) E.parameter ^ m ∈ Jt → algebraMap B (E.fittingChartAt g J) F.parameter ^ m ∈ J₁ →
      Jt.map θ = J₁.map ((algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp MvPolynomial.C) →
      (RegularOverParameter Jt (algebraMap A (E.ambientChartAt N M₄ M g J) E.parameter) ↔ RegularOverParameter J₁ (algebraMap B (E.fittingChartAt g J) F.parameter))

def ArcLiftToFittingChart {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}
    (E : EtaleCoordinateChart F A) (M₄ M N : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ] (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords),
    (∀ i, g i ∈ E.vanishingIdeal N) → IsAlgClosed κ →
    ∀ y : HahnArc k κ A E.parameter, ExtendsOverSubalgebra y.toAlgHom (E.ambientChartAt N M₄ M g J) →
      ∃! Pe : HahnArc k κ B F.parameter × (Fin E.codim → HahnRing κ),
        ExtendsOverSubalgebra Pe.1.toAlgHom (E.fittingChartAt g J) ∧ Pe.1.toAlgHom F.parameter = y.toAlgHom E.parameter ∧ SameResidues (Pe.1.toAlgHom.comp E.restriction) y.toAlgHom ∧
        (∀ j, y.toAlgHom (E.coord (J j)) = Pe.1.toAlgHom (E.restriction (E.coord (J j))) + y.toAlgHom E.parameter ^ M * Pe.2 j) ∧
        ∀ i, i ∉ Set.range J → y.toAlgHom (E.coord i) = Pe.1.toAlgHom (E.restriction (E.coord i))

def AnnihilatesH1Cotangent {k B : Type u} [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (h₃ : ℕ) : Prop :=
  letI := polynomialAlgebraOf (k := k) F.parameter
  ∀ x : Algebra.H1Cotangent k[X] B, F.parameter ^ h₃ • x = 0

def TubeTheorem : Prop :=
  (∀ (k B : Type u) [Field k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B), ∃ h₃ : ℕ, AnnihilatesH1Cotangent F h₃) ∧
  ∀ (k B : Type u) [Field k] [PerfectField k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (h₃ : ℕ), AnnihilatesH1Cotangent F h₃ →
    ∀ (A : Type u) [CommRing A] [Algebra k A] (E : EtaleCoordinateChart F A) (M₄ M N : ℕ), AdmissibleExponents F.fittingExponent h₃ M₄ M N →
      ArcApproximation E M₄ M N ∧ AmbientChartCompletionComparison E M₄ M N ∧ ChartRegularityTransfer E M₄ M N ∧ ArcLiftToFittingChart E M₄ M N

end Desingularization.FunctorialResolution.FormalTubes
