import Mathlib
import Foliation.CodimOne.PowerSeries.LogFormsAndFrames
import Foliation.CodimOne.PowerSeries.FormsStatements
import Foliation.Statement.SimpleSingularities
import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne
import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.CodimOne.Local.Statement

open PowerSeries IsLocalRing

def IsCodimOneFoliationData (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ) (ω₀ : Ω[K⁄k]) : Prop :=
  (⊤ : IntermediateField k K).FG ∧ Algebra.trdeg k K = n ∧ 1 ≤ n ∧ ω₀ ≠ 0 ∧ Statement.IsIntegrableForm ω₀

def IsPartOfRegularSystem {O : Type*} [CommRing O] [IsLocalRing O] {ι : Type*} [Fintype ι] (nb : ι → O) : Prop :=
  ∃ (e : ℕ) (nl : Fin e → O), Ideal.span (Set.range nb ∪ Set.range nl) = maximalIdeal O ∧
    (((Fintype.card ι + e : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim O

def IsSimpleAlongBoundaryAt (k : Type*) [Field k] (O : Type*) [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra k O] {K : Type*}
    [Field K] [Algebra k K] (ιK : K →+* FractionRing O) (ω₀ : Ω[K⁄k]) {ι : Type*} [Fintype ι] (nb : ι → O) : Prop :=
  ∃ hk : (∀ c : k, ιK (algebraMap k K c) = algebraMap k (FractionRing O) c),
    ∃ ω : LogForms k O nb, IsSaturatedGenerator ιK hk ω₀ ω ∧ IsSimpleAlongBoundary ω

noncomputable def fractionRingMapOfInjective {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (f : A →+* B)
    (hf : Function.Injective f) : FractionRing A →+* FractionRing B :=
  IsFractionRing.lift (K := FractionRing A) (g := (algebraMap B (FractionRing B)).comp f)
    ((IsFractionRing.injective B (FractionRing B)).comp hf)

noncomputable def fractionRingToField {k L : Type*} [Field k] [Field L] [Algebra k L] (S : Subalgebra k L) :
    FractionRing S →+* L :=
  IsFractionRing.lift (K := FractionRing S) (g := S.val.toRingHom) Subtype.val_injective

structure UniformizationData (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    Type (u + 1) where
  K : Type u
  [fK : Field K]
  [aK : Algebra k K]
  ω₀ : Ω[K⁄k]
  A : Type u
  [rA : CommRing A]
  [dA : IsDomain A]
  [aA : Algebra k A]
  φK : K →ₐ[k] FractionRing A
  supportPrime : Ideal A
  [pP : supportPrime.IsPrime]
  numBoundary : ℕ
  boundary : Fin numBoundary → Localization.AtPrime supportPrime
  ρ : A →ₐ[k] Ω
  monomials : Finset A
  positiveValues : Finset ℝ

attribute [instance] UniformizationData.fK UniformizationData.aK UniformizationData.rA UniformizationData.dA UniformizationData.aA UniformizationData.pP

namespace UniformizationData

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable (D : UniformizationData k Ω)

abbrev O : Type u := Localization.AtPrime D.supportPrime

noncomputable def residueFieldAtCenter : IntermediateField k Ω := IntermediateField.adjoin k (Set.range D.ρ)

theorem algebraMap_O_injective : Function.Injective (algebraMap D.A D.O) :=
  IsLocalization.injective (M := D.supportPrime.primeCompl) D.O (Ideal.primeCompl_le_nonZeroDivisors D.supportPrime)

noncomputable def fractionRingToLocal : FractionRing D.A →+* FractionRing D.O :=
  fractionRingMapOfInjective (algebraMap D.A D.O) D.algebraMap_O_injective

noncomputable def functionFieldEmbedding : D.K →+* FractionRing D.O := D.fractionRingToLocal.comp D.φK.toRingHom

structure IsValidInAmbient (n : ℕ) : Prop where
  isCodimOneFoliationData : IsCodimOneFoliationData k D.K n D.ω₀
  finiteType : Algebra.FiniteType k D.A
  finiteDimensional : letI := D.φK.toRingHom.toAlgebra; FiniteDimensional D.K (FractionRing D.A)
  isRegularLocalRing : IsRegularLocalRing D.O
  isPartOfRegularSystem : IsPartOfRegularSystem D.boundary
  isSimpleAlongBoundary : IsSimpleAlongBoundaryAt k D.O D.functionFieldEmbedding D.ω₀ D.boundary
  kerρ : RingHom.ker D.ρ = D.supportPrime
  norm_le_one : ∀ a, ‖D.ρ a‖ ≤ 1
  norm_algebraMap_eq_one : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1
  exists_norm_ne_one : ∃ a ∈ D.residueFieldAtCenter, a ≠ 0 ∧ ‖a‖ ≠ 1
  isAlgClosed : IsAlgClosed Ω
  completeSpace : CompleteSpace Ω
  monomials_not_mem_supportPrime : ∀ a ∈ D.monomials, a ∉ D.supportPrime
  positiveValues_mem_divisibleValueGroup : ∀ γ ∈ D.positiveValues, γ ∈ Curves.Local.Derivations.divisibleValueGroup D.residueFieldAtCenter ∧ 0 < γ

def IsValid (n : ℕ) : Prop := D.IsValidInAmbient n ∧ Curves.Local.Derivations.IsCompletedAlgClosureSetup D.residueFieldAtCenter

end UniformizationData

def IsHenselizationAtOrigin (κ : Type u) (R : Type u) [Field κ] [CommRing R] [Algebra κ R] {V : Type*} (y : V → R) : Prop :=
  ∃ _ : HenselianLocalRing R, (∀ v, y v ∈ maximalIdeal R) ∧ Ideal.span (Set.range y) = maximalIdeal R ∧
    ∀ (B : Type u) [CommRing B] [HenselianLocalRing B] [Algebra κ B] (b : V → B), (∀ v, b v ∈ maximalIdeal B) →
      ∃! ψ : R →ₐ[κ] B, ∀ v, ψ (y v) = b v

structure ChartData {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (D : UniformizationData k Ω) : Type (u + 1) where
  κ : Type u
  [fκ : Field κ]
  [aκ : Algebra k κ]
  d : ℕ
  transcendenceBasis : Fin d → κ
  R : Type u
  [rR : CommRing R]
  [dR : IsDomain R]
  [aκR : Algebra κ R]
  [akR : Algebra k R]
  [tR : IsScalarTower k κ R]
  r : ℕ
  c : ℕ
  params : Fin r ⊕ Fin D.numBoundary ⊕ Fin c → R
  baseMap : D.A →ₐ[k] R
  baseMap_injective : Function.Injective baseMap
  toAmbient : R →ₐ[k] Ω

attribute [instance] ChartData.fκ ChartData.aκ ChartData.rR ChartData.dR ChartData.aκR ChartData.akR ChartData.tR

namespace ChartData

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {D : UniformizationData k Ω} (C : ChartData D)

def monomialParam (i : Fin C.r) : C.R := C.params (.inl i)

def boundaryParam (i : Fin D.numBoundary) : C.R := C.params (.inr (.inl i))

def freeParam (p : Fin C.c) : C.R := C.params (.inr (.inr p))

def boundary : Fin C.r ⊕ Fin D.numBoundary → C.R
  | .inl i => C.monomialParam i
  | .inr i => C.boundaryParam i

def monomial (b : Fin C.r → ℕ) : C.R := ∏ j, C.monomialParam j ^ b j

def centerIdeal : Ideal C.R := RingHom.ker C.toAmbient.toRingHom

instance centerIdeal_isPrime : C.centerIdeal.IsPrime := RingHom.ker_isPrime C.toAmbient.toRingHom

noncomputable def fractionRingOfBase : FractionRing D.A →+* FractionRing C.R := fractionRingMapOfInjective C.baseMap.toRingHom C.baseMap_injective

noncomputable def functionFieldEmbedding : D.K →+* FractionRing C.R := C.fractionRingOfBase.comp D.φK.toRingHom

noncomputable def monomialParamValue (i : Fin C.r) : ℝ := Curves.Local.Derivations.addValReal (C.toAmbient (C.monomialParam i))

structure IsChart : Prop where
  transcendenceBasis_algebraicIndependent : AlgebraicIndependent k C.transcendenceBasis
  κfin : FiniteDimensional (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) C.κ
  isHenselizationAtOrigin : IsHenselizationAtOrigin C.κ C.R C.params
  isAlgebraic_over_base : ∀ z : C.R, ∃ P : Polynomial D.A, P ≠ 0 ∧ (P.map C.baseMap.toRingHom).eval z = 0
  norm_toAmbient_le_one : ∀ z, ‖C.toAmbient z‖ ≤ 1
  not_isUnit_iff_norm_toAmbient_lt_one : ∀ z, ¬ IsUnit z ↔ ‖C.toAmbient z‖ < 1
  toAmbient_baseMap : ∀ a, C.toAmbient (C.baseMap a) = D.ρ a
  r_eq_finrank_divisibleValueGroup : C.r = Module.finrank ℚ (Curves.Local.Derivations.divisibleValueGroup D.residueFieldAtCenter)

  residue_isAlgebraic : ∀ a ∈ D.residueFieldAtCenter, ‖a‖ ≤ 1 → ∃ P : Polynomial C.κ, P ≠ 0 ∧
    ‖(P.map ((C.toAmbient.toRingHom).comp (algebraMap C.κ C.R))).eval a‖ < 1

def HasValueLatticeBasis : Prop :=
  (∀ i, C.toAmbient (C.monomialParam i) ≠ 0) ∧ (∀ i, C.monomialParamValue i ∈ Curves.Local.Derivations.divisibleValueGroup D.residueFieldAtCenter) ∧ LinearIndependent ℤ C.monomialParamValue ∧
  (∀ γ ∈ D.positiveValues, ∃ m : Fin C.r → ℤ, (∀ i, 1 ≤ m i) ∧ γ = ∑ i, (m i : ℝ) * C.monomialParamValue i) ∧
  (∀ i : Fin D.numBoundary, ∃ (a s : D.A), s ∉ D.supportPrime ∧ D.boundary i * algebraMap D.A D.O s = algebraMap D.A D.O a ∧
    ∃ (w : C.R) (bp bm : Fin C.r → ℕ), IsUnit w ∧ C.baseMap a * C.monomial bm = w * C.monomial bp * C.boundaryParam i * C.baseMap s) ∧
  ∀ a ∈ D.monomials, ∃ (w : C.R) (b : Fin C.r → ℕ), IsUnit w ∧ C.baseMap a = w * C.monomial b

def HasTriangularPresentation : Prop :=
  ∃ (L : ℕ) (e : Fin L → C.R), (∀ v, C.params v ∈ Set.range e) ∧
    (∀ j, algebraMap C.κ C.R (C.transcendenceBasis j) ∈ Set.range e) ∧
    (∃ g : C.κ, IntermediateField.adjoin (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) {g} = ⊤ ∧
      algebraMap C.κ C.R g ∈ Set.range e) ∧
    ∀ l : Fin L, ∃ P : Polynomial C.R,
      (∀ i, P.coeff i ∈ Algebra.adjoin k (Set.range C.baseMap ∪ e '' {j | j < l})) ∧ P.eval (e l) = 0 ∧
      ∃ (w : C.R) (b : Fin C.r → ℕ), IsUnit w ∧ P.derivative.eval (e l) = w * C.monomial b

def IsIndEtaleAtCenter : Prop :=
  Ideal.comap C.baseMap.toRingHom C.centerIdeal = D.supportPrime ∧
    ∃ f : D.O →+* Localization.AtPrime C.centerIdeal,
      f.comp (algebraMap D.A D.O) = (algebraMap C.R (Localization.AtPrime C.centerIdeal)).comp C.baseMap.toRingHom ∧
      (letI := f.toAlgebra; Algebra.LocalIndEtale D.O (Localization.AtPrime C.centerIdeal))

def IsSimpleAlongBoundaryOnChart : Prop := ∃ _ : IsLocalRing C.R, IsSimpleAlongBoundaryAt k C.R C.functionFieldEmbedding D.ω₀ C.boundary

def IsGoodChart : Prop := C.IsChart ∧ C.HasValueLatticeBasis ∧ C.HasTriangularPresentation ∧ C.IsIndEtaleAtCenter ∧ C.IsSimpleAlongBoundaryOnChart

end ChartData

def ExistsGoodChart (n : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (D : UniformizationData k Ω),
    D.IsValid n → ∃ C : ChartData D, C.IsGoodChart

def ExistsGoodChartInAmbient (n : ℕ) : Prop :=
  ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (D : UniformizationData k Ω),
    D.IsValidInAmbient n → ∃ C : ChartData D, C.IsGoodChart

def ExistsGoodChartInAmbientOfExistsGoodChart : Prop := ∀ n : ℕ, ExistsGoodChart.{u} n → ExistsGoodChartInAmbient.{u} n

def IsDominatedByValuationSubring {F : Type*} [Field F] (V : ValuationSubring F) (R : Set F) : Prop :=
  ∀ x ∈ R, x ∈ V ∧ (x ∈ V.nonunits ↔ Statement.RankOne.IsNonunitIn R x)

def LocalUniformizationConclusion (k K K' : Type*) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
    (ω₀ : Ω[K⁄k]) (ν' : ValuationSubring K') (S : Subalgebra k K') : Prop :=
  ∃ (_ : IsRegularLocalRing S) (r' : ℕ) (nb : Fin r' → S), IsPartOfRegularSystem nb ∧
    (∀ a : Fin r' → ℤ, ν'.valuation (∏ i, ((nb i : S) : K') ^ (a i)) = 1 → a = 0) ∧
    ∃ ιS : K →+* FractionRing S, (∀ z, fractionRingToField S (ιS z) = algebraMap K K' z) ∧ IsSimpleAlongBoundaryAt k S ιS ω₀ nb

def LocalUniformization (n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (ω₀ : Ω[K⁄k]), IsCodimOneFoliationData k K n ω₀ →
    ∀ ν : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ ν) →
    ∀ (mX : ℕ) (yX : Fin (mX + 1) → K), Statement.RankOne.IsProjectiveModel k yX →
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Algebra k K') (_ : IsScalarTower k K K'),
      FiniteDimensional K K' ∧
      ∃ (ν' : ValuationSubring K') (mW : ℕ) (yW : Fin (mW + 1) → K'),
        ν'.comap (algebraMap K K') = ν ∧
        Statement.RankOne.IsProjectiveModel k yW ∧ Statement.RankOne.IsNormalModel k yW ∧ Statement.RankOne.ModelDominates k yW yX ∧
        (∃ S : Subalgebra k K', Statement.RankOne.IsLocalRingOfModel k yW S ∧ IsDominatedByValuationSubring ν' (S : Set K')) ∧
        ∀ S : Subalgebra k K', Statement.RankOne.IsLocalRingOfModel k yW S → IsDominatedByValuationSubring ν' (S : Set K') →
          LocalUniformizationConclusion k K K' ω₀ ν' S

def LocalUniformizationAllDimensions : Prop := ∀ n : ℕ, 1 ≤ n → LocalUniformization.{u} n

def LocalUniformizationOfExistsGoodChart : Prop := ∀ n : ℕ, ExistsGoodChart.{u} n → LocalUniformization.{u} n

section Admissible

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

def IsHenselizationOf (O₀ O : Type u) [CommRing O₀] [IsLocalRing O₀] [CommRing O] [Algebra O₀ O] : Prop :=
  ∃ _ : HenselianLocalRing O, IsLocalHom (algebraMap O₀ O) ∧
    ∀ (B : Type u) [CommRing B] [HenselianLocalRing B] (f : O₀ →+* B), IsLocalHom f →
      ∃! g : O →+* B, IsLocalHom g ∧ g.comp (algebraMap O₀ O) = f

def IsBaseFieldEmbedding (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] (ιK : K →+* FractionRing O) : Prop :=
  ∀ c : k, ιK (algebraMap k K c) = algebraMap k (FractionRing O) c

def FractionEmbeddingsCompatible {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] (f : A →+* B)
    (ιA : K →+* FractionRing A) (ιB : K →+* FractionRing B) : Prop :=
  ∀ (z : K) (a b : A), ιA z * algebraMap A _ b = algebraMap A _ a →
    ιB z * algebraMap B _ (f b) = algebraMap B _ (f a)

variable (O : Type u) [CommRing O] [IsDomain O] [Algebra k O]

def IsRegularEssFiniteType (ιK : K →+* FractionRing O) : Prop :=
  IsRegularLocalRing O ∧ Algebra.EssFiniteType k O ∧ IsBaseFieldEmbedding k K O ιK ∧
    (letI := ιK.toAlgebra; FiniteDimensional K (FractionRing O))

def IsHenselizationOfRegularEssFiniteType (ιK : K →+* FractionRing O) : Prop :=
  IsBaseFieldEmbedding k K O ιK ∧ (letI := ιK.toAlgebra; Algebra.IsAlgebraic K (FractionRing O)) ∧
    ∃ (O₀ : Type u) (_ : CommRing O₀) (_ : Algebra k O₀) (_ : IsRegularLocalRing O₀) (_ : Algebra O₀ O)
      (_ : IsScalarTower k O₀ O), Algebra.EssFiniteType k O₀ ∧ IsHenselizationOf O₀ O

def IsLocalizationOfRegularOrHenselization (ιK : K →+* FractionRing O) : Prop :=
  ∃ (O₁ : Type u) (_ : CommRing O₁) (_ : IsDomain O₁) (_ : Algebra k O₁) (ι₁ : K →+* FractionRing O₁),
    (IsRegularEssFiniteType k K O₁ ι₁ ∨ IsHenselizationOfRegularEssFiniteType k K O₁ ι₁) ∧
    ∃ (p : Ideal O₁) (_ : p.IsPrime) (_ : Algebra O₁ O) (_ : IsScalarTower k O₁ O),
      IsLocalization.AtPrime O p ∧ FractionEmbeddingsCompatible K (algebraMap O₁ O) ι₁ ιK

def IsCompletionOrPowerSeriesOfAdmissible (ιK : K →+* FractionRing O) : Prop :=
  IsBaseFieldEmbedding k K O ιK ∧
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (d : ℕ) (t : Fin d → κ) (N : ℕ),
      AlgebraicIndependent k t ∧ Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range t)) κ ∧
      Nonempty (O ≃ₐ[k] MvPowerSeries (Fin N) κ)

def IsAdmissibleNonFormal (ιK : K →+* FractionRing O) : Prop := IsRegularEssFiniteType k K O ιK ∨ IsHenselizationOfRegularEssFiniteType k K O ιK ∨ IsLocalizationOfRegularOrHenselization k K O ιK

def IsAdmissible (ιK : K →+* FractionRing O) : Prop := IsAdmissibleNonFormal k K O ιK ∨ IsCompletionOrPowerSeriesOfAdmissible k K O ιK

end Admissible

def IsCoordinateSystem (k : Type*) [Field k] {O : Type*} [CommRing O] [IsLocalRing O] [Algebra k O] {r' e' d : ℕ}
    (nb : Fin r' → O) (nl : Fin e' → O) (t : Fin d → O) : Prop :=
  Ideal.span (Set.range nb ∪ Set.range nl) = maximalIdeal O ∧
    (((r' + e' : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim O ∧
    AlgebraicIndependent k (fun j => residue O (t j)) ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun j => residue O (t j))) (ResidueField O)

def coordinateFamily {O : Type*} {r' e' d : ℕ} (nb : Fin r' → O) (nl : Fin e' → O) (t : Fin d → O) :
    Fin r' ⊕ Fin e' ⊕ Fin d → O
  | .inl i => nb i
  | .inr (.inl l) => nl l
  | .inr (.inr j) => t j

def logFrame {k O : Type*} [Field k] [CommRing O] [Algebra k O] {r' e' d : ℕ} (nb : Fin r' → O)
    (δ : Fin r' ⊕ Fin e' ⊕ Fin d → Derivation k O O) : Fin r' ⊕ Fin e' ⊕ Fin d → Derivation k O O
  | .inl i => nb i • δ (.inl i)
  | a => δ a

def NumCoordinatesEqTranscendenceDegree : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (ω₀ : Ω[K⁄k]), IsCodimOneFoliationData k K n ω₀ →
    ∀ (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] (ιK : K →+* FractionRing O),
      IsAdmissibleNonFormal k K O ιK → ∀ {r' e' d : ℕ} (nb : Fin r' → O) (nl : Fin e' → O) (t : Fin d → O),
        IsCoordinateSystem k nb nl t → r' + e' + d = n

def DerivationsFreeOnDualBasis : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] (ιK : K →+* FractionRing O),
      IsAdmissible k K O ιK → ∀ {r' e' d : ℕ} (nb : Fin r' → O) (nl : Fin e' → O) (t : Fin d → O),
        IsCoordinateSystem k nb nl t →
        ∃ δ : Fin r' ⊕ Fin e' ⊕ Fin d → Derivation k O O,
          (∀ a b, δ a (coordinateFamily nb nl t b) = if a = b then 1 else 0) ∧
          (∀ δ' : Fin r' ⊕ Fin e' ⊕ Fin d → Derivation k O O,
            (∀ a b, δ' a (coordinateFamily nb nl t b) = if a = b then 1 else 0) → δ' = δ) ∧
          ∀ V : Derivation k O O, ∃! c : Fin r' ⊕ Fin e' ⊕ Fin d → O, V = ∑ a, c a • δ a

def LogDerivationsFreeOnLogFrame : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] (ιK : K →+* FractionRing O),
      IsAdmissible k K O ιK → ∀ {r' e' d : ℕ} (nb : Fin r' → O) (nl : Fin e' → O) (t : Fin d → O),
        IsCoordinateSystem k nb nl t → ∀ δ : Fin r' ⊕ Fin e' ⊕ Fin d → Derivation k O O,
          (∀ a b, δ a (coordinateFamily nb nl t b) = if a = b then 1 else 0) →
          ∃ b : Module.Basis (Fin r' ⊕ Fin e' ⊕ Fin d) O (logDerivations k O nb),
            (∀ a, (b a : Derivation k O O) = logFrame nb δ a) ∧
            (∀ a a', ⁅logFrame nb δ a, logFrame nb δ a'⁆ = 0) ∧
            (∀ V V' : Derivation k O O, V ∈ logDerivations k O nb → V' ∈ logDerivations k O nb → ⁅V, V'⁆ ∈ logDerivations k O nb) ∧
            ∀ ω : LogForms k O nb,
              valueIdeal ω = coeffIdeal (fun J : Fin 1 → _ => ω (b (J 0))) ∧
              differentialValueIdeal ω = coeffIdeal (exteriorDeriv (logFrame nb δ) (fun J : Fin 1 → _ => ω (b (J 0))))

def IsIntegrableLogForm {k O : Type*} [Field k] [CommRing O] [Algebra k O] {ι : Type*} {x : ι → O}
    (ω : LogForms k O x) : Prop :=
  ∀ V₁ V₂ V₃ W₁₂ W₁₃ W₂₃ : logDerivations k O x,
    (W₁₂ : Derivation k O O) = ⁅(V₁ : Derivation k O O), (V₂ : Derivation k O O)⁆ →
    (W₁₃ : Derivation k O O) = ⁅(V₁ : Derivation k O O), (V₃ : Derivation k O O)⁆ →
    (W₂₃ : Derivation k O O) = ⁅(V₂ : Derivation k O O), (V₃ : Derivation k O O)⁆ →
    let dω := fun V V' W : logDerivations k O x => (V : Derivation k O O) (ω V') - (V' : Derivation k O O) (ω V) - ω W
    ω V₁ * dω V₂ V₃ W₂₃ - ω V₂ * dω V₁ V₃ W₁₃ + ω V₃ * dω V₁ V₂ W₁₂ = 0

def NoCommonFactor {k O : Type*} [Field k] [CommRing O] [Algebra k O] {ι : Type*} {x : ι → O}
    (ω : LogForms k O x) : Prop :=
  ∀ g : O, (∀ V, g ∣ ω V) → IsUnit g

def ExistsSaturatedGenerator : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (ω₀ : Ω[K⁄k]), IsCodimOneFoliationData k K n ω₀ →
    ∀ (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] (ιK : K →+* FractionRing O)
      (hk : IsBaseFieldEmbedding k K O ιK), IsAdmissibleNonFormal k K O ιK → ∀ {r' : ℕ} (nb : Fin r' → O), IsPartOfRegularSystem nb →
        (∃ ω : LogForms k O nb, IsSaturatedGenerator ιK hk ω₀ ω) ∧
        (∀ ω ω' : LogForms k O nb, IsSaturatedGenerator ιK hk ω₀ ω → IsSaturatedGenerator ιK hk ω₀ ω' →
          ∃ e : Oˣ, ω' = (e : O) • ω) ∧
        ∀ ω : LogForms k O nb, IsSaturatedGenerator ιK hk ω₀ ω → NoCommonFactor ω ∧ IsIntegrableLogForm ω

def ValueIdealsIndependentOfUnitMultiple : Prop := FormClassesUnitMultipleInvariant.{u, u, 0}

def IsNonvanishingAt (k : Type*) [Field k] (O : Type*) [CommRing O] [IsDomain O] [Algebra k O] {K : Type*}
    [Field K] [Algebra k K] (ιK : K →+* FractionRing O) (ω₀ : Ω[K⁄k]) {ι : Type*} (nb : ι → O) : Prop :=
  ∃ hk : (∀ c : k, ιK (algebraMap k K c) = algebraMap k (FractionRing O) c),
    ∃ ω : LogForms k O nb, IsSaturatedGenerator ιK hk ω₀ ω ∧ IsNonvanishing ω

def IsSingularUnitDifferentialAt (k : Type*) [Field k] (O : Type*) [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra k O] {K : Type*}
    [Field K] [Algebra k K] (ιK : K →+* FractionRing O) (ω₀ : Ω[K⁄k]) {ι : Type*} (nb : ι → O) : Prop :=
  ∃ hk : (∀ c : k, ιK (algebraMap k K c) = algebraMap k (FractionRing O) c),
    ∃ ω : LogForms k O nb, IsSaturatedGenerator ιK hk ω₀ ω ∧ IsSingularUnitDifferential ω

def boundaryAtPrime {O : Type*} [CommRing O] {r' : ℕ} (nb : Fin r' → O) (p : Ideal O) [p.IsPrime] :
    {i : Fin r' // nb i ∈ p} → Localization.AtPrime p :=
  fun i => algebraMap O (Localization.AtPrime p) (nb i)

noncomputable def fractionRingToLocalization {O : Type*} [CommRing O] [IsDomain O] (p : Ideal O) [p.IsPrime] :
    FractionRing O →+* FractionRing (Localization.AtPrime p) :=
  fractionRingMapOfInjective (algebraMap O (Localization.AtPrime p))
    (IsLocalization.injective (M := p.primeCompl) _ (Ideal.primeCompl_le_nonZeroDivisors p))

open Classical in

def GeneratorUnderLocalization : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (ω₀ : Ω[K⁄k]), IsCodimOneFoliationData k K n ω₀ →
    ∀ (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] (ιK : K →+* FractionRing O)
      (hk : IsBaseFieldEmbedding k K O ιK), IsAdmissibleNonFormal k K O ιK → ∀ {r' : ℕ} (nb : Fin r' → O), IsPartOfRegularSystem nb →
      ∀ ω : LogForms k O nb, IsSaturatedGenerator ιK hk ω₀ ω →
      ∀ (p : Ideal O) [p.IsPrime] (hkp : IsBaseFieldEmbedding k K (Localization.AtPrime p) ((fractionRingToLocalization p).comp ιK))
        (ωp : LogForms k (Localization.AtPrime p) (boundaryAtPrime nb p)), IsSaturatedGenerator _ hkp ω₀ ωp →
        (∀ V : logDerivations k O nb, ∃ W : logDerivations k (Localization.AtPrime p) (boundaryAtPrime nb p),
          IsDerivationExtension (algebraMap O _) V.1 W.1) ∧
        Submodule.span (Localization.AtPrime p)
          {W : logDerivations k (Localization.AtPrime p) (boundaryAtPrime nb p) |
            ∃ V : logDerivations k O nb, IsDerivationExtension (algebraMap O _) V.1 W.1} = ⊤ ∧
        (∃ e : (Localization.AtPrime p)ˣ, ∀ (V : logDerivations k O nb) (W : logDerivations k (Localization.AtPrime p) (boundaryAtPrime nb p)),
          IsDerivationExtension (algebraMap O _) V.1 W.1 → ωp W = (e : Localization.AtPrime p) * algebraMap O _ (ω V)) ∧
        valueIdeal ωp = (valueIdeal ω).map (algebraMap O _) ∧
        valueIdeal ωp ⊔ differentialValueIdeal ωp = (valueIdeal ω ⊔ differentialValueIdeal ω).map (algebraMap O _)

def GeneratorUnderIndEtale : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (ω₀ : Ω[K⁄k]), IsCodimOneFoliationData k K n ω₀ →
    ∀ (O O' : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] [CommRing O'] [IsDomain O']
      [Algebra k O'] [IsLocalRing O'] [Algebra O O'] [IsScalarTower k O O'] (ιK : K →+* FractionRing O)
      (ιK' : K →+* FractionRing O') (hk : IsBaseFieldEmbedding k K O ιK) (hk' : IsBaseFieldEmbedding k K O' ιK'),
      IsAdmissibleNonFormal k K O ιK → IsAdmissibleNonFormal k K O' ιK' → FractionEmbeddingsCompatible K (algebraMap O O') ιK ιK' →
      Algebra.LocalIndEtale O O' →
      ∀ {r' : ℕ} (nb : Fin r' → O) (nb' : Fin r' → O') (un : Fin r' → O'ˣ), IsPartOfRegularSystem nb →
        (∀ i, nb' i = (un i : O') * algebraMap O O' (nb i)) →
      ∀ (ω : LogForms k O nb) (ω' : LogForms k O' nb'), IsSaturatedGenerator ιK hk ω₀ ω → IsSaturatedGenerator ιK' hk' ω₀ ω' →
        IsPartOfRegularSystem nb' ∧
        (∀ V : logDerivations k O nb, ∃ W : logDerivations k O' nb', IsDerivationExtension (algebraMap O O') V.1 W.1) ∧
        Submodule.span O' {W : logDerivations k O' nb' | ∃ V : logDerivations k O nb, IsDerivationExtension (algebraMap O O') V.1 W.1} = ⊤ ∧
        (∃ e : O'ˣ, ∀ (V : logDerivations k O nb) (W : logDerivations k O' nb'),
          IsDerivationExtension (algebraMap O O') V.1 W.1 → ω' W = (e : O') * algebraMap O O' (ω V)) ∧
        valueIdeal ω' = (valueIdeal ω).map (algebraMap O O') ∧
        valueIdeal ω' ⊔ differentialValueIdeal ω' = (valueIdeal ω ⊔ differentialValueIdeal ω).map (algebraMap O O') ∧
        (IsNonvanishing ω' ↔ IsNonvanishing ω) ∧ (IsSingularUnitDifferential ω' ↔ IsSingularUnitDifferential ω) ∧ (IsSimpleAlongBoundary ω' ↔ IsSimpleAlongBoundary ω)

def IsLocalCompletionMap (O O' : Type*) [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O'] [Algebra O O'] :
    Prop :=
  (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' ∧
    ∀ j : ℕ, Function.Bijective (Ideal.quotientMap ((maximalIdeal O ^ j).map (algebraMap O O')) (algebraMap O O')
      Ideal.le_comap_map)

def GeneratorUnderCompletion : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (ω₀ : Ω[K⁄k]), IsCodimOneFoliationData k K n ω₀ →
    ∀ (O O' : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] [CommRing O'] [IsDomain O']
      [Algebra k O'] [IsLocalRing O'] [Algebra O O'] [IsScalarTower k O O'] (ιK : K →+* FractionRing O)
      (ιK' : K →+* FractionRing O') (hk : IsBaseFieldEmbedding k K O ιK),
      IsAdmissibleNonFormal k K O ιK → IsCompletionOrPowerSeriesOfAdmissible k K O' ιK' → FractionEmbeddingsCompatible K (algebraMap O O') ιK ιK' → IsLocalCompletionMap O O' →
      ∀ {r' : ℕ} (nb : Fin r' → O) (nb' : Fin r' → O') (un : Fin r' → O'ˣ), IsPartOfRegularSystem nb →
        (∀ i, nb' i = (un i : O') * algebraMap O O' (nb i)) →
      ∀ (ω : LogForms k O nb) (ω' : LogForms k O' nb'), IsSaturatedGenerator ιK hk ω₀ ω →
        (∀ (V : logDerivations k O nb) (W : logDerivations k O' nb'), IsDerivationExtension (algebraMap O O') V.1 W.1 →
          ω' W = algebraMap O O' (ω V)) →
        (∀ V : logDerivations k O nb, ∃ W : logDerivations k O' nb', IsDerivationExtension (algebraMap O O') V.1 W.1) ∧
        Submodule.span O' {W : logDerivations k O' nb' | ∃ V : logDerivations k O nb, IsDerivationExtension (algebraMap O O') V.1 W.1} = ⊤ ∧
        NoCommonFactor ω' ∧ IsIntegrableLogForm ω' ∧
        valueIdeal ω' = (valueIdeal ω).map (algebraMap O O') ∧
        valueIdeal ω' ⊔ differentialValueIdeal ω' = (valueIdeal ω ⊔ differentialValueIdeal ω).map (algebraMap O O') ∧
        (IsNonvanishing ω' ↔ IsNonvanishing ω) ∧ (IsSingularUnitDifferential ω' ↔ IsSingularUnitDifferential ω) ∧ (IsSimpleAlongBoundary ω' ↔ IsSimpleAlongBoundary ω)

noncomputable def constantsToPowerSeries (O : Type*) [CommRing O] (N : ℕ) : O →+* MvPowerSeries (Fin N) O := MvPowerSeries.C

def GeneratorUnderPowerSeries : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O]
    (N : ℕ) [IsLocalRing (MvPowerSeries (Fin N) O)],
    (∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ) (d : ℕ) (t : Fin d → κ) (M : ℕ),
      AlgebraicIndependent k t ∧ Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range t)) κ ∧
      Nonempty (O ≃ₐ[k] MvPowerSeries (Fin M) κ)) →
    ∀ {r' : ℕ} (nb : Fin r' → O), IsPartOfRegularSystem nb →
    ∀ (ω : LogForms k O nb) (ω' : LogForms k (MvPowerSeries (Fin N) O) (fun i => constantsToPowerSeries O N (nb i))),
      NoCommonFactor ω → IsIntegrableLogForm ω →
      (∀ (V : logDerivations k O nb) (W : logDerivations k (MvPowerSeries (Fin N) O) (fun i => constantsToPowerSeries O N (nb i))),
        IsDerivationExtension (constantsToPowerSeries O N) V.1 W.1 → ω' W = constantsToPowerSeries O N (ω V)) →
      (∀ (W : logDerivations k (MvPowerSeries (Fin N) O) (fun i => constantsToPowerSeries O N (nb i))),
        (∀ a : O, (W : Derivation k (MvPowerSeries (Fin N) O) (MvPowerSeries (Fin N) O)) (constantsToPowerSeries O N a) = 0) → ω' W = 0) →
      (∀ V : logDerivations k O nb, ∃ W : logDerivations k (MvPowerSeries (Fin N) O) (fun i => constantsToPowerSeries O N (nb i)),
        IsDerivationExtension (constantsToPowerSeries O N) V.1 W.1 ∧ ∀ j, (W : Derivation k (MvPowerSeries (Fin N) O) (MvPowerSeries (Fin N) O)) (MvPowerSeries.X j) = 0) ∧
      NoCommonFactor ω' ∧ IsIntegrableLogForm ω' ∧
      valueIdeal ω' = (valueIdeal ω).map (constantsToPowerSeries O N) ∧
      valueIdeal ω' ⊔ differentialValueIdeal ω' = (valueIdeal ω ⊔ differentialValueIdeal ω).map (constantsToPowerSeries O N) ∧
      (IsNonvanishing ω' ↔ IsNonvanishing ω) ∧ (IsSingularUnitDifferential ω' ↔ IsSingularUnitDifferential ω) ∧ (IsSimpleAlongBoundary ω' ↔ IsSimpleAlongBoundary ω)

def badLocus {O : Type*} [CommRing O] (I₁ I₂ : Ideal O) (P : O) : Set (PrimeSpectrum O) :=
  {p | I₂ ≤ p.asIdeal} ∪ {p | ∃ q ∈ I₁.minimalPrimes, P ∉ q ∧ q ≤ p.asIdeal}

def BadLocusIdealTheory : Prop :=
  ∀ (O : Type u) [CommRing O] [IsNoetherianRing O] (I₁ I₂ : Ideal O) (P : O), I₁ ≤ I₂ →
    IsClosed (badLocus I₁ I₂ P) ∧
    (∀ p : PrimeSpectrum O, p ∈ badLocus I₁ I₂ P ↔ I₁ ≤ p.asIdeal ∧
      (I₂ ≤ p.asIdeal ∨ ∀ N : ℕ, algebraMap O (Localization.AtPrime p.asIdeal) P ^ N ∉
        I₁.map (algebraMap O (Localization.AtPrime p.asIdeal)))) ∧
    ∀ (O' : Type u) [CommRing O'] [IsNoetherianRing O'] [Algebra O O'] [Module.Flat O O'],
      badLocus (I₁.map (algebraMap O O')) (I₂.map (algebraMap O O')) (algebraMap O O' P) =
        PrimeSpectrum.comap (algebraMap O O') ⁻¹' badLocus I₁ I₂ P

open Classical in

def NonSimpleLocusEqBadLocus : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (ω₀ : Ω[K⁄k]), IsCodimOneFoliationData k K n ω₀ →
    ∀ (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] (ιK : K →+* FractionRing O)
      (hk : IsBaseFieldEmbedding k K O ιK), IsAdmissibleNonFormal k K O ιK → ∀ {r' : ℕ} (nb : Fin r' → O), IsPartOfRegularSystem nb →
      ∀ ω : LogForms k O nb, IsSaturatedGenerator ιK hk ω₀ ω →
        {p : PrimeSpectrum O | ¬ IsSimpleAlongBoundaryAt k (Localization.AtPrime p.asIdeal) ((fractionRingToLocalization p.asIdeal).comp ιK) ω₀
            (boundaryAtPrime nb p.asIdeal)} = badLocus (valueIdeal ω) (valueIdeal ω ⊔ differentialValueIdeal ω) (∏ i, nb i) ∧
        IsClosed (badLocus (valueIdeal ω) (valueIdeal ω ⊔ differentialValueIdeal ω) (∏ i, nb i))

open Classical in

def NonSimpleLocusEqBadLocusAffine : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (ω₀ : Ω[K⁄k]), IsCodimOneFoliationData k K n ω₀ →
    ∀ (Aff : Type u) [CommRing Aff] [IsDomain Aff] [Algebra k Aff], Algebra.FiniteType k Aff →
    ∀ (ιK : K →+* FractionRing Aff) (hk : IsBaseFieldEmbedding k K Aff ιK),
      (letI := ιK.toAlgebra; FiniteDimensional K (FractionRing Aff)) →
      (∀ (p : Ideal Aff) [p.IsPrime], IsRegularLocalRing (Localization.AtPrime p)) →
    ∀ {r' : ℕ} (nb : Fin r' → Aff),
      (∀ (p : Ideal Aff) [p.IsPrime], IsPartOfRegularSystem (boundaryAtPrime nb p)) →
      Module.Free Aff (logDerivations k Aff nb) →
    ∀ ω : LogForms k Aff nb, IsSaturatedGenerator ιK hk ω₀ ω →
      IsClosed (badLocus (valueIdeal ω) (valueIdeal ω ⊔ differentialValueIdeal ω) (∏ i, nb i)) ∧
      ∀ p : PrimeSpectrum Aff, p ∉ badLocus (valueIdeal ω) (valueIdeal ω ⊔ differentialValueIdeal ω) (∏ i, nb i) ↔
        IsSimpleAlongBoundaryAt k (Localization.AtPrime p.asIdeal) ((fractionRingToLocalization p.asIdeal).comp ιK) ω₀ (boundaryAtPrime nb p.asIdeal)

def ValueIdealParameterAndMonomial : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] (ιK : K →+* FractionRing O),
      IsAdmissible k K O ιK → ∀ {r' : ℕ} (nb : Fin r' → O), IsPartOfRegularSystem nb →
      ∀ ω : LogForms k O nb, NoCommonFactor ω → IsIntegrableLogForm ω → IsSingularUnitDifferential ω → IsSimpleAlongBoundary ω →
        1 ≤ r' ∧ ∃ (nn : O) (kk : Fin r' → ℕ), nn ∈ maximalIdeal O ∧
          IsPartOfRegularSystem (Sum.elim nb (fun _ : Fin 1 => nn)) ∧ kk ≠ 0 ∧
          valueIdeal ω = Ideal.span {nn, ∏ i, nb i ^ kk i}

def ValueIdealOfUnitDifferential : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : Type u) [CommRing O] [IsDomain O] [Algebra k O] [IsLocalRing O] (ιK : K →+* FractionRing O),
      IsAdmissible k K O ιK → ∀ {r' : ℕ} (nb : Fin r' → O), IsPartOfRegularSystem nb →
      ∀ ω : LogForms k O nb, IsIntegrableLogForm ω → IsSingularUnitDifferential ω →
      ∀ θ₁ θ₂ W : logDerivations k O nb, (W : Derivation k O O) = ⁅(θ₁ : Derivation k O O), (θ₂ : Derivation k O O)⁆ →
        IsUnit ((θ₁ : Derivation k O O) (ω θ₂) - (θ₂ : Derivation k O O) (ω θ₁) - ω W) →
        valueIdeal ω = Ideal.span {ω θ₁, ω θ₂} ∧
        (IsUnit ((θ₁ : Derivation k O O) (ω θ₂)) ∨ IsUnit ((θ₂ : Derivation k O O) (ω θ₁))) ∧
        (IsUnit ((θ₂ : Derivation k O O) (ω θ₁)) → IsPartOfRegularSystem (Sum.elim nb (fun _ : Fin 1 => ω θ₁)))

def IndEtaleOfLatticeAndTriangular : Prop :=
  ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (D : UniformizationData k Ω)
    (n : ℕ), D.IsValidInAmbient n → ∀ C : ChartData D, C.IsChart → (∀ i, C.toAmbient (C.monomialParam i) ≠ 0) → C.HasTriangularPresentation → C.IsIndEtaleAtCenter

def localizationInside {k R : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R] (P0 : Subalgebra k R) :
    Subalgebra k R :=
  Algebra.adjoin k {z | ∃ a ∈ P0, ∃ b ∈ P0, b ∉ maximalIdeal R ∧ z * b = a}

def IntersectionWithFiniteExtensionIsEssEtale : Prop :=
  ∀ (k κ R : Type u) [Field k] [CharZero k] [Field κ] [Algebra k κ] [CommRing R] [IsDomain R] [Algebra κ R]
    [Algebra k R] [IsScalarTower k κ R] (d N : ℕ) (tt : Fin d → κ) (v : Fin N → R),
    AlgebraicIndependent k tt → FiniteDimensional (IntermediateField.adjoin k (Set.range tt)) κ →
    IsHenselizationAtOrigin κ R v → ∀ [IsLocalRing R],
    let F0 : IntermediateField k (FractionRing R) := IntermediateField.adjoin k
      (Set.range (fun j => algebraMap R (FractionRing R) (algebraMap κ R (tt j))) ∪
        Set.range (fun i => algebraMap R (FractionRing R) (v i)))
    let P : Subalgebra k R := localizationInside (Algebra.adjoin k
      (Set.range (fun j => algebraMap κ R (tt j)) ∪ Set.range v))
    ∀ (K' : IntermediateField k (FractionRing R)) (s : Finset (FractionRing R)),
      K' = IntermediateField.adjoin k ((F0 : Set (FractionRing R)) ∪ (s : Set (FractionRing R))) →
      (∀ z ∈ s, IsAlgebraic F0 z) →
      let S' : Subalgebra k R := K'.toSubalgebra.comap (IsScalarTower.toAlgHom k R (FractionRing R))
      let Pt : Set R := {z | z ∈ S' ∧ IsIntegral P z}
      (∀ z : R, z ∈ S' ↔ ∃ a ∈ Pt, ∃ b ∈ Pt, b ∉ maximalIdeal R ∧ z * b = a) ∧
      ∃ hPS : P ≤ S', (letI := (Subalgebra.inclusion hPS).toRingHom.toAlgebra; Algebra.EssentiallyEtale P S') ∧
        ∃ _ : IsRegularLocalRing S',
        (∃ vS : Fin N → S', (∀ i, (vS i : R) = v i) ∧ Ideal.span (Set.range vS) = maximalIdeal S') ∧
        (maximalIdeal S').map S'.val.toRingHom = maximalIdeal R ∧
        Algebra.LocalIndEtale S' R ∧ Module.FaithfullyFlat S' R

end Foliation.CodimOne.Local.Statement
