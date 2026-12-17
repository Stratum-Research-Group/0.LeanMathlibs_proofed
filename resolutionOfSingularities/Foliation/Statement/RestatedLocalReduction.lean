import Mathlib
import Foliation.Compat.Torification.ToricLogRegularity
namespace Foliation.Statement end Foliation.Statement

open IsLocalRing TensorProduct

universe u v

namespace Foliation.Statement.Restated

section GEN
variable {k : Type u} [Field k] {O : Type v} [CommRing O] [Algebra k O] [IsLocalRing O]

def stableMaxIdealSet (TT : Submodule O (Derivation k O O)) : Set O :=
  {f | f ∈ maximalIdeal O ∧ ∀ X ∈ TT, X f ∈ maximalIdeal O}

noncomputable def stableCotangent (TT : Submodule O (Derivation k O O)) :
    Submodule (ResidueField O) (CotangentSpace O) :=
  Submodule.span (ResidueField O)
    {z | ∃ f : maximalIdeal O, (f : O) ∈ stableMaxIdealSet TT ∧ (maximalIdeal O).toCotangent f = z}

def MapsIntoMaxIdeal (X : Derivation k O O) : Prop := ∀ f, X f ∈ maximalIdeal O

noncomputable def linearPartOnMaxIdeal (X : Derivation k O O) (hX : MapsIntoMaxIdeal X) :
    maximalIdeal O →ₗ[O] CotangentSpace O where
  toFun f := (maximalIdeal O).toCotangent ⟨X f, hX f⟩
  map_add' f g := by
    rw [← map_add]; congr 1; ext; simp
  map_smul' a f := by
    have h1 : (⟨X ((a • f : maximalIdeal O) : O), hX _⟩ : maximalIdeal O) =
        a • (⟨X f, hX f⟩ : maximalIdeal O) + ⟨(f : O) * X a, Ideal.mul_mem_left _ _ (hX a)⟩ := by
      ext; simp [Derivation.leibniz, smul_eq_mul]
    have h2 : (maximalIdeal O).toCotangent ⟨(f : O) * X a, Ideal.mul_mem_left _ _ (hX a)⟩ = 0 :=
      (Ideal.toCotangent_eq_zero _ _).mpr (by simpa [pow_two] using Ideal.mul_mem_mul f.2 (hX a))
    simp only [RingHom.id_apply]
    rw [h1, map_add, map_smul, h2, add_zero]

theorem maxIdeal_smul_le_ker_linearPartOnMaxIdeal (X : Derivation k O O) (hX : MapsIntoMaxIdeal X) :
    (maximalIdeal O • ⊤ : Submodule O (maximalIdeal O)) ≤ LinearMap.ker (linearPartOnMaxIdeal X hX) := by
  refine Submodule.smul_le.mpr fun r hr y _ => ?_
  rw [LinearMap.mem_ker, map_smul]
  change r • (maximalIdeal O).toCotangent ⟨X y, hX y⟩ = 0
  rw [← map_smul, Ideal.toCotangent_eq_zero]
  simpa [pow_two, smul_eq_mul] using Ideal.mul_mem_mul hr (hX y)

noncomputable def linearPartOverRing (X : Derivation k O O) (hX : MapsIntoMaxIdeal X) :
    CotangentSpace O →ₗ[O] CotangentSpace O :=
  Submodule.liftQ _ (linearPartOnMaxIdeal X hX) (maxIdeal_smul_le_ker_linearPartOnMaxIdeal X hX)

noncomputable def linearPart (X : Derivation k O O) (hX : MapsIntoMaxIdeal X) :
    Module.End (ResidueField O) (CotangentSpace O) :=
  LinearMap.extendScalarsOfSurjective IsLocalRing.residue_surjective (linearPartOverRing X hX)

theorem linearPart_toCotangent (X : Derivation k O O) (hX : MapsIntoMaxIdeal X) (f : maximalIdeal O) :
    linearPart X hX ((maximalIdeal O).toCotangent f) = (maximalIdeal O).toCotangent ⟨X f, hX f⟩ := rfl

abbrev _root_.Foliation.Statement.ResidueFieldAlgClosure (O : Type v) [CommRing O] [IsLocalRing O] := AlgebraicClosure (ResidueField O)

noncomputable def stableCotangentBaseChange (TT : Submodule O (Derivation k O O)) :
    Submodule (ResidueFieldAlgClosure O) (ResidueFieldAlgClosure O ⊗[ResidueField O] CotangentSpace O) :=
  Submodule.span (ResidueFieldAlgClosure O) ((fun z => (1 : ResidueFieldAlgClosure O) ⊗ₜ[ResidueField O] z) '' (stableCotangent TT : Set (CotangentSpace O)))

def IsStronglyGood (TT : Submodule O (Derivation k O O)) : Prop :=
  ∀ (s : ℕ) (X : Fin s → Derivation k O O) (hT : ∀ j, X j ∈ TT) (hX : ∀ j, MapsIntoMaxIdeal (X j))
    (c : Fin s → ResidueFieldAlgClosure O),
    (∃ l : TT →ₗ[O] ResidueField O,
      ∑ j, c j * algebraMap (ResidueField O) (ResidueFieldAlgClosure O) (l ⟨X j, hT j⟩) ≠ 0) →
    ¬ ∃ N : ℕ, ∀ z ∈ stableCotangentBaseChange TT,
      ((∑ j, c j • (linearPart (X j) (hX j)).baseChange (ResidueFieldAlgClosure O)) ^ N) z = 0

end GEN

section InL
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]

def IsUnitIn (R : Subalgebra k L) (v : L) : Prop := v ∈ R ∧ v ≠ 0 ∧ v⁻¹ ∈ R

def nonunitSet (R : Subalgebra k L) : Set L := {x | x ∈ R ∧ ¬ IsUnitIn R x}

def localizationIn (A : Subalgebra k L) (p : Ideal A) : Subalgebra k L :=
  Algebra.adjoin k ((A : Set L) ∪ {x | ∃ b : A, b ∉ p ∧ x = (b : L)⁻¹})

def normalizationIn (O : Subalgebra k L) (E : IntermediateField k L) : Subalgebra k L :=
  (integralClosure O L).restrictScalars k ⊓ E.toSubalgebra

def fractionFieldIn (O : Subalgebra k L) : IntermediateField k L := IntermediateField.adjoin k (O : Set L)

def laurentMonomial {ι : Type*} [Fintype ι] (b : ι → L) (al : ι → ℤ) : L := ∏ i, b i ^ al i

def natMonomial {ι : Type*} [Fintype ι] (b : ι → L) (al : ι → ℕ) : L := ∏ i, b i ^ al i

def IsUnitTimesMonomial (R : Subalgebra k L) {ι : Type*} [Fintype ι] (b : ι → L) (z : L) : Prop :=
  ∃ v, IsUnitIn R v ∧ ∃ al : ι → ℕ, z = v * natMonomial b al

def IsUnitTimesLaurentMonomial (R : Subalgebra k L) {ι : Type*} [Fintype ι] (b : ι → L) (z : L) : Prop :=
  ∃ v, IsUnitIn R v ∧ ∃ al : ι → ℤ, z = v * laurentMonomial b al

def MemAwayProduct (R : Subalgebra k L) {ι : Type*} [Fintype ι] (b : ι → L) (z : L) : Prop :=
  ∃ N : ℕ, (∏ i, b i) ^ N * z ∈ R

def restrictDerivation (R : Subalgebra k L) (D : Derivation k L L) (hD : ∀ x ∈ R, D x ∈ R) :
    Derivation k R R :=
  Derivation.mk'
    { toFun := fun x => ⟨D x, hD x x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
    (fun x y => by ext; simp [Derivation.leibniz, smul_eq_mul])

variable (K : IntermediateField k L) (F : Submodule K (Derivation k K K))

def extendedFoliation : Set (Derivation k L L) :=
  {D | ∃ D₀ ∈ F, ∀ x : K, D (x : L) = ((D₀ x : K) : L)}

noncomputable def foliationOverFractionField (O : Subalgebra k L) : Submodule (fractionFieldIn O) (Derivation k L L) :=
  Submodule.span (fractionFieldIn O) (extendedFoliation K F)

def logarithmicFieldSet (O : Subalgebra k L) {ι : Type*} (b : ι → L) : Set (Derivation k L L) :=
  {D | D ∈ foliationOverFractionField K F O ∧ (∀ x ∈ O, D x ∈ O) ∧ ∀ i, ∃ y ∈ O, D (b i) = b i * y}

theorem smul_mem_foliationOverFractionField (O : Subalgebra k L) {r : L} (hr : r ∈ O) {D : Derivation k L L}
    (hD : D ∈ foliationOverFractionField K F O) : r • D ∈ foliationOverFractionField K F O := by
  have hr' : r ∈ fractionFieldIn O := IntermediateField.subset_adjoin k _ hr
  have := Submodule.smul_mem (foliationOverFractionField K F O) (⟨r, hr'⟩ : fractionFieldIn O) hD
  convert this using 1

def logarithmicFields (O : Subalgebra k L) {ι : Type*} (b : ι → L) : Submodule O (Derivation k O O) where
  carrier := {X | ∃ D ∈ logarithmicFieldSet K F O b, ∀ x : O, ((X x : O) : L) = D x}
  add_mem' := by
    rintro X Y ⟨D, ⟨hD1, hD2, hD3⟩, hX⟩ ⟨E, ⟨hE1, hE2, hE3⟩, hY⟩
    refine ⟨D + E, ⟨Submodule.add_mem _ hD1 hE1, fun x hx => ?_, fun i => ?_⟩, fun x => ?_⟩
    · simpa using O.add_mem (hD2 x hx) (hE2 x hx)
    · obtain ⟨y, hy, h⟩ := hD3 i; obtain ⟨z, hz, h'⟩ := hE3 i
      exact ⟨y + z, O.add_mem hy hz, by simp [h, h', mul_add]⟩
    · simp [hX x, hY x]
  zero_mem' := ⟨0, ⟨Submodule.zero_mem _, fun x _ => by simpa using O.zero_mem,
    fun i => ⟨0, O.zero_mem, by simp⟩⟩, fun x => by simp⟩
  smul_mem' := by
    rintro r X ⟨D, ⟨hD1, hD2, hD3⟩, hX⟩
    refine ⟨(r : L) • D, ⟨smul_mem_foliationOverFractionField K F O r.2 hD1, fun x hx => ?_, fun i => ?_⟩, fun x => ?_⟩
    · simpa using O.mul_mem r.2 (hD2 x hx)
    · obtain ⟨y, hy, h⟩ := hD3 i
      exact ⟨r * y, O.mul_mem r.2 hy, by simp [h]; ring⟩
    · simp [hX x]

def IsFreeStronglyGood (O : Subalgebra k L) {ι : Type*} (b : ι → L) : Prop :=
  ∃ h : IsLocalRing O, letI := h; Module.Free O (logarithmicFields K F O b) ∧ IsStronglyGood (logarithmicFields K F O b)

def IsPartOfRegularSystemOfParameters (O : Subalgebra k L) [IsLocalRing O] {ι : Type*} (b : ι → L) : Prop :=
  ∃ b' : ι → maximalIdeal O, (∀ i, ((b' i : O) : L) = b i) ∧
    LinearIndependent (ResidueField O) (fun i => (maximalIdeal O).toCotangent (b' i))

def kummerField (O : Subalgebra k L) {ι : Type*} (n : ι → L) (m : ℕ) : IntermediateField k L :=
  IntermediateField.adjoin k ((fractionFieldIn O : Set L) ∪ Set.range n ∪ {ζ | ζ ^ m = 1})

def IsLocalizedNormalization (O : Subalgebra k L) (E : IntermediateField k L) (Ot : Subalgebra k L) : Prop :=
  ∃ M : Ideal (normalizationIn O E), M.IsMaximal ∧ Ot = localizationIn (normalizationIn O E) M

def IsWeakKummerData (O : Subalgebra k L) {ι : Type*} (G n : ι → L) (m : ℕ) (Ot : Subalgebra k L) : Prop :=
  0 < m ∧ (∀ i, G i ∈ O) ∧ (∀ i, n i ^ m = G i) ∧ IsLocalizedNormalization O (kummerField O n m) Ot ∧
    ∃ h : IsRegularLocalRing Ot, letI := h.toIsLocalRing; IsPartOfRegularSystemOfParameters Ot n

def IsKummerGoodWeak (O : Subalgebra k L) {ι : Type*} (G n : ι → L) (m : ℕ) (Ot : Subalgebra k L) : Prop :=
  IsWeakKummerData O G n m Ot ∧ IsFreeStronglyGood K F Ot n

def IsInInertia (Ot : Subalgebra k L) (σ : L ≃ₐ[K] L) : Prop :=
  (∀ x, x ∈ Ot ↔ σ x ∈ Ot) ∧ ∀ x ∈ Ot, σ x - x ∈ nonunitSet Ot

def IsNormalizedKummerData (Ot : Subalgebra k L) {r' : ℕ} (n : Fin r' → L) : Prop :=
  ∀ al : Fin r' → ℤ, laurentMonomial n al ∈ K ↔ ∀ σ : L ≃ₐ[K] L, IsInInertia K Ot σ → σ (laurentMonomial n al) = laurentMonomial n al

def _root_.Foliation.Statement.IsKummerHomogeneous {r' : ℕ} (n : Fin r' → L) (y : L) : Prop :=
  ∃ k₀ ∈ K, ∃ al : Fin r' → ℤ, y = k₀ * laurentMonomial n al

end InL

section Data
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]
variable {Ω : Type u} [NormedField Ω] [Algebra k Ω]

noncomputable def negLogNorm (a : Ω) : ℝ := -Real.log ‖a‖

def residueFieldOfCentre {A : Subalgebra k L} (w0 : A →ₐ[k] Ω) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range w0)

noncomputable def rationalValueGroup {A : Subalgebra k L} (w0 : A →ₐ[k] Ω) : Submodule ℚ ℝ :=
  Submodule.span ℚ (negLogNorm '' {z | z ∈ Set.range w0 ∧ z ≠ 0})

def HasResidueTrdeg {A : Subalgebra k L} (w0 : A →ₐ[k] Ω) (d : ℕ) : Prop :=
  ∃ t : Fin d → Ω, (∀ j, t j ∈ residueFieldOfCentre w0) ∧ (∀ j, ‖t j‖ ≤ 1) ∧
    (∀ P : MvPolynomial (Fin d) k, P ≠ 0 → ‖MvPolynomial.aeval t P‖ = 1) ∧
    ∀ a ∈ residueFieldOfCentre w0, ‖a‖ ≤ 1 → ∃ P : Polynomial (MvPolynomial (Fin d) k), P ≠ 0 ∧
      ‖(P.map (MvPolynomial.aeval t).toRingHom).eval a‖ < 1

structure IsCompletedRankOneValuation {A : Subalgebra k L} (pT : Ideal A) (w0 : A →ₐ[k] Ω) : Prop where
  ultrametric : IsUltrametricDist Ω
  le_one : ∀ a, ‖w0 a‖ ≤ 1
  ker : RingHom.ker w0 = pT
  nontrivial : ∃ a, w0 a ≠ 0 ∧ ‖w0 a‖ < 1
  norm_algebraMap_eq_one : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1
  algClosed : IsAlgClosed Ω
  complete : CompleteSpace Ω
  dense : Dense {z : Ω | IsAlgebraic (residueFieldOfCentre w0) z}

structure IsPreReductionDatum (n ρ r d : ℕ) (K : IntermediateField k L) (F : Submodule K (Derivation k K K))
    (A : Subalgebra k L) (pT : Ideal A) {r' : ℕ} (m : ℕ) (G nn : Fin r' → L) (w0 : A →ₐ[k] Ω)
    (Mon : Finset A) (Pos : Finset ℝ) (Div : Finset A) : Prop where

  alg : Algebra.IsAlgebraic K L

  trdeg : Algebra.trdeg k K = n

  rank : Module.finrank K F = ρ
  rank_le : ρ ≤ n
  involutive : ∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F

  base_le : A ≤ K.toSubalgebra
  base_fg : A.FG
  base_normal : IsIntegrallyClosed A
  base_fraction : fractionFieldIn A = K
  centre_prime : pT.IsPrime

  weakData : ∃ Ot : Subalgebra k L, IsWeakKummerData (localizationIn A pT) G nn m Ot ∧ IsNormalizedKummerData K Ot nn

  valuation : IsCompletedRankOneValuation pT w0
  rationalRank_eq : Module.finrank ℚ (rationalValueGroup w0) = r
  residueTrdeg_eq : HasResidueTrdeg w0 d

  monomials_not_mem_centre : ∀ g ∈ Mon, g ∉ pT
  positiveValues_pos : ∀ p ∈ Pos, p ∈ rationalValueGroup w0 ∧ 0 < p
  divisors_mem_centre : ∀ g ∈ Div, g ∈ pT

  exists_monomial_mul_root_integral : ∀ i, ∃ s ∈ Mon, IsIntegral A ((s : L) * nn i)

  exists_monomial_positive_value : ∃ g ∈ Mon, ‖w0 g‖ < 1 ∧ negLogNorm (w0 g) ∈ Pos

structure IsReductionDatum (n ρ r d : ℕ) (K : IntermediateField k L) (F : Submodule K (Derivation k K K))
    (A : Subalgebra k L) (pT : Ideal A) {r' : ℕ} (m : ℕ) (G nn : Fin r' → L) (w0 : A →ₐ[k] Ω)
    (Mon : Finset A) (Pos : Finset ℝ) (Div : Finset A) : Prop
    extends IsPreReductionDatum n ρ r d K F A pT m G nn w0 Mon Pos Div where
  kummerGood : ∃ Ot : Subalgebra k L, IsKummerGoodWeak K F (localizationIn A pT) G nn m Ot ∧ IsNormalizedKummerData K Ot nn

end Data

section Chart
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]
variable {Ω : Type u} [NormedField Ω] [Algebra k Ω]

def IsHenselizationOf (P R : Subalgebra k L) : Prop :=
  ∃ hPR : P ≤ R, IsLocalRing P ∧ HenselianLocalRing R ∧
    IsLocalHom (Subalgebra.inclusion hPR) ∧
    ∀ (H : Type u) [CommRing H] [HenselianLocalRing H] (f : P →+* H), IsLocalHom f →
      ∃! g : R →+* H, IsLocalHom g ∧ g.comp (Subalgebra.inclusion hPR).toRingHom = f

structure RationalChart (k L Ω : Type u) [Field k] [Field L] [Algebra k L] [NormedField Ω] [Algebra k Ω]
    (r r' d : ℕ) where
  numFree : ℕ
  coeffField : IntermediateField k L
  residueTranscendence : Fin d → L
  params : Fin r → L
  kummerParams : Fin r' → L
  freeParams : Fin numFree → L
  ring : Subalgebra k L
  evalMap : ring →ₐ[k] Ω
  baseParams : Fin r → L
  exponents : Fin r → Fin r → ℚ
  freeCoords : Fin numFree → L
  centers : Fin numFree → L
  freeExponents : Fin numFree → Fin r → ℤ
  polyArity : Fin numFree → ℕ
  polyArgs : (p : Fin numFree) → Fin (polyArity p) → L
  poly : (p : Fin numFree) → Polynomial (MvPolynomial (Fin (polyArity p)) k)
  rootOrder : ℕ

namespace RationalChart
variable {r r' d : ℕ} (C : RationalChart k L Ω r r' d)

def vars : Fin r ⊕ Fin r' ⊕ Fin C.numFree → L := Sum.elim C.params (Sum.elim C.kummerParams C.freeParams)

noncomputable def localizedPolynomialRing : Subalgebra k L :=
  Algebra.adjoin k ((C.coeffField : Set L) ∪ Set.range C.vars ∪
    {z | ∃ Q : MvPolynomial (Fin r ⊕ Fin r' ⊕ Fin C.numFree) C.coeffField, MvPolynomial.constantCoeff Q ≠ 0 ∧
      z = (MvPolynomial.aeval C.vars Q)⁻¹})

def boundary : Fin r ⊕ Fin r' → L := Sum.elim C.params C.kummerParams

noncomputable def eval (z : L) : Ω := by
  classical exact if h : z ∈ C.ring then C.evalMap ⟨z, h⟩ else 0

def baseMonomial (p : Fin C.numFree) : L := laurentMonomial C.params (C.freeExponents p)

noncomputable def evalPoly (p : Fin C.numFree) : Polynomial L := (C.poly p).map (MvPolynomial.aeval (C.polyArgs p)).toRingHom

end RationalChart

structure IsRationalChart (n r d : ℕ) (K : IntermediateField k L) (A : Subalgebra k L) (pT : Ideal A) {r' : ℕ} (m : ℕ)
    (nn : Fin r' → L) (w0 : A →ₐ[k] Ω) (Mon : Finset A) (Pos : Finset ℝ) (Div : Finset A)
    (C : RationalChart k L Ω r r' d) : Prop where

  dim_eq : r + r' + C.numFree + d = n

  tt_mem : ∀ j, C.residueTranscendence j ∈ C.coeffField
  tt_indep : AlgebraicIndependent k C.residueTranscendence
  coeffField_finite : (∀ z ∈ C.coeffField, IsAlgebraic (IntermediateField.adjoin k (Set.range C.residueTranscendence)) z) ∧
    ∃ S : Finset L, C.coeffField = IntermediateField.adjoin k (Set.range C.residueTranscendence ∪ (S : Set L))

  vars_indep : AlgebraicIndependent C.coeffField C.vars

  isHenselization : IsHenselizationOf C.localizedPolynomialRing C.ring

  base_le : A ≤ C.ring
  roots_mem : ∀ i, nn i ∈ C.ring

  eval_extends : ∀ a : A, C.eval (a : L) = w0 a
  eval_norm_le : ∀ z : C.ring, ‖C.evalMap z‖ ≤ 1
  eval_local : ∀ z : C.ring, ¬ IsUnit z → ‖C.evalMap z‖ < 1

  baseParams_mem : ∀ j, C.baseParams j ∈ K ∧ C.baseParams j ≠ 0
  params_pow_eq : ∀ i, ∀ N : ℕ, 0 < N → (∀ j, ((N : ℚ) * C.exponents i j).den = 1) →
    C.params i ^ N = ∏ j, C.baseParams j ^ ((N : ℚ) * C.exponents i j).num

  eval_params_ne_zero : ∀ i, C.eval (C.params i) ≠ 0
  values_linearIndependent : LinearIndependent ℤ (fun i => negLogNorm (C.eval (C.params i)))
  values_mem : ∀ i, negLogNorm (C.eval (C.params i)) ∈ rationalValueGroup w0
  positiveValues_span : ∀ p ∈ Pos, ∃ cf : Fin r → ℕ, (∀ i, 1 ≤ cf i) ∧ p = ∑ i, (cf i : ℝ) * negLogNorm (C.eval (C.params i))

  monomials_isUnitTimesMonomial : ∀ g ∈ Mon, IsUnitTimesMonomial C.ring C.params (g : L)

  divisors_mem : ∀ g ∈ Div, ∃ h ∈ C.ring, (g : L) = (∏ i, C.params i) * h

  kummerParams_eq : ∀ i, ∃ al : Fin r → ℤ, C.kummerParams i * laurentMonomial C.params al = nn i

  freeParams_eq : ∀ p, C.freeParams p * C.baseMonomial p = C.freeCoords p - C.centers p
  freeCoords_homogeneous : ∀ p, IsKummerHomogeneous K nn (C.freeCoords p)
  centres_eq : ∀ p, C.centers p = 0 ∨
    (C.freeCoords p ∈ K ∧ (∀ i, C.polyArgs p i ∈ K) ∧ AlgebraicIndependent k (C.polyArgs p) ∧ Irreducible (C.poly p) ∧
      (C.evalPoly p).eval (C.centers p) = 0 ∧
      (∀ a', (C.evalPoly p).IsRoot a' → MemAwayProduct C.ring C.params a') ∧
      IsUnitTimesLaurentMonomial C.ring C.params (MvPolynomial.aeval (C.polyArgs p) (C.poly p).leadingCoeff) ∧
      (∀ a' a'', (C.evalPoly p).IsRoot a' → (C.evalPoly p).IsRoot a'' → a' ≠ a'' →
        IsUnitTimesLaurentMonomial C.ring C.params (a' - a'') ∧
        ((a' - a'') / C.baseMonomial p ∈ C.ring ∨ C.baseMonomial p / (a' - a'') ∈ C.ring)))

  rational_over_base : ∀ z, (z ∈ Set.range C.baseParams ∨ z ∈ Set.range C.residueTranscendence ∨ (∃ p i, z = C.polyArgs p i) ∨ z ∈ Set.range C.freeCoords) →
    ∃ f : L, ∃ g : A, z = f / (g : L) ∧ IsKummerHomogeneous K nn f ∧ IsIntegral A f ∧ (g : L) ≠ 0 ∧
      IsUnitTimesMonomial C.ring C.params (g : L)

  rootOrder_spec : 0 < C.rootOrder ∧ m ∣ C.rootOrder ∧ (∀ i j, ((C.rootOrder : ℚ) * C.exponents i j).den = 1) ∧ ∀ ζ : L, ζ ^ C.rootOrder = 1 → ζ ∈ C.coeffField

end Chart

def LocalReduction (n : ℕ) : Prop :=
  ∀ (k L Ω : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] [IsAlgClosed L]
    [NormedField Ω] [Algebra k Ω]
    (ρ r d : ℕ) (K : IntermediateField k L) (F : Submodule K (Derivation k K K)) (A : Subalgebra k L)
    (pT : Ideal A) (r' m : ℕ) (G nn : Fin r' → L) (w0 : A →ₐ[k] Ω) (Mon : Finset A) (Pos : Finset ℝ)
    (Div : Finset A),
    IsReductionDatum n ρ r d K F A pT m G nn w0 Mon Pos Div →
    ∃ C : RationalChart k L Ω r r' d, IsRationalChart n r d K A pT m nn w0 Mon Pos Div C ∧ IsFreeStronglyGood K F C.ring C.boundary

section Cor
open Desingularization.LogRegularModels

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]
variable {Ω : Type u} [NormedField Ω] [Algebra k Ω]

def mapToAmbient (K : IntermediateField k L) (R : Subalgebra k K) : Subalgebra k L := R.map K.val

def toAmbient (K : IntermediateField k L) (AK : Subalgebra k K) (a : AK) : mapToAmbient K AK :=
  ⟨((a : K) : L), Subalgebra.mem_map.mpr ⟨a, a.2, rfl⟩⟩

def IsModel {K : Type u} [Field K] [Algebra k K] (X W : Model k K) (piX : IdealSheaf k K) : Prop :=
  ∃ J : IdealSheaf k K, IsCoherentIdeal X J ∧ IsCosupportedIn X J piX ∧ W = normalizedBlowup X J ∧
    ∀ R ∈ W, ∃ g : K, g ≠ 0 ∧ pullback X piX R = spanIn R {g}

def IsFrame {K : Type u} [Field K] [Algebra k K] (X : Model k K) (piX : IdealSheaf k K) (W : Model k K)
    (β : IdealSheaf k K) : Prop :=
  IsNormalVariety X ∧ (∀ R ∈ X, IsRegularLocalRing R) ∧ IsCoherentIdeal X piX ∧ (∀ R ∈ X, radical R (piX R) = piX R) ∧
    (∃ R ∈ X, (1 : K) ∈ piX R) ∧ IsModel X W piX ∧
    IsCoherentIdeal W β ∧ IsCosupportedIn W β (pullback X piX) ∧ ∀ R ∈ W, radical R (β R) = β R

def IsBoundaryBlowupIdeal {K : Type u} [Field K] [Algebra k K] (W : Model k K) (β J : IdealSheaf k K) : Prop :=
  IsCoherentIdeal W J ∧ IsCosupportedIn W J β

def valuationsOnFrame {K : Type u} [Field K] [Algebra k K] (W : Model k K) (β : IdealSheaf k K) : Set (SeminormPoint k K) :=
  {w | (w.R ∈ W ∧ (1 : K) ∈ β w.R ∧ ∃ R ∈ W, w.HasCenter R) ∧ idealNorm W β w = Real.exp (-1)}

def IsKummerGoodStrong (K : IntermediateField k L) (F : Submodule K (Derivation k K K)) (O : Subalgebra k L)
    {ι : Type*} [Fintype ι] (G n : ι → L) (m : ℕ) (Ot : Subalgebra k L) (fpi : L) : Prop :=
  IsKummerGoodWeak K F O G n m Ot ∧ ∃ v, IsUnitIn Ot v ∧ ∃ a : ι → ℕ, (∀ i, 0 < a i) ∧ fpi = v * natMonomial n a

namespace RationalChart
variable {r r' d : ℕ} (C : RationalChart k L Ω r r' d)

noncomputable def adjoinRootsField (K : IntermediateField k L) (nn : Fin r' → L) : IntermediateField K L :=
  IntermediateField.adjoin K ({ζ | ζ ^ C.rootOrder = 1} ∪ Set.range C.params ∪ Set.range nn ∪
    {z | ∃ p, C.centers p ≠ 0 ∧ (C.evalPoly p).IsRoot z})

noncomputable def ringInAdjoinRootsField (K : IntermediateField k L) (nn : Fin r' → L) : Subalgebra k L :=
  C.ring ⊓ ((C.adjoinRootsField K nn).restrictScalars k).toSubalgebra

noncomputable def localizedResiduePolynomialRing : Subalgebra k L :=
  Algebra.adjoin k ((IntermediateField.adjoin k (Set.range C.residueTranscendence) : Set L) ∪ Set.range C.vars ∪
    {z | ∃ Q : MvPolynomial (Fin r ⊕ Fin r' ⊕ Fin C.numFree) (IntermediateField.adjoin k (Set.range C.residueTranscendence)),
      MvPolynomial.constantCoeff Q ≠ 0 ∧ z = (MvPolynomial.aeval C.vars Q)⁻¹})

noncomputable def kummerExtension (K : IntermediateField k L) : IntermediateField k L :=
  IntermediateField.adjoin k ((K : Set L) ∪ {ζ | ζ ^ C.rootOrder = 1} ∪ Set.range C.params ∪ Set.range C.kummerParams)

end RationalChart

def _root_.Foliation.Statement.IsRootOfUnityAnyOrder (ζ : L) : Prop := ∃ N : ℕ, 0 < N ∧ ζ ^ N = 1

def RelativeReductionWithoutGoodness : Prop :=
  ∀ (k L Ω : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] [IsAlgClosed L]
    [NormedField Ω] [Algebra k Ω]
    (n ρ r d : ℕ) (K : IntermediateField k L) (F : Submodule K (Derivation k K K))
    (X : Model k K) (piX : IdealSheaf k K) (W : Model k K) (β : IdealSheaf k K) (fr : Bool) (w : SeminormPoint k K)
    (AK : Subalgebra k K) (pT : Ideal (mapToAmbient K AK)) (r' m : ℕ) (G nn : Fin r' → L)
    (w0 : mapToAmbient K AK →ₐ[k] Ω) (Mon : Finset (mapToAmbient K AK)) (Pos : Finset ℝ) (Div : Finset (mapToAmbient K AK))
    (C : RationalChart k L Ω r r' d),
    IsPreReductionDatum n ρ r d K F (mapToAmbient K AK) pT m G nn w0 Mon Pos Div →
    IsRationalChart n r d K (mapToAmbient K AK) pT m nn w0 Mon Pos Div C →
    (fr = true → IsFrame X piX W β ∧ w ∈ valuationsOnFrame W β ∧
      ∀ R₀ ∈ W, w.HasCenter R₀ → ∀ f ∈ β R₀, ∃ h ∈ C.ring, ((f : K) : L) = (∏ i, C.params i) * h) →
    (fr = false → IsNormalVariety W ∧ w.R ∈ W) →
    IsAffineChart AK → spec AK ⊆ W → (∃ R₀ ∈ spec AK, w.HasCenter R₀) →
    (∀ a : AK, ‖w0 (toAmbient K AK a)‖ = w.v a) →

    (FiniteDimensional K (C.adjoinRootsField K nn) ∧ IsGalois K (C.adjoinRootsField K nn) ∧
      (∀ z ∈ C.adjoinRootsField K nn, z ∈ fractionFieldIn C.ring) ∧
      ∀ σ : L ≃ₐ[K] L, (∀ j, σ (C.residueTranscendence j) = C.residueTranscendence j) ∧
        (∀ i, ∃ ζ, IsRootOfUnityAnyOrder ζ ∧ σ (C.params i) = ζ * C.params i) ∧
        (∀ i, ∃ ζ, IsRootOfUnityAnyOrder ζ ∧ σ (C.kummerParams i) = ζ * C.kummerParams i) ∧
        (∀ p, ∃ ζ, IsRootOfUnityAnyOrder ζ ∧
          (C.centers p = 0 → σ (C.freeParams p) = ζ * C.freeParams p) ∧
          (C.centers p ≠ 0 → σ (C.freeParams p) = ζ⁻¹ * (C.freeParams p + (C.centers p - σ (C.centers p)) / C.baseMonomial p)))) ∧

    (∃ M : Ideal (normalizationIn C.localizedResiduePolynomialRing ((C.adjoinRootsField K nn).restrictScalars k)),
        (∀ z, z ∈ M ↔ (z : L) ∈ nonunitSet C.ring) ∧
        C.ringInAdjoinRootsField K nn = localizationIn (normalizationIn C.localizedResiduePolynomialRing ((C.adjoinRootsField K nn).restrictScalars k)) M) ∧
      (∃ h : C.localizedResiduePolynomialRing ≤ C.ringInAdjoinRootsField K nn, letI := (Subalgebra.inclusion h).toRingHom.toAlgebra;
        Algebra.FormallyEtale C.localizedResiduePolynomialRing (C.ringInAdjoinRootsField K nn)) ∧
      (∃ h : IsRegularLocalRing (C.ringInAdjoinRootsField K nn), letI := h.toIsLocalRing;
        ∃ v : Fin r ⊕ Fin r' ⊕ Fin C.numFree → C.ringInAdjoinRootsField K nn, (∀ j, ((v j : C.ringInAdjoinRootsField K nn) : L) = C.vars j) ∧
          maximalIdeal (C.ringInAdjoinRootsField K nn) = Ideal.span (Set.range v)) ∧
      (∃ h : C.ringInAdjoinRootsField K nn ≤ C.ring, IsLocalHom (Subalgebra.inclusion h) ∧
        (letI := (Subalgebra.inclusion h).toRingHom.toAlgebra; Algebra.FormallyEtale (C.ringInAdjoinRootsField K nn) C.ring) ∧
        ∀ z ∈ nonunitSet C.ring, z ∈ Submodule.span C.ring (nonunitSet (C.ringInAdjoinRootsField K nn))) ∧

    (∃ J : IdealSheaf k K, IsCoherentIdeal W J ∧ (fr = true → IsCosupportedIn W J β) ∧
      ∃ JA : Set K, JA.Finite ∧ JA ⊆ AK ∧ (∃ f ∈ JA, f ≠ 0) ∧
        {R | R ∈ normalizedBlowup W J ∧ ∃ R' ∈ spec AK, Dominates R R'} = normalizedBlowup (spec AK) (fun R => spanIn R JA) ∧
        (∃ b : Fin r → ℕ, (∀ f ∈ JA, ((f : K) : L) ∈ Submodule.span (C.ringInAdjoinRootsField K nn) {natMonomial C.params b}) ∧
          natMonomial C.params b ∈ Submodule.span (C.ringInAdjoinRootsField K nn) ((fun f : K => (f : L)) '' JA)) ∧
        ∃ R₁ ∈ normalizedBlowup W J, w.HasCenter R₁ ∧ (∀ z : K, z ∈ R₁ ↔ (z : L) ∈ C.ringInAdjoinRootsField K nn) ∧
          (∀ z ∈ R₁, ∃ f ∈ AK, ∃ g ∈ AK, z = f / g ∧ IsUnitTimesMonomial C.ring C.params ((g : K) : L)) ∧

          IsWeakKummerData (mapToAmbient K R₁) (fun i => C.boundary i ^ C.rootOrder) C.boundary C.rootOrder (C.ringInAdjoinRootsField K nn ⊓ (C.kummerExtension K).toSubalgebra) ∧
          (∃ h : C.ringInAdjoinRootsField K nn ⊓ (C.kummerExtension K).toSubalgebra ≤ C.ringInAdjoinRootsField K nn,
            letI := (Subalgebra.inclusion h).toRingHom.toAlgebra;
            Algebra.FormallyEtale (C.ringInAdjoinRootsField K nn ⊓ (C.kummerExtension K).toSubalgebra : Subalgebra k L) (C.ringInAdjoinRootsField K nn)) ∧
          (∃ h : C.ringInAdjoinRootsField K nn ⊓ (C.kummerExtension K).toSubalgebra ≤ C.ring, IsLocalHom (Subalgebra.inclusion h) ∧
            letI := (Subalgebra.inclusion h).toRingHom.toAlgebra;
            Algebra.FormallyEtale (C.ringInAdjoinRootsField K nn ⊓ (C.kummerExtension K).toSubalgebra : Subalgebra k L) C.ring)) ∧

    (∀ σ : L ≃ₐ[K] L, IsInInertia K (C.ringInAdjoinRootsField K nn) σ → (∀ i, σ (C.params i) = C.params i) →
      (∀ i, σ (C.kummerParams i) = C.kummerParams i) → ∀ z ∈ C.adjoinRootsField K nn, σ z = z)

def RelativeReduction (n : ℕ) : Prop :=
  LocalReduction.{u} n →
  ∀ (k L Ω : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] [IsAlgClosed L]
    [NormedField Ω] [Algebra k Ω]
    (ρ r d : ℕ) (K : IntermediateField k L) (F : Submodule K (Derivation k K K))
    (X : Model k K) (piX : IdealSheaf k K) (W : Model k K) (β : IdealSheaf k K) (w : SeminormPoint k K)
    (AK : Subalgebra k K) (fpi : K) (pT : Ideal (mapToAmbient K AK)) (r' m : ℕ) (G nn : Fin r' → L)
    (w0 : mapToAmbient K AK →ₐ[k] Ω) (Mon : Finset (mapToAmbient K AK)) (Pos : Finset ℝ) (Div : Finset (mapToAmbient K AK)),
    IsFrame X piX W β → w ∈ valuationsOnFrame W β →
    IsAffineChart AK → spec AK ⊆ W → (∃ R₀ ∈ spec AK, w.HasCenter R₀) →
    fpi ∈ AK → (∀ R ∈ spec AK, pullback X piX R = spanIn R {fpi}) →
    (∀ a : AK, ‖w0 (toAmbient K AK a)‖ = w.v a) →
    (∀ z : K, z ∈ w.R ↔ (z : L) ∈ localizationIn (mapToAmbient K AK) pT) →

    Algebra.IsAlgebraic K L → Algebra.trdeg k K = n → Module.finrank K F = ρ → ρ ≤ n →
    (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →

    (∃ Ot : Subalgebra k L, IsKummerGoodStrong K F (localizationIn (mapToAmbient K AK) pT) G nn m Ot (fpi : L) ∧
      IsNormalizedKummerData K Ot nn) →

    IsCompletedRankOneValuation pT w0 → Module.finrank ℚ (rationalValueGroup w0) = r → HasResidueTrdeg w0 d →
    (∀ g ∈ Mon, g ∉ pT) → (∀ p ∈ Pos, p ∈ rationalValueGroup w0 ∧ 0 < p) → (∀ g ∈ Div, g ∈ pT) →
    ∃ J : IdealSheaf k K, IsBoundaryBlowupIdeal W β J ∧
    ∃ Mon' Pos' Div', Mon ⊆ Mon' ∧ Pos ⊆ Pos' ∧ Div ⊆ Div' ∧
      IsReductionDatum n ρ r d K F (mapToAmbient K AK) pT m G nn w0 Mon' Pos' Div' ∧
    ∃ C : RationalChart k L Ω r r' d,
      IsRationalChart n r d K (mapToAmbient K AK) pT m nn w0 Mon' Pos' Div' C ∧ IsFreeStronglyGood K F C.ring C.boundary ∧
      ∃ R₁ ∈ normalizedBlowup W J, w.HasCenter R₁ ∧

        (∀ z : K, z ∈ R₁ ↔ (z : L) ∈ C.ringInAdjoinRootsField K nn) ∧

        (∀ i, C.boundary i ^ C.rootOrder ∈ K) ∧
        (∃ Ot₁ : Subalgebra k L,
          IsKummerGoodStrong K F (mapToAmbient K R₁) (fun i => C.boundary i ^ C.rootOrder) C.boundary C.rootOrder Ot₁ (fpi : L)) ∧

        (∀ R₀ ∈ W, w.HasCenter R₀ → ∀ f ∈ β R₀, ∃ h ∈ C.ring, ((f : K) : L) = (∏ i, C.params i) * h) ∧

        ∀ g ∈ Mon, IsUnitTimesMonomial C.ring C.params (g : L)

end Cor

end Foliation.Statement.Restated
