import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def LogMonomialPresentation.castIdeal {π II II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : II R = II' R) (P : LogMonomialPresentation π II R) :
    LogMonomialPresentation π II' R :=
  ⟨P.coordinates, P.snc, P.coefficient', P.unit, P.unit_injective, P.initialSize, P.size, h.symm.trans P.presentation_eq, P.nondegenerate⟩

def hullIndices {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set (Fin P.coefficient') :=
  {j | _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' P.size j) = monomialHull π II R}

def residualExponents {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Set (Fin P.coordinates.r → ℕ) :=
  P.initialSize ∪ ⋃ (j : Fin P.coefficient') (_ : j ∉ hullIndices P), P.size j

def InNonMonomialLocus (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) (R : Subalgebra k K) : Prop :=
  II R ≠ monomialHull π II R ∧ ¬ OrderAtLeast π II R (ρ₀ + 1)

def RoundInput (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) : Prop :=
  SncSpace X π ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II ∧ IsLogMonomial π II X ∧ (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) ∧
    ∀ R ∈ X, II R ≠ monomialHull π II R → OrderAtLeast π II R ρ₀

def ResidualExponentsNonempty (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) : Prop :=
  ∀ R ∈ X, InNonMonomialLocus π II ρ₀ R → ∀ P : LogMonomialPresentation π II R, (residualExponents P).Nonempty

def ResidualExponentsHaveLeast (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) : Prop :=
  ∀ R ∈ X, InNonMonomialLocus π II ρ₀ R → ∀ P : LogMonomialPresentation π II R, ∃ b ∈ residualExponents P, ∀ b' ∈ residualExponents P, b ≤ b'

def ResidualPrincipalInput (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) : Prop :=
  RoundInput X π II ρ₀ ∧ ResidualExponentsNonempty X π II ρ₀ ∧ ResidualExponentsHaveLeast X π II ρ₀

def nonMonomialLocusGenericPoints (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) : Set (Subalgebra k K) :=
  {z | z ∈ X ∧ InNonMonomialLocus π II ρ₀ z ∧ ∀ R ∈ X, InNonMonomialLocus π II ρ₀ R → z ≤ R → R = z}

noncomputable def minTotalDegree {r : ℕ} (S : Set (Fin r → ℕ)) : ℕ := sInf ((fun b => ∑ i, b i) '' S)

noncomputable def residualDegree {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : ℕ :=
  minTotalDegree (residualExponents P) - minTotalDegree (P.initialSize ∪ ⋃ j, P.size j)

noncomputable def residualOrder (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : ℕ :=
  sInf {d | ∃ P : LogMonomialPresentation π II R, d = residualDegree P}

def ResidualMeasureLE (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ m : ℕ) : Prop :=
  (nonMonomialLocusGenericPoints X π II ρ₀).Finite ∧ ∑ᶠ z ∈ nonMonomialLocusGenericPoints X π II ρ₀, residualOrder π II z ≤ m

def NonMonomialLocusEmpty (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ) : Prop :=
  RoundInput X π II ρ₀ ∧ ∀ R ∈ X, ¬ InNonMonomialLocus π II ρ₀ R

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def ResidualExponentsIntrinsic : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K)
  (P P' : LogMonomialPresentation π II R), SncSpace X π → R ∈ X → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R → II R ≠ monomialHull π II R →
  Nat.card (hullIndices P) = Nat.card (hullIndices P') ∧
    _root_.Desingularization.LogRegularModels.spanIn R (monomial P.coordinates '' residualExponents P) = _root_.Desingularization.LogRegularModels.spanIn R (monomial P'.coordinates '' residualExponents P')

def ResidualMeasureFinite : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  ResidualPrincipalInput X π II ρ₀ → ∃ m, ResidualMeasureLE X π II ρ₀ m

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomialHull_congr {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : I R = I' R) :
    monomialHull π I R = monomialHull π I' R := by
  unfold monomialHull
  rw [h]

theorem orderAtLeast_congr {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {n : ℕ} (h : I R = I' R)
    (hr : OrderAtLeast π I R n) : OrderAtLeast π I' R n := by
  unfold OrderAtLeast at hr ⊢
  intro P
  have h1 := hr (LogMonomialPresentation.castIdeal h.symm P)
  rw [monomialHull_congr h] at h1
  exact h1

theorem orderAtLeast_congr_iff {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {n : ℕ} (h : I R = I' R) :
    OrderAtLeast π I R n ↔ OrderAtLeast π I' R n := by
  exact ⟨orderAtLeast_congr h, orderAtLeast_congr h.symm⟩

theorem inNonMonomialLocus_congr_iff {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {ρ₀ : ℕ} (h : I R = I' R) :
    InNonMonomialLocus π I ρ₀ R ↔ InNonMonomialLocus π I' ρ₀ R := by
  unfold InNonMonomialLocus
  rw [h, monomialHull_congr h, orderAtLeast_congr_iff h]

theorem residualExponents_castIdeal_symm {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : I R = I' R) (P : LogMonomialPresentation π I' R) :
    residualExponents (LogMonomialPresentation.castIdeal h.symm P) = residualExponents P := by
  unfold residualExponents hullIndices
  rw [monomialHull_congr h]
  rfl

theorem roundInput_congr {X : _root_.Desingularization.LogRegularModels.Model k K} {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h : ∀ R ∈ X, I R = I' R)
    (hr : RoundInput X π I ρ₀) : RoundInput X π I' ρ₀ := by
  obtain ⟨hS, hC, hL, hP, hO⟩ := hr
  refine ⟨hS, ?_, ?_, ?_, ?_⟩
  · intro A hA hAX
    obtain ⟨S, hSf, hSA, hS0, hSR⟩ := hC A hA hAX
    exact ⟨S, hSf, hSA, hS0, fun R hR => (h R (hAX hR)).symm.trans (hSR R hR)⟩
  · intro R hR
    obtain ⟨P⟩ := hL R hR
    exact ⟨LogMonomialPresentation.castIdeal (h R hR) P⟩
  · intro R hR
    obtain ⟨g, hg⟩ := hP R hR
    exact ⟨g, (monomialHull_congr (h R hR)).symm.trans hg⟩
  · intro R hR hne
    rw [← h R hR, ← monomialHull_congr (h R hR)] at hne
    exact orderAtLeast_congr (h R hR) (hO R hR hne)

theorem residualPrincipalInput_congr {X : _root_.Desingularization.LogRegularModels.Model k K} {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h : ∀ R ∈ X, I R = I' R)
    (hs : ResidualPrincipalInput X π I ρ₀) : ResidualPrincipalInput X π I' ρ₀ := by
  obtain ⟨hr, hne, hle⟩ := hs
  refine ⟨roundInput_congr h hr, ?_, ?_⟩
  · intro R hR hloc P
    have h1 := hne R hR ((inNonMonomialLocus_congr_iff (h R hR)).mpr hloc)
      (LogMonomialPresentation.castIdeal (h R hR).symm P)
    rwa [residualExponents_castIdeal_symm (h R hR) P] at h1
  · intro R hR hloc P
    obtain ⟨b, hb, hmin⟩ := hle R hR ((inNonMonomialLocus_congr_iff (h R hR)).mpr hloc)
      (LogMonomialPresentation.castIdeal (h R hR).symm P)
    rw [residualExponents_castIdeal_symm (h R hR) P] at hb hmin
    exact ⟨b, hb, hmin⟩

theorem residualExponents_castIdeal {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : I R = I' R) (P : LogMonomialPresentation π I R) :
    residualExponents (LogMonomialPresentation.castIdeal h P) = residualExponents P := by
  unfold residualExponents hullIndices
  rw [monomialHull_congr h]
  rfl

theorem residualDegree_castIdeal {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : I R = I' R) (P : LogMonomialPresentation π I R) :
    residualDegree (LogMonomialPresentation.castIdeal h P) = residualDegree P := by
  unfold residualDegree
  rw [residualExponents_castIdeal h P]
  rfl

theorem residualOrder_congr {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : I R = I' R) :
    residualOrder π I R = residualOrder π I' R := by
  unfold residualOrder
  congr 1
  ext d
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨LogMonomialPresentation.castIdeal h P, (residualDegree_castIdeal h P).symm⟩
  · rintro ⟨P, rfl⟩
    exact ⟨LogMonomialPresentation.castIdeal h.symm P, (residualDegree_castIdeal h.symm P).symm⟩

theorem nonMonomialLocusEmpty_congr {X : _root_.Desingularization.LogRegularModels.Model k K} {π I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h : ∀ R ∈ X, I R = I' R)
    (hs : NonMonomialLocusEmpty X π I ρ₀) : NonMonomialLocusEmpty X π I' ρ₀ := by
  obtain ⟨hr, hn⟩ := hs
  exact ⟨roundInput_congr h hr, fun R hR hloc => hn R hR ((inNonMonomialLocus_congr_iff (h R hR)).mpr hloc)⟩

def trivialTower (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : BlowupTower X π where
  length := 0
  spaces := fun _ => X
  divisors := fun _ => π
  centers := fun i => i.elim0
  space_zero := rfl
  divisor_zero := rfl
  blowup := fun i => i.elim0
  boundary := fun i => i.elim0
  permissible := fun i => i.elim0

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def ReachableByTower (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Q : _root_.Desingularization.LogRegularModels.Model k K → _root_.Desingularization.LogRegularModels.IdealSheaf k K → _root_.Desingularization.LogRegularModels.IdealSheaf k K → Prop) : Prop :=
  ∃ T : BlowupTower X π, T.CentersOffIdeal II ∧ T.Coordinates' II ∧ Q T.last T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II)

theorem coordinatesForPrincipal_of_coordinatesFor {π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : CoordinatesFor π II C R)
    (hp : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) : CoordinatesFor' π II C R := by
  intro P
  rcases h P with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2, hp⟩

theorem coordinatesForPrincipal_congr {π I I' C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : I R = I' R)
    (hc : CoordinatesFor' π I C R) : CoordinatesFor' π I' C R := by
  intro P
  have hm : monomialHull π I R = monomialHull π I' R := monomialHull_congr h
  rcases hc (LogMonomialPresentation.castIdeal h.symm P) with h1 | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [hm] at h1
      exact h1
    · rw [← h]
      unfold mulIdeal at h2 ⊢
      rw [← hm]
      exact h2
    · obtain ⟨g, hg⟩ := h3
      exact ⟨g, hm.symm.trans hg⟩

private theorem inv_mem_of_isUnit_subtype {S : Subring K} {x : K} (hx : x ∈ S) (h : IsUnit (⟨x, hx⟩ : S)) :
    x⁻¹ ∈ S := by
  obtain ⟨u, hu⟩ := h
  have h3 : ((u : S) : K) * (((u⁻¹ : Sˣ) : S) : K) = 1 := congrArg Subtype.val u.mul_inv
  rw [hu] at h3
  have h4 : x * (((u⁻¹ : Sˣ) : S) : K) = 1 := h3
  rw [← eq_inv_of_mul_eq_one_right h4]
  exact ((u⁻¹ : Sˣ) : S).2

private theorem exists_valuation_dominates_localizationAt {A : Subalgebra k K} (p : Ideal A) (hp : p.IsPrime) :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧
      _root_.Desingularization.LogRegularModels.Dominates O (_root_.Desingularization.LogRegularModels.localizationAt A p) := by
  let P : Ideal A.toSubring := p
  haveI : P.IsPrime := hp
  have hA : ∀ x ∈ A, x ∈ (LocalSubring.ofPrime A.toSubring P).toSubring :=
    fun x hx => LocalSubring.le_ofPrime A.toSubring p hx
  have h1 : ∀ x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p,
      x ∈ (LocalSubring.ofPrime A.toSubring P).toSubring := by
    let L' : Subalgebra k K :=
      { (LocalSubring.ofPrime A.toSubring P).toSubring with algebraMap_mem' := fun c => hA _ (A.algebraMap_mem c) }
    have hle : _root_.Desingularization.LogRegularModels.localizationAt A p ≤ L' := by
      rw [_root_.Desingularization.LogRegularModels.localizationAt]
      refine Algebra.adjoin_le (Set.union_subset (fun y hy => hA y hy) ?_)
      rintro y ⟨b, hb, rfl⟩
      exact inv_mem_of_isUnit_subtype (hA b b.2)
        (IsLocalization.map_units (LocalSubring.ofPrime A.toSubring P).toSubring (⟨b, hb⟩ : P.primeCompl))
    exact fun x hx => hle hx
  have h2 : ∀ x ∈ (LocalSubring.ofPrime A.toSubring P).toSubring,
      x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
    intro x hx
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj P.primeCompl
      (⟨x, hx⟩ : (LocalSubring.ofPrime A.toSubring P).toSubring)
    have hz' : x * ((s : A.toSubring) : K) = (a : K) := congrArg Subtype.val hz
    have hs0 : ((s : A.toSubring) : K) ≠ 0 := by
      intro h0
      apply s.2
      have : (s : A.toSubring) = 0 := Subtype.ext h0
      rw [this]
      exact p.zero_mem
    have hx' : x = (a : K) * ((s : A.toSubring) : K)⁻¹ := by
      rw [← hz']
      field_simp
    rw [hx', _root_.Desingularization.LogRegularModels.localizationAt]
    exact mul_mem (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨s, s.2, rfl⟩))
  obtain ⟨B, hB⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime A.toSubring P)
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hLB : ∀ x ∈ (LocalSubring.ofPrime A.toSubring P).toSubring, x ∈ B := fun x hx => hle hx
  let O : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun c => hLB _ (hA _ (A.algebraMap_mem c)) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, fun x hx => hLB x (h1 x hx), ?_⟩
  intro f hf
  unfold _root_.Desingularization.LogRegularModels.nonUnits _root_.Desingularization.LogRegularModels.IsUnitIn at hf ⊢
  obtain ⟨hfR, hfu⟩ := hf
  refine ⟨hLB f (h1 f hfR), ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfu
  refine ⟨hfR, hf0, h2 _ ?_⟩
  have hfL : f ∈ (LocalSubring.ofPrime A.toSubring P).toSubring := h1 f hfR
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfL⟩) :=
    IsUnit.of_mul_eq_one ⟨f⁻¹, hfi⟩ (Subtype.ext (by exact mul_inv_cancel₀ hf0))
  exact inv_mem_of_isUnit_subtype hfL (hloc.map_nonunit _ hu)

private theorem pullback_apply_of_isNormalVariety {X : _root_.Desingularization.LogRegularModels.Model k K}
    {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X I) {R : Subalgebra k K} (hR : R ∈ X) :
    _root_.Desingularization.LogRegularModels.pullback X I R = I R := by
  obtain ⟨⟨s, -, -, hs, hXs⟩, hsep⟩ := hX
  have hR' := hR
  rw [hXs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    intro R' hR''
    rw [hXs]
    exact Set.mem_biUnion hA hR''
  obtain ⟨S, -, -, -, hSR⟩ := hI A (hs A hA) hAX
  have hIR : I R = _root_.Desingularization.LogRegularModels.spanIn R S := hSR R hRA
  have key : ∀ R₀ ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R₀ → R₀ = R := by
    intro R₀ hR₀ hdom
    obtain ⟨p, hp, hRp⟩ := hRA
    obtain ⟨O, hO, hOR⟩ := exists_valuation_dominates_localizationAt p hp
    rw [← hRp] at hOR
    have hOR₀ : _root_.Desingularization.LogRegularModels.Dominates O R₀ :=
      ⟨le_trans hdom.1 hOR.1, hdom.2.trans hOR.2⟩
    exact (hsep R hR R₀ hR₀ O hO hOR hOR₀).symm
  have hdomR : _root_.Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩
  rw [_root_.Desingularization.LogRegularModels.pullback, hIR, _root_.Desingularization.LogRegularModels.spanIn,
    _root_.Desingularization.LogRegularModels.spanIn]
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨R₀, hR₀, hdom, hf⟩
    rw [key R₀ hR₀ hdom, hIR] at hf
    exact hf
  · apply Submodule.span_mono
    intro f hf
    refine ⟨R, hR, hdomR, ?_⟩
    rw [hIR]
    exact Submodule.subset_span hf

private theorem mulIdeal_apply_congr {C J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : J R = J' R) : mulIdeal C J R = mulIdeal C J' R := by
  unfold mulIdeal
  rw [h]

theorem reachableByTower_of_self {X : _root_.Desingularization.LogRegularModels.Model k K} {π I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Q : _root_.Desingularization.LogRegularModels.Model k K → _root_.Desingularization.LogRegularModels.IdealSheaf k K → _root_.Desingularization.LogRegularModels.IdealSheaf k K → Prop}
    (hQ : ∀ I', (∀ R ∈ X, I R = I' R) → Q X π I → Q X π I') (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X I)
    (hq : Q X π I) : ReachableByTower X π I Q := by
  refine ⟨trivialTower X π, fun i => i.elim0, fun i => i.elim0, ?_⟩
  exact hQ _ (fun R hR => (pullback_apply_of_isNormalVariety hX hI hR).symm) hq

end

section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def RoundMakingResidualNonempty : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → ReachableByTower X π II (fun X' D' I' => RoundInput X' D' I' ρ₀ ∧ ResidualExponentsNonempty X' D' I' ρ₀)

def RoundMakingResidualPrincipal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  RoundInput X π II ρ₀ → ResidualExponentsNonempty X π II ρ₀ → ReachableByTower X π II (fun X' D' I' => ResidualPrincipalInput X' D' I' ρ₀)

def RoundDecreasingResidualMeasure : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ m : ℕ),
  ResidualPrincipalInput X π II ρ₀ → ResidualMeasureLE X π II ρ₀ m → (∃ R ∈ X, InNonMonomialLocus π II ρ₀ R) →
  ReachableByTower X π II (fun X' D' I' => ResidualPrincipalInput X' D' I' ρ₀ ∧ ∃ m' < m, ResidualMeasureLE X' D' I' ρ₀ m')

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem reachableByTower_trans (hT : TowerConcatenation k) {K : Type u} [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {Q Q' : _root_.Desingularization.LogRegularModels.Model k K → _root_.Desingularization.LogRegularModels.IdealSheaf k K → _root_.Desingularization.LogRegularModels.IdealSheaf k K → Prop}
    (hQ' : ∀ X D I I', (∀ R ∈ X, I R = I' R) → Q' X D I → Q' X D I')
    (hS : SncSpace X π) (h1 : ReachableByTower X π II Q) (h2 : ∀ X' D' I', Q X' D' I' → ReachableByTower X' D' I' Q') :
    ReachableByTower X π II Q' := by
  obtain ⟨T, hT1, hT2, hq⟩ := h1
  obtain ⟨T', hT'1, hT'2, hq'⟩ := h2 _ _ _ hq
  obtain ⟨T'', hlast, hdiv, hidx, hpb⟩ := hT K X π T T' hS
  have hpbI := hpb II
  refine ⟨T'', ?_, ?_, ?_⟩
  · intro i
    rcases hidx i with ⟨j, hs, hd, hc⟩ | ⟨j, hs, hd, hc⟩
    · rw [hs, hd, hc]
      exact hT1 j
    · rw [hs, hd, hc]
      intro R hR h1R
      rw [mulIdeal_apply_congr (hpbI j.castSucc R hR).symm] at h1R
      exact hT'1 j R hR h1R
  · intro i
    rcases hidx i with ⟨j, hs, hd, hc⟩ | ⟨j, hs, hd, hc⟩
    · rw [hs, hd, hc]
      exact hT2 j
    · rw [hs, hd, hc]
      intro R hR h1R
      exact coordinatesForPrincipal_congr (hpbI j.castSucc R hR) (hT'2 j R hR h1R)
  · rw [hlast, hdiv]
    exact hQ' _ _ _ _ (fun R hR => hpbI (Fin.last _) R hR) hq'

theorem reachable_nonMonomialLocusEmpty_of_measure (hT : TowerConcatenation k) (hC : RoundDecreasingResidualMeasure k) {K : Type u} [Field K] [Algebra k K] (ρ₀ : ℕ) :
    ∀ m, ∀ (X : _root_.Desingularization.LogRegularModels.Model k K) (π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K), ResidualPrincipalInput X π II ρ₀ → ResidualMeasureLE X π II ρ₀ m →
      ReachableByTower X π II (fun X' D' I' => NonMonomialLocusEmpty X' D' I' ρ₀) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro X π II hs hm
    by_cases hex : ∃ R ∈ X, InNonMonomialLocus π II ρ₀ R
    · exact reachableByTower_trans hT (fun X D I I' h hq => nonMonomialLocusEmpty_congr h hq) hs.1.1
        (hC K X π II ρ₀ m hs hm hex)
        (fun X' D' I' hq => ih hq.2.choose hq.2.choose_spec.1 X' D' I' hq.1 hq.2.choose_spec.2)
    · exact reachableByTower_of_self (fun I' h hq => nonMonomialLocusEmpty_congr h hq) hs.1.1.1 hs.1.2.1
        ⟨hs.1, fun R hR hloc => hex ⟨R, hR, hloc⟩⟩

theorem logPrincipalizationRound_of_rounds (hT : TowerConcatenation k) (h0 : RoundMakingResidualNonempty k) (hN : RoundMakingResidualPrincipal k) (hMu : ResidualMeasureFinite k)
    (hC : RoundDecreasingResidualMeasure k) : LogMonomialRound' k := by
  intro K _ _ X π II ρ₀ hS hI hL hP hO
  have hr : RoundInput X π II ρ₀ := ⟨hS, hI, hL, hP, hO⟩
  have h1 : ReachableByTower X π II (fun X' D' I' => ResidualPrincipalInput X' D' I' ρ₀) :=
    reachableByTower_trans hT (fun X D I I' h hq => residualPrincipalInput_congr h hq) hS (h0 K X π II ρ₀ hr)
      (fun X' D' I' hq => hN K X' D' I' ρ₀ hq.1 hq.2)
  have h2 : ReachableByTower X π II (fun X' D' I' => NonMonomialLocusEmpty X' D' I' ρ₀) :=
    reachableByTower_trans hT (fun X D I I' h hq => nonMonomialLocusEmpty_congr h hq) hS h1
      (fun X' D' I' hq => by
        obtain ⟨m, hm⟩ := hMu K X' D' I' ρ₀ hq
        exact reachable_nonMonomialLocusEmpty_of_measure hT hC ρ₀ m X' D' I' hq hm)
  obtain ⟨T, hT1, hT2, hr', hn⟩ := h2
  refine ⟨T, hT1, hT2, hr'.2.2.2.1, fun R hR hne => ?_⟩
  by_contra hno
  exact hn R hR ⟨hne, hno⟩

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
