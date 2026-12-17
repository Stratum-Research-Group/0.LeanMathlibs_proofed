import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListClosure
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListLevels
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListOverlaps
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.depth_level {b₀ : ℕ} {L₀ : List (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r)} {par : ℕ → ℕ → ℕ × ℕ} (hpar : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.IsParentMap b₀ L₀ par)
    (h0 : ∀ i < L₀.length, (L₀[i]!).depth = 0) : ∀ d, ∀ i < (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d).length, ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[i]!).depth = d := by
  intro d
  induction d with
  | zero => exact h0
  | succ d ih =>
    intro i hi
    have hc := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level_succ_eq_child hpar d i hi
    refine hc.elim fun _ hc' => ?_
    rw [hc'.2.2]
    show ((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.level b₀ L₀ d)[(par d i).1]!).depth + 1 = d + 1
    rw [ih _ hc'.1]

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) (l : ℕ) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
  if h : l < N.depth + 1 then _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N.exceptionalGenerators N.residual ⟨l, h⟩ else ∅

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet_eq (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) (l : ℕ) (h : l < N.depth + 1) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet N l = _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N.exceptionalGenerators N.residual ⟨l, h⟩ := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet
  rw [dif_pos h]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.iteratedInversionInvariant_cast {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {s s' : ℕ}
    {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {zG' : Fin s' → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} {τ : Fin r → K}
    {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (h : s = s')
    (hz : ∀ l : Fin s', zG' l = zG ⟨l.val, h ▸ l.2⟩) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG' cπ nπ τ Dset dG := by
  subst h
  have : zG' = zG := funext fun l => hz l
  rw [this]
  exact id

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.centreLinks_congr {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C} {cidx : Fin r ↪ ℕ}
    {C₁ C₂ : Subalgebra A (FractionRing A)} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {cπ : FractionRing A}
    {nπ : Fin r → ℤ} {τ : Fin r → FractionRing A} (h : C₁ = C₂) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinks Sj IW pw CI cidx C₂ R cπ nπ τ → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinks Sj IW pw CI cidx C₁ R cπ nπ τ := by
  subst h
  exact id

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.OverlapClause (C₁ C₂ : Subalgebra A (FractionRing A)) (R₁ R₂ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) {sz : ℕ}
    (zG₁ zG₂ : Fin sz → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (cπ₁ cπ₂ : FractionRing A) (nπ₁ nπ₂ : Fin r → ℤ) : Prop :=
  (∃ (c : FractionRing A) (m : Fin r → ℤ), c ≠ 0 ∧ single m c ∈ R₁ ∧
    Algebra.adjoin k ((R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ R₂) =
      Algebra.adjoin k ((R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) ∧
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ R₂)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
    (fun x => single 0 x) '' (Algebra.adjoin A ((C₁ : Set (FractionRing A)) ∪ C₂) : Set (FractionRing A)) ∧
  (∀ l : Fin sz, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ R₂)) (zG₁ l) =
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ R₂)) (zG₂ l)) ∧
  (∀ D : Fin r, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ R₂))
      ((fun x : R₁ => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R₁ cπ₁ nπ₁ : Set R₁)) =
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ R₂))
      ((fun x : R₂ => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R₂ cπ₂ nπ₂ : Set R₂)))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.overlapClause_of_nodeOverlap {N N' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r} {T : ℕ} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N.toInversionNode N'.toInversionNode) (hs : N.depth = T) (hs' : N'.depth = T)
    {C₁ C₂ : Subalgebra A (FractionRing A)} (h₁ : C₁ = N.baseSubalgebra) (h₂ : C₂ = N'.baseSubalgebra) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.OverlapClause C₁ C₂ N.chart N'.chart (sz := T + 1) (fun l => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet N l.val) (fun l => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet N' l.val) N.piCoefficient N'.piCoefficient N.piExponent N'.piExponent := by
  subst h₁ h₂
  refine ⟨h.1, h.2.2.1, fun l => ?_, h.2.2.2.2.2.2⟩
  dsimp only
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet_eq N l.val (by omega), _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet_eq N' l.val (by omega)]
  exact h.2.2.2.2.1 l.val (by show l.val < N.depth + 1; omega) (by show l.val < N'.depth + 1; omega)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CanonicalClause (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
    (φ₁ φ₂ : FractionRing A →+* FractionRing A') (a : A')
    (C₁ C₂ : Subalgebra A (FractionRing A)) (R₁ R₂ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) {sz : ℕ}
    (zG₁ zG₂ : Fin sz → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (cπ₁ cπ₂ : FractionRing A) (nπ₁ nπ₂ : Fin r → ℤ) : Prop :=
  ∃ (c : FractionRing A') (m : Fin r → ℤ), c ≠ 0 ∧
    let B := Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}
    single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁ ∧
    Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂) =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}) ∧
    (∃ (c' : FractionRing A') (m' : Fin r → ℤ), c' ≠ 0 ∧ single m' c' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂ ∧
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂) =
        Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m'})) ∧
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂)) :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) =
      (fun x => single 0 x) ''
        (Algebra.adjoin k ((φ₁ '' (C₁ : Set (FractionRing A))) ∪ φ₂ '' (C₂ : Set (FractionRing A)) ∪ B) :
          Set (FractionRing A')) ∧
    (∀ l : Fin sz,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) '' zG₁ l) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) '' zG₂ l)) ∧
    (∀ D : Fin r,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) ''
          ((fun x : R₁ => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R₁ cπ₁ nπ₁ : Set R₁))) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) ''
          ((fun x : R₂ => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R₂ cπ₂ nπ₂ : Set R₂)))) ∧
    (∃ ψ : R₁ →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁, (∀ x : R₁, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R₁) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) =
      ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff)) ∧ ψ.Flat) ∧
    ∃ ψ' : R₂ →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂, (∀ x : R₂, ((ψ' x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R₂) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) =
      ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff)) ∧ ψ'.Flat

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.canonicalClause_of_nodeCanon (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
    (φ₁ φ₂ : FractionRing A →+* FractionRing A') (a : A') {N N' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r} {T : ℕ}
    (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ (Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹})
      N.toInversionNode N'.toInversionNode) (hs : N.depth = T) (hs' : N'.depth = T)
    {C₁ C₂ : Subalgebra A (FractionRing A)} (h₁ : C₁ = N.baseSubalgebra) (h₂ : C₂ = N'.baseSubalgebra) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CanonicalClause A' φ₁ φ₂ a C₁ C₂ N.chart N'.chart (sz := T + 1) (fun l => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet N l.val) (fun l => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet N' l.val)
      N.piCoefficient N'.piCoefficient N.piExponent N'.piExponent := by
  subst h₁ h₂
  refine h.1.elim fun c h1 => h1.elim fun m h2 => ⟨c, m, h2.1, h2.2.1, h2.2.2, h.2.1, h.2.2.1, fun l => ?_,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  dsimp only
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet_eq N l.val (by omega), _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.nodeGeneratorSet_eq N' l.val (by omega)]
  exact h.2.2.2.2.1 l.val (by show l.val < N.depth + 1; omega) (by show l.val < N'.depth + 1; omega)

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupTrees.CentreListOverlaps
