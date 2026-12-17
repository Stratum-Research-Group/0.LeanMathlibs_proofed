import Foliation.Curves.Local.ThickTowers.DerivedRequirements
import Foliation.Curves.Local.ThickTowers.ExponentInequalities
import Foliation.Curves.Local.Derivations.HenselisedBlockRing

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

structure RuleIngredients (F : MonomialFrame K) (T : BlockTower Ω) where

  tieCount : ℕ

  baseChart : TowerChart F T

  η0 : ℝ

  φ : ℝ
  φ' : ℝ
  τ : ℝ
  μ : ℝ

  exponentMargin : ℝ

  coeffsVanish : Bool

  breadth : T.Index → ℝ

  β : Fin T.numBlocks → ℝ

  remainderExponent : T.Index → ℝ
  remainderDeriv : T.Index → T.Index → Ω

  remainder : T.Index → Ω
  coordDeriv : T.Index → Ω
  remainderPoleBound : T.Index → ℝ
  coordDerivPoleBound : T.Index → ℝ

  centrePoleBound : T.Index → ℝ

  splitFactor : Ω

  lowPartExponent : ℝ
  lowPartCoeff : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → Ω

  constants : Finset Ω

  residueGenerators : Finset Ω

  constantPartFn : T.Index → (T.Index → Ω × ℝ) → Ω

def dataExponent {T : BlockTower Ω} (d : T.Index → Ω × ℝ) (p : T.Index) : ℝ := (d p).2

namespace RuleIngredients

variable {F : MonomialFrame K} {T : BlockTower Ω} (I : RuleIngredients F T)

noncomputable def indexList (T : BlockTower Ω) : List T.Index := (Finset.univ : Finset T.Index).toList

theorem mem_indexList (p : T.Index) : p ∈ indexList T := Finset.mem_toList.2 (Finset.mem_univ p)

def centreOffset (d : T.Index → Ω × ℝ) (p : T.Index) : Ω := (d p).1 - I.baseChart.center p

def centreDivisibilityExponentLowerBound (p : T.Index) : ℝ := Max.max (I.breadth p - I.η0) (I.baseChart.radius p)

open Classical in

noncomputable def centreDivisibilityExponent (d : T.Index → Ω × ℝ) (p : T.Index) : ℝ :=
  if h : ∃ N' : ℝ, N' ∈ divisibleValueGroup K ∧ I.centreDivisibilityExponentLowerBound p < N' ∧ ((N' : ℝ) : EReal) ≤ addVal (I.centreOffset d p) then h.choose
  else I.centreDivisibilityExponentLowerBound p + 1

def gap (d : T.Index → Ω × ℝ) (p : T.Index) : ℝ := I.breadth p - dataExponent d p

noncomputable def exponentShiftBelow (d : T.Index → Ω × ℝ) (l : ℕ) : ℝ :=
  ∑ p ∈ univ.filter (fun p : T.Index => p.1.val < l), (dataExponent d p - I.baseChart.radius p)

noncomputable def exponentShiftAbove (d : T.Index → Ω × ℝ) (l : ℕ) : ℝ :=
  ∑ p ∈ univ.filter (fun p : T.Index => l ≤ p.1.val), (dataExponent d p - I.baseChart.radius p)

noncomputable def tieGap (d : T.Index → Ω × ℝ) : ℝ :=
  ∑ p ∈ univ.filter (fun p : T.Index => p.1.val + 1 = I.tieCount), I.gap d p

noncomputable def rescalingExponent (d : T.Index → Ω × ℝ) : ℝ := if I.coeffsVanish then I.φ + I.tieGap d else I.φ

noncomputable def rescaledSplitOrder (d : T.Index → Ω × ℝ) : ℝ := I.rescalingExponent d - addValReal I.splitFactor

def Consecutive (p p' : T.Index) : Prop := I.tieCount ≤ p.1.val ∧ p.1 = p'.1 ∧ p'.2.val = p.2.val + 1

open Classical in

noncomputable def gapDifferences (d : T.Index → Ω × ℝ) : Finset ℝ :=
  ((univ ×ˢ univ).filter (fun pp : T.Index × T.Index => I.Consecutive pp.1 pp.2)).image
      (fun pp => I.gap d pp.1 - I.gap d pp.2) ∪
    (univ.filter (fun p : T.Index => I.tieCount ≤ p.1.val ∧ I.constantPartFn p d ≠ 0)).image
      (fun p => addValReal (I.constantPartFn p d) - I.φ')

noncomputable def minGapDifference (d : T.Index → Ω × ℝ) : ℝ := halfMinOver I.μ (I.gapDifferences d)

noncomputable def tieGapBound (d : T.Index → Ω × ℝ) : ℝ :=
  if 0 < I.minGapDifference d then Min.min (I.minGapDifference d) (Min.min I.exponentMargin (I.τ / 4)) else Min.min I.exponentMargin (I.τ / 4)

open Classical in

noncomputable def topLevelItems : List (ChartRequirement Ω) :=
  (indexList T).flatMap (fun p => if I.tieCount ≤ p.1.val then
      ((indexList T).flatMap fun p' => if p.1.val ≤ p'.1.val then [ChartRequirement.memMonomialMul (I.remainderExponent p) (I.remainderDeriv p p')] else []) ++
      [ChartRequirement.boundedPole (I.remainderPoleBound p) (I.remainder p), ChartRequirement.boundedPole (I.coordDerivPoleBound p) (I.coordDeriv p)]
    else []) ++
  [ChartRequirement.monomialUnit I.splitFactor] ++
  (Finset.univ : Finset (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index)).toList.map (fun e => ChartRequirement.memMonomialMul I.lowPartExponent (I.lowPartCoeff e))

open Classical in

noncomputable def indexItems (d : T.Index → Ω × ℝ) (p : T.Index) : List (ChartRequirement Ω) :=
  [ChartRequirement.boundedPole (I.centrePoleBound p) (I.baseChart.center p), ChartRequirement.memMonomialMul (I.centreDivisibilityExponent d p) (I.centreOffset d p)] ++
  (if I.tieCount ≤ p.1.val then [ChartRequirement.monomialUnit (I.constantPartFn p d)] else [])

noncomputable def evaluationItems (l : ℕ) (d : T.Index → Ω × ℝ) : List (ChartRequirement Ω) :=
  (indexList T).flatMap (fun p => if I.tieCount ≤ p.1.val then
    [ChartRequirement.mem (F.valuePow (I.remainderPoleBound p) * evalAlong F T d (I.remainderPoleBound p) l T.numBlocks (I.remainder p))] else [])

open Classical in

noncomputable def baseStaticItems : List (ChartRequirement Ω) :=
  (Finset.univ : Finset (Fin F.valueRank)).toList.map (fun l => ChartRequirement.exponentInLattice (I.baseChart.exponent l)) ++
  I.residueGenerators.toList.map ChartRequirement.residueConstant ++
  I.constants.toList.map ChartRequirement.residueConstant ++
  [ChartRequirement.exponentInLattice I.lowPartExponent, ChartRequirement.exponentInLattice (addValReal I.splitFactor)] ++
  (if I.coeffsVanish then [] else [ChartRequirement.exponentInLattice I.φ'])

noncomputable def baseTruncationItems (d : T.Index → Ω × ℝ) (l : ℕ) : List (ChartRequirement Ω) :=
  [ChartRequirement.exponentInLattice (I.exponentShiftBelow d l), ChartRequirement.exponentInLattice (I.exponentShiftAbove d l), ChartRequirement.positiveExponent (I.lowPartExponent - I.exponentShiftBelow d l - I.rescalingExponent d)]

open Classical in

noncomputable def baseCoordItems (d : T.Index → Ω × ℝ) (p : T.Index) : List (ChartRequirement Ω) :=
  [ChartRequirement.exponentInLattice (I.remainderExponent p), ChartRequirement.positiveExponent (I.remainderExponent p - dataExponent d p - I.rescaledSplitOrder d)] ++
  (if I.constantPartFn p d = 0 then [] else [ChartRequirement.exponentInLattice (addValReal (I.constantPartFn p d)), ChartRequirement.positiveExponent (addValReal (I.constantPartFn p d) - I.rescaledSplitOrder d)]) ++
  (indexList T).flatMap (fun s => if I.tieCount ≤ s.1.val ∧ s.1.val < p.1.val then
    (List.range (T.numBlocks + 1)).map (fun l => ChartRequirement.positiveExponent
      (-dataExponent d p + I.centreDivisibilityExponent d p - I.baseChart.radius s - I.exponentShiftBelow d l + I.remainderExponent s - I.rescaledSplitOrder d)) else []) ++
  (if I.coeffsVanish then (indexList T).flatMap (fun p' => if I.Consecutive p p' then
    [ChartRequirement.positiveExponent (dataExponent d p' - dataExponent d p - I.rescaledSplitOrder d)] else []) else [])

open Classical in

noncomputable def baseIndexItems (d : T.Index → Ω × ℝ) (p : T.Index) : List (ChartRequirement Ω) :=
  [ChartRequirement.exponentInLattice (I.centreDivisibilityExponent d p), ChartRequirement.exponentInLattice (dataExponent d p),
   ChartRequirement.positiveExponent (I.centreDivisibilityExponent d p - I.baseChart.radius p), ChartRequirement.positiveExponent (dataExponent d p - I.baseChart.radius p)] ++
  (if I.tieCount ≤ p.1.val then I.baseCoordItems d p else []) ++
  (if I.coeffsVanish = false ∧ p.1.val + 1 = I.tieCount then [ChartRequirement.positiveExponent (-I.φ' - dataExponent d p)] else [])

noncomputable def baseItems (d : T.Index → Ω × ℝ) : List (ChartRequirement Ω) :=
  I.baseStaticItems ++ [ChartRequirement.exponentInLattice (I.rescalingExponent d)] ++
  (List.range (T.numBlocks + 1)).flatMap (I.baseTruncationItems d) ++
  (indexList T).flatMap (I.baseIndexItems d)

open Classical in

noncomputable def requirementRules : ChartRequirementRules T := fun j d =>
  (if j = T.numBlocks then I.topLevelItems else []) ++
  (indexList T).flatMap (fun p => if p.1.val = j then I.indexItems d p else []) ++
  I.evaluationItems j d ++
  (if j = 0 then I.baseItems d else [])

noncomputable def ruleFamily (Q : ℝ → RequirementRules T) : RequirementRules T :=
  (toPrimitiveRules F I.requirementRules).union (withDataExponent Q I.rescalingExponent 0)

def admissibleData (b : Fin T.numBlocks) (d : T.Index → Ω × ℝ) : Set (BlockData Ω (T.blockLen b)) :=
  {db | IsBlockData K (T.stageField F b) (T.generator b) db ∧ (∀ t, I.baseChart.radius ⟨b, t⟩ ≤ db.radius t) ∧
    (I.tieCount ≤ b.val → (if I.coeffsVanish then
               ∀ t t' : Fin (T.blockLen b), t'.val = t.val + 1 → I.breadth ⟨b, t'⟩ - db.radius t' < I.breadth ⟨b, t⟩ - db.radius t
      else ∀ t t' : Fin (T.blockLen b), db.radius t' - t'.val * I.φ' = db.radius t - t.val * I.φ')) ∧
    (b.val + 1 = I.tieCount → I.coeffsVanish = true → ∀ t, I.breadth ⟨b, t⟩ - db.radius t < I.tieGapBound d)}

end RuleIngredients

end Foliation.Curves.Local.ThickTowers
