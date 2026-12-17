import Foliation.Curves.Local.Derivations.LocalDerivationStatements

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

noncomputable def restrictDerivation (L : IntermediateField k Ω) (θ : Derivation k Ω Ω) : Derivation k L L := by
  classical
  exact if h : ∀ a ∈ L, θ a ∈ L then
    { toFun := fun a => ⟨θ a, h a a.2⟩
      map_add' := by intro a b; ext; simp
      map_smul' := by intro c a; ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := by
        intro a b; ext
        simp only [LinearMap.coe_mk, AddHom.coe_mk, IntermediateField.coe_mul, smul_eq_mul,
          IntermediateField.coe_add, Derivation.leibniz] }
  else 0

theorem restrictDerivation_apply {L : IntermediateField k Ω} {θ : Derivation k Ω Ω} (h : ∀ a ∈ L, θ a ∈ L)
    (a : L) : ((restrictDerivation L θ a : L) : Ω) = θ a := by
  classical
  simp only [restrictDerivation, dif_pos h]
  rfl

variable [IsUltrametricDist Ω] {K : IntermediateField k Ω}

structure RequirementRules (T : BlockTower Ω) where
  required : ℕ → (T.Index → Ω × ℝ) → Finset Ω
  latticeExponents : ℕ → (T.Index → Ω × ℝ) → Finset ℝ
  maxIdealExponents : ℕ → (T.Index → Ω × ℝ) → Finset ℝ
  residueConstants : ℕ → (T.Index → Ω × ℝ) → Finset Ω

def RequirementRules.IsAdmissible (F : MonomialFrame K) {T : BlockTower Ω} (Q : RequirementRules T) : Prop :=
  (∀ j, DependsOnlyAbove j (Q.required j) ∧ DependsOnlyAbove j (Q.latticeExponents j) ∧ DependsOnlyAbove j (Q.maxIdealExponents j) ∧ DependsOnlyAbove j (Q.residueConstants j)) ∧
  (∀ j d, (↑(Q.required j d) : Set Ω) ⊆ normLeOneIn (T.stageField F j)) ∧
  (∀ j d, ∀ e ∈ Q.latticeExponents j d, e ∈ divisibleValueGroup K) ∧
  (∀ j d, ∀ e ∈ Q.maxIdealExponents j d, e ∈ divisibleValueGroup K ∧ 0 < e) ∧
  (∀ j d, (↑(Q.residueConstants j d) : Set Ω) ⊆ residueCoordAlgClosure F)

def RequirementRules.Meets {F : MonomialFrame K} {T : BlockTower Ω} (Q : RequirementRules T) (c : TowerChart F T) : Prop :=
  ∀ j ≤ T.numBlocks, (↑(Q.required j c.dataPairs) : Set Ω) ⊆ c.stageRing j ∧ (∀ e ∈ Q.latticeExponents j c.dataPairs, e ∈ c.lattice) ∧
    (∀ e ∈ Q.maxIdealExponents j c.dataPairs, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧ (↑(Q.residueConstants j c.dataPairs) : Set Ω) ⊆ c.residueField

noncomputable def RequirementRules.union {T : BlockTower Ω} (Q Q' : RequirementRules T) : RequirementRules T := by
  classical exact
  { required := fun j d => Q.required j d ∪ Q'.required j d, latticeExponents := fun j d => Q.latticeExponents j d ∪ Q'.latticeExponents j d,
    maxIdealExponents := fun j d => Q.maxIdealExponents j d ∪ Q'.maxIdealExponents j d, residueConstants := fun j d => Q.residueConstants j d ∪ Q'.residueConstants j d }

def RequirementRules.empty (T : BlockTower Ω) : RequirementRules T := ⟨fun _ _ => ∅, fun _ _ => ∅, fun _ _ => ∅, fun _ _ => ∅⟩

def blockData (T : BlockTower Ω) (d : T.Index → Ω × ℝ) (b : Fin T.numBlocks) : BlockData Ω (T.blockLen b) :=
  ⟨fun t => (d ⟨b, t⟩).1, fun t => (d ⟨b, t⟩).2⟩

noncomputable def blockEvalScaled (F : MonomialFrame K) (T : BlockTower Ω) (d : T.Index → Ω × ℝ) (C : ℝ) (b : ℕ) (h : Ω) : Ω := by
  classical exact
  if hb : b < T.numBlocks then
    (F.valuePow (-C) * blockEvaluation F (T.stageField F b) (T.generator ⟨b, hb⟩) (blockData T d ⟨b, hb⟩) (F.valuePow C * h))
  else h

noncomputable def evalAlong (F : MonomialFrame K) (T : BlockTower Ω) (d : T.Index → Ω × ℝ) (C : ℝ) (j l : ℕ) : Ω → Ω :=
  ((List.range (l - j)).map fun i => blockEvalScaled F T d C (j + i)).foldl (· ∘ ·) id

section ChartVocab
variable {F : MonomialFrame K} {T : BlockTower Ω}

def BasisIndexAtLevel (F : MonomialFrame K) (T : BlockTower Ω) (l : ℕ) : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → Prop
  | .inr (.inr p) => p.1.val < l
  | _ => True

def MemValuePowSmulLogDerivationsOn (c : TowerChart F T) (l : ℕ) (N : ℝ) (V : T.stageField F T.numBlocks → Ω) : Prop :=
  ∃ g : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → Ω, (∀ e, g e ∈ c.stageRing l) ∧ (∀ e, ¬ BasisIndexAtLevel F T l e → g e = 0) ∧
    ∀ h : T.stageField F T.numBlocks, (h : Ω) ∈ T.stageField F l →
      V h = F.valuePow N * ∑ e, g e * ((c.basisDerivation e h : T.stageField F T.numBlocks) : Ω)

noncomputable def basisDerivationExtension (c : TowerChart F T) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : Derivation k Ω Ω := by
  classical exact
  if h : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧ ∀ s : T.stageField F T.numBlocks, θ s = ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω)
  then h.choose else 0

def IsGoodLogDerivation (c : TowerChart F T) (V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) : Prop := V ∈ c.logDerivations ∧ c.IsGoodDerivation V

noncomputable def sumRadiusDiffBelow (c c0 : TowerChart F T) (l : ℕ) : ℝ :=
  ∑ p ∈ univ.filter (fun p : T.Index => p.1.val < l), (c.radius p - c0.radius p)

end ChartVocab

structure ChartFacts (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop where

  valuePowSmul_le_iff : ChartMonomialDivisibilityIff K F

  truncations_regularLocal : ChartRingsRegularHenselisation K F

  exists_chart_meeting_requirements : ExistsChartWithRequirements K F

  exists_chart_eta_lt : ExistsChartSmallEtaWithRequirements K F

  eval_dynamic : ChartEvaluationProperties K F

  logDerivations_free : ChartDerivationLatticeBasis K F

  taylor_expansion : ChartTaylorEstimate K F

  good_perturbation_invariance : ChartGoodPerturbationInvariance K F

  lattice_change_of_chart : ChartLatticeComparison K F

  monomial_phi_bounds : ChartDerivationsMonomialAndBounded K F

theorem ChartFacts.exists_chart_meets {K : IntermediateField k Ω} {F : MonomialFrame K} (H : ChartFacts K F) {T : BlockTower Ω}
    (hT : T.IsBlockTower F) (Q : RequirementRules T) (hQ : Q.IsAdmissible F)
    (Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b)))
    (hA1 : ∀ b : Fin T.numBlocks, DependsOnlyAbove (b.val + 1) (Adm b))
    (hA2 : ∀ b d, ∀ db ∈ Adm b d, IsBlockData K (T.stageField F b) (T.generator b) db)
    (hA3 : ∀ b d (g0 rho0 : ℝ), 0 < g0 → ∃ db ∈ Adm b d, IsFineForThresholds (T.stageField F b) (T.generator b) db g0 rho0) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧ (∀ b : Fin T.numBlocks, c.blockData b ∈ Adm b c.dataPairs) ∧ Q.Meets c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hQ
  exact H.exists_chart_meeting_requirements T hT Q.required Q.latticeExponents Q.maxIdealExponents Q.residueConstants Adm h1 h2 h3 h4 h5 hA1 hA2 hA3

theorem ChartFacts.exists_chart_meets_eta_lt {K : IntermediateField k Ω} {F : MonomialFrame K} (H : ChartFacts K F) {T : BlockTower Ω}
    (hT : T.IsBlockTower F) (hth : T.IsThick F) {ε : ℝ} (hε : 0 < ε) (Q : RequirementRules T) (hQ : Q.IsAdmissible F) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧ c.totalGap < ((ε : ℝ) : EReal) ∧ Q.Meets c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hQ
  exact H.exists_chart_eta_lt T hT hth ε hε Q.required Q.latticeExponents Q.maxIdealExponents Q.residueConstants h1 h2 h3 h4 h5

structure ChartDerivedFacts (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop where

  params_linearIndependent_mod_sq : ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart → ∀ j ≤ T.numBlocks,
    ∀ g : Fin F.valueRank ⊕ T.Index → Ω, (∀ e, g e ∈ c.stageRing j) →
      (∑ i, g (.inl i) * c.monomial i +
        ∑ p ∈ univ.filter (fun p : T.Index => p.1.val < j), g (.inr p) * c.normalizedCoord p) ∈ idealSpanNormLtOneSq (c.stageRing j) →
      (∀ i, g (.inl i) ∈ normLtOneInSubalgebra (c.stageRing j)) ∧ ∀ p : T.Index, p.1.val < j → g (.inr p) ∈ normLtOneInSubalgebra (c.stageRing j)

  basisDerivation_preserves_level : ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart → ∀ l ≤ T.numBlocks,
    ∀ (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (s : T.stageField F T.numBlocks),
      (BasisIndexAtLevel F T l e → ((s : Ω) ∈ T.stageField F l → ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ T.stageField F l) ∧
        ((s : Ω) ∈ c.stageRing l → ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing l)) ∧
      (¬ BasisIndexAtLevel F T l e → (s : Ω) ∈ T.stageField F l → c.basisDerivation e s = 0)

  evalAlong_threshold : ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ l ≤ T.numBlocks, ∀ h ∈ T.stageField F l, ∀ C ∈ divisibleValueGroup K, 0 ≤ C →
    -((C : ℝ) : EReal) ≤ addVal h → ∀ b : Fin T.numBlocks, b.val < l → ∀ d : T.Index → Ω × ℝ,
    (∀ b' : Fin T.numBlocks, b.val < b'.val → IsBlockData K (T.stageField F b') (T.generator b') (blockData T d b')) →
    F.valuePow C * evalAlong F T d C (b.val + 1) l h ∈ normLeOneIn (T.stageField F (b.val + 1)) →
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∃ ρ₀ : ℝ, ∀ d' : T.Index → Ω × ℝ,
      (∀ p : T.Index, b.val < p.1.val → d' p = d p) →
      IsBlockData K (T.stageField F b) (T.generator b) (blockData T d' b) → IsFineForThresholds (T.stageField F b) (T.generator b) (blockData T d' b) g₀ ρ₀ →
      F.valuePow C * evalAlong F T d' C (b.val + 1) l h ∈ blockHenselization F (T.stageField F b) (T.generator b) (blockData T d' b) ∧
      F.valuePow C * evalAlong F T d' C b l h ∈ normLeOneIn (T.stageField F b)

  evalAlong_agree : ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart → ∀ l ≤ T.numBlocks,
    ∀ h ∈ T.stageField F l, ∀ C ∈ c.lattice, 0 ≤ C → -((C : ℝ) : EReal) ≤ addVal h → ∀ j ≤ l,
    (∀ j', j ≤ j' → j' ≤ l → F.valuePow C * evalAlong F T c.dataPairs C j' l h ∈ c.stageRing j') →
    evalAlong F T c.dataPairs C j l h = c.evalFrom j h

def ChartDerivedFactsHold (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ChartFacts K F → ChartDerivedFacts K F

end Foliation.Curves.Local.ThickTowers
