import Foliation.Curves.Local.Uniformization.ChartGaloisAction
import Foliation.Curves.Local.Uniformization.IntegralClosureEssEtale
import Foliation.Curves.Local.BoundedCase.GoodChartStatements

open scoped NNReal

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

section Defs

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def ringHomOfMemBase {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (hι : ∀ a, ι a ∈ K) : K₀ →+* K :=
  (ι : K₀ →+* Ω).codRestrict K hι

@[reducible] noncomputable def chartGaloisFieldAlgebra {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω)
    (hι : ∀ a, ι a ∈ K) (c : TowerChart F T) : Algebra K₀ (chartGaloisField c) :=
  ((algebraMap K (chartGaloisField c)).comp (ringHomOfMemBase ι hι)).toAlgebra

theorem coe_algebraMap_chartGaloisFieldAlgebra {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω)
    (hι : ∀ a, ι a ∈ K) (c : TowerChart F T) (a : K₀) :
    letI := chartGaloisFieldAlgebra ι hι c
    ((algebraMap K₀ (chartGaloisField c) a : chartGaloisField c) : Ω) = ι a := rfl

noncomputable def chartGaloisRing (c : TowerChart F T) : Subalgebra k (chartGaloisField c) where
  carrier := {z | (z : Ω) ∈ c.stageRing T.numBlocks}
  mul_mem' := fun ha hb => by
    simp only [Set.mem_ofPred_eq, IntermediateField.coe_mul] at *
    exact mul_mem ha hb
  add_mem' := fun ha hb => by
    simp only [Set.mem_ofPred_eq, IntermediateField.coe_add] at *
    exact add_mem ha hb
  algebraMap_mem' := fun a => by
    simp only [Set.mem_ofPred_eq]
    exact (c.stageRing T.numBlocks).algebraMap_mem a

theorem mem_chartGaloisRing {c : TowerChart F T} {z : chartGaloisField c} : z ∈ chartGaloisRing c ↔ (z : Ω) ∈ c.stageRing T.numBlocks := Iff.rfl

def chartGaloisRingToRing (c : TowerChart F T) : chartGaloisRing c →+* c.stageRing T.numBlocks where
  toFun s := ⟨((s : chartGaloisField c) : Ω), s.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def chartParamInField (c : TowerChart F T) (i : Fin F.valueRank) : chartGaloisField c :=
  ⟨c.monomial i, mem_chartGaloisField_of_generator c (Or.inl (Or.inl ⟨i, rfl⟩))⟩

noncomputable def chartParamInRing (c : TowerChart F T) (i : Fin F.valueRank) : chartGaloisRing c :=
  ⟨chartParamInField c i, chartParam_mem_ring c i T.numBlocks⟩

def ChartGaloisRingRegularFlat (c : TowerChart F T) : Prop :=
  ∃ (_ : IsRegularLocalRing (chartGaloisRing c)) (_ : IsLocalRing (c.stageRing T.numBlocks)),
    letI := (chartGaloisRingToRing c).toAlgebra
    Module.FaithfullyFlat (chartGaloisRing c) (c.stageRing T.numBlocks) ∧
      (maximalIdeal (chartGaloisRing c)).map (chartGaloisRingToRing c) = maximalIdeal (c.stageRing T.numBlocks)

def ChartEssEtaleInterHypotheses (c : TowerChart F T) : Prop :=
  ∃ (P Kf : Type u) (_ : CommRing P) (_ : IsDomain P) (_ : IsRegularLocalRing P)
    (_ : IsIntegrallyClosed P) (_ : Algebra ℚ P) (_ : Field Kf) (_ : Algebra P Kf)
    (_ : IsFractionRing P Kf) (_ : Algebra P Ω) (_ : Algebra Kf Ω) (_ : IsScalarTower P Kf Ω)
    (R : Subalgebra P Ω) (_ : IsLocalRing R) (_ : IsIntegrallyClosed R)
    (Kt : IntermediateField Kf Ω) (_ : FiniteDimensional Kf Kt),
    (R : Set Ω) = c.stageRing T.numBlocks ∧ (Kt : Set Ω) = chartGaloisField c ∧ Algebra.LocalIndEtale P R ∧
      ∀ x ∈ Kt, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x * b = a

end Defs

section Hyp

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

structure DescentStandingData {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀) : Prop where
  isStandardFramedSetup : IsStandardFramedSetup K F
  valueGroupAndRankBounds : ValueGroupAndRankBounds K F
  chartRingsRegularHenselisation : ChartRingsRegularHenselisation K F
  chartDerivationLatticeBasis : ChartDerivationLatticeBasis K F
  embedding_mem : ∀ a, ι a ∈ K
  embedding_surj : ∀ z ∈ K, ∃ a, ι a = z
  valuation_eq : ∀ a, a ≠ 0 → ν₀ a = ((addValReal (ι a) : ℝ) : WithTop ℝ)
  derivation_comp_embedding : ∀ a, derivationToFun D (ι a) = ι (D₀ a)
  derivation_ne_zero : D₀ ≠ 0
  descentConditions : DescentConditions c G
  towerTop_eq : T.stageField F T.numBlocks = algClosureInCompletion K
  exp_mem_valueGroup_lattice : γ ∈ divisibleValueGroup K ∧ γ ∈ c.lattice
  maxFrameCoeff_isMonomialTimesUnit : c.IsMonomialTimesUnit T.numBlocks (addValReal (BoundedCase.maxFrameCoeff F D)) (BoundedCase.maxFrameCoeff F D)
  exists_good_scaled_derivation : ∃ θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks),
    (∀ h : T.stageField F T.numBlocks, (θ h : Ω) = F.valuePow (-γ) * derivationToFun D (h : Ω) / BoundedCase.maxFrameCoeff F D) ∧
      ThickTowers.IsGoodLogDerivation c θ
  zero_notMem_targets : (0 : K₀) ∉ Φ₀
  targets_isMonomialTimesUnit : ∀ f ∈ Φ₀, c.IsMonomialTimesUnit T.numBlocks (addValReal (ι f)) (ι f)

end Hyp

def ForallChartEssEtaleInterHypotheses : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀),
    DescentStandingData ι D₀ ν₀ c G D γ Φ₀ → ChartEssEtaleInterHypotheses c

def ForallChartGaloisRingRegularFlat : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀),
    DescentStandingData ι D₀ ν₀ c G D γ Φ₀ → ChartEssEtaleInterHypotheses c → ChartGaloisRingRegularFlat c

def ForallChartGaloisRingParamsGenerate : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀),
    DescentStandingData ι D₀ ν₀ c G D γ Φ₀ → (hL : ChartGaloisRingRegularFlat c) →
    ∃ uS : T.Index → chartGaloisRing c, (∀ p, (((uS p : chartGaloisField c)) : Ω) = c.normalizedCoord p) ∧
      @maximalIdeal (chartGaloisRing c) _ hL.1.toIsLocalRing =
        Ideal.span (Set.range (chartParamInRing c) ∪ Set.range uS) ∧
      ringKrullDim (chartGaloisRing c) = (((F.valueRank + Fintype.card T.Index : ℕ) : ℕ∞) : WithBot ℕ∞)

def ForallDerivationMapsToChartGaloisField : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀),
    DescentStandingData ι D₀ ν₀ c G D γ Φ₀ →
    ∃ D' : Derivation k (chartGaloisField c) (chartGaloisField c), ∀ z : chartGaloisField c, ((D' z : chartGaloisField c) : Ω) = derivationToFun D (z : Ω)

def ForallGoodDerivationOnChartGaloisRing : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀),
    (h5 : DescentStandingData ι D₀ ν₀ c G D γ Φ₀) → (hL : ChartGaloisRingRegularFlat c) →
    ∀ D' : Derivation k (chartGaloisField c) (chartGaloisField c), (∀ z : chartGaloisField c, ((D' z : chartGaloisField c) : Ω) = derivationToFun D (z : Ω)) →
    letI := chartGaloisFieldAlgebra ι h5.embedding_mem c
    letI := hL.1.toIsLocalRing
    (∃ h : chartGaloisField c, Statement.RankOne.IsUnitTimesMonomial (chartGaloisRing c : Set (chartGaloisField c)) (chartParamInField c) h ∧
      ∃ V : Derivation k (chartGaloisRing c) (chartGaloisRing c),
        (∀ s : chartGaloisRing c, ((V s : chartGaloisRing c) : chartGaloisField c) = h * D' s) ∧
        Statement.RankOne.IsLogarithmicAlong k (chartParamInRing c) V ∧ Statement.RankOne.IsLogCanonical k V) ∧
    ∀ f ∈ Φ₀, Statement.RankOne.IsUnitTimesMonomial (chartGaloisRing c : Set (chartGaloisField c)) (chartParamInField c)
      (algebraMap K₀ (chartGaloisField c) f)

def ForallChartParamValuesIndependent : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀),
    DescentStandingData ι D₀ ν₀ c G D γ Φ₀ →
    ∃ a : Fin F.valueRank → ℝ, (∀ i, c.monomial i ≠ 0 ∧ addValReal (c.monomial i) = a i) ∧ LinearIndependent ℚ a ∧
      ∀ f : K₀, f ≠ 0 → ∃ q : Fin F.valueRank → ℚ, addValReal (ι f) = ∑ i, (q i : ℝ) * a i

def ForallInertiaActsByRootsOfUnity : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀),
    (h5 : DescentStandingData ι D₀ ν₀ c G D γ Φ₀) → ChartGaloisRingRegularFlat c →
    letI := chartGaloisFieldAlgebra ι h5.embedding_mem c
    (∀ σ : chartGaloisField c ≃ₐ[K₀] chartGaloisField c, Statement.RankOne.IsInInertia (chartGaloisRing c : Set (chartGaloisField c)) σ →
      ∀ i, ∃ ζ : chartGaloisField c, (∃ N : ℕ, 0 < N ∧ ζ ^ N = 1) ∧ σ (chartParamInField c i) = ζ * chartParamInField c i) ∧
    ∀ σ τ : chartGaloisField c ≃ₐ[K₀] chartGaloisField c, Statement.RankOne.IsInInertia (chartGaloisRing c : Set (chartGaloisField c)) σ →
      Statement.RankOne.IsInInertia (chartGaloisRing c : Set (chartGaloisField c)) τ → (∀ i, σ (chartParamInField c i) = τ (chartParamInField c i)) →
      σ = τ

def ForallGaloisStableNormalModel : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω) (D₀ : Derivation k K₀ K₀)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (c : TowerChart F T) (G : Finset Ω)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (γ : ℝ) (Φ₀ : Finset K₀),
    (h5 : DescentStandingData ι D₀ ν₀ c G D γ Φ₀) → ChartEssEtaleInterHypotheses c → ChartGaloisRingRegularFlat c →
    ∀ (mX : ℕ) (yX : Fin (mX + 1) → K₀), Statement.RankOne.IsProjectiveModel k yX →
    (∃ i, yX i ≠ 0 ∧ ∀ j, ι (yX j / yX i) ∈ G) →
    letI := chartGaloisFieldAlgebra ι h5.embedding_mem c
    ∃ (mW : ℕ) (yW : Fin (mW + 1) → chartGaloisField c),
      Statement.RankOne.IsProjectiveModel k yW ∧ Statement.RankOne.IsNormalModel k yW ∧
      Statement.RankOne.IsGaloisStableModel k K₀ yW ∧ Statement.RankOne.ModelDominates k yW yX ∧
      Statement.RankOne.IsLocalRingOfModel k yW (chartGaloisRing c) ∧
      ∀ ν' : AddValuation (chartGaloisField c) (WithTop ℝ),
        (∀ z : chartGaloisField c, z ≠ 0 → ν' z = ((addValReal (z : Ω) : ℝ) : WithTop ℝ)) →
        ∀ S' : Subalgebra k (chartGaloisField c), Statement.RankOne.IsLocalRingOfModel k yW S' →
          Statement.RankOne.IsDominatedBy ν' (S' : Set (chartGaloisField c)) → S' = chartGaloisRing c

end Foliation.Curves.Local.Uniformization
