import Desingularization.SemistableReduction.StableCharts.SolutionGenericity
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
namespace AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem coeff_additiveSystem_mem (t : Fin n) {S₂ : Subalgebra k Ω} (hS₂' : (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a))
    (l : Fin X.e) (j' : Fin X.e ⊕ Fin X.e) (i : ℕ) : (X.ψ t l j').coeff i ∈ S₂ := by
  rw [← SetLike.mem_coe, hS₂']
  exact mem_localHenselization_of_mem _ _ _ (X.ψ_mem t l j' i).1

theorem mappedCoeffTableInr_additiveDegree_eq_one (t : Fin n) (c : Ω → Ω) (h0 : c 0 = 0) (h1 : c 1 = 1) :
    (Matrix.of fun l j => mappedCoeffTableInr X t c l j X.D) = 1 := by
  ext l j
  simp only [Matrix.of_apply, mappedCoeffTableInr, (X.ψ_lead t).1 l j, Matrix.one_apply]
  split_ifs <;> assumption

theorem exists_additiveSystemRelation_familyPoint_true (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hSys : AdditiveSystemsSolvable p Ω)
    (hGS : GenericityOfSolutions (X := X) (Y := Y)) (hPN : PointsExtendNearAutomorphism (X := X) (Y := Y)) (hGI : IsGenericAtIdentity (X := X) (Y := Y))
    (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (t : Fin n) (ht : t ∈ J) (g : Ω ≃ₐ[k] Ω) (hG : IsCompatibleAutomorphism Z t g) (P : TowerExtensions.Point Z) (hP : D.E0 P) :
    ∃ s t₀, D.Gen (familyPoint Z true t P) s ∧ D.Gen P t₀ ∧ X.Psi t P.1 s t₀ ∧
      ∀ P' ∈ D.disc P t₀, ∃ t', X.Psi t P'.1 s t' ∧ t₀ - t' ∈ D.tiny := by
  obtain ⟨hLev, -, -, -, hE0, -, hGen, -, -, htiny, -, -, -, -, hGa, hp, hch, -⟩ := id hH
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hPl : P.1 ∈ X.Lev 6 := by
    have := D.E0_lev P hP
    rw [hLev] at this
    exact this.1
  rw [hE0] at hP
  obtain ⟨j, hj, hja, hj1, hj2⟩ := hP
  obtain ⟨eP, eφ, -⟩ := familyPoint_eq_autPoint_identityPoint hP1 hLF Z hGa t g hG P j hj hj1 hj2 hPl
  have hi := hG.1
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_localHenselization_secondChart_subalgebra (X := X) hP1 hLF hGK
  have hg0 : TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u) := hGI Z D J R₀ A₀ hH
  let σs : Fin X.e → Ω := fun i => g ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)
  have hgσ : TowerExtensions.IsGenericParameter Z (autPoint Z g (TowerExtensions.identityPoint Z)) σs := isGenericParameter_autPoint_of_isometry Z g hi _ _ hg0
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin X.e → Ω, ∀ l, evalAdditiveSystem p (X.ψ t l) id σs τ = 0 := by
    obtain ⟨τ, hτ⟩ := hSys X.e X.D (mappedCoeffTableInr X t id)
      (by rw [mappedCoeffTableInr_additiveDegree_eq_one t id rfl rfl, Matrix.det_one]; exact one_ne_zero)
      (fun l => -additiveSystemEval p X.D (mappedCoeffTableInl X t id) σs l)
    refine ⟨τ, fun l => ?_⟩
    rw [evalAdditiveSystem_additiveSystem_eq_mappedCoeffTable t id rfl, hτ l, add_neg_cancel]
  have hgτ : TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) τ := (hGS Z D J R₀ A₀ hH t ht g hG σs τ hτ).1 hgσ
  have hgs : TowerExtensions.IsGenericParameter Z (familyPoint Z true t P) (fun i => j (σs i)) := by
    rw [eφ]
    exact isGenericParameter_autPoint_of_isometry Z (g.trans j) (fun z => by rw [AlgEquiv.trans_apply, hj, hi]) _ _ hg0
  have hgt : TowerExtensions.IsGenericParameter Z P (fun i => j (τ i)) := by
    rw [eP]
    exact isGenericParameter_autPoint_of_isometry Z j hj _ _ hgτ
  have hπ := isCentredPoint_algEquiv_comp hpt j hj
  have hPe : ((j : Ω →ₐ[k] Ω).comp S₂.val).comp (Subalgebra.inclusion hRa2) = P.1 :=
    AlgHom.ext fun f => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion,
        hj1 f, AlgEquiv.coe_toAlgHom]
  have hzero : ∀ l, evalAdditiveSystem p (X.ψ t l) (fun z => j z) (fun i => j (σs i)) (fun i => j (τ i)) = 0 := by
    intro l
    have := evalAdditiveSystem_map_algEquiv (p := p) j (X.ψ t l) id σs τ
    rw [hτ l, map_zero] at this
    exact this
  refine ⟨fun i => j (σs i), fun i => j (τ i), by rw [hGen]; exact hgs, by rw [hGen]; exact hgt,
    ?_, ?_⟩
  · have := (X.psi_def S₂ hRa2 hS₂' _ hπ t (fun i => j (σs i)) (fun i => j (τ i)) (fun z => j z)
      (fun f => rfl)).1 hzero
    rw [hPe] at this
    exact this
  · intro P' hP'
    rw [eP] at hP'
    obtain ⟨π', hπ', hcomp, hcl⟩ :=
      hPN Z D J R₀ A₀ hH S₂ hRa2 hS₂' j hj hja _ (by rw [← eP]; exact hgt) P' hP'
    have hmem := coeff_additiveSystem_mem (X := X) t hS₂'
    have hA : ∀ l j' i, ‖mappedCoeffTableInr X t (extendByZero π') l j' i‖ ≤ 1 := fun l j' i => by
      simp only [mappedCoeffTableInr]
      rw [extendByZero_apply_coe π' ⟨_, hmem l _ i⟩]
      exact (hπ'.1 _).1
    have hAA : ∀ l j' i,
        ‖mappedCoeffTableInr X t (extendByZero π') l j' i - mappedCoeffTableInr X t (fun z => j z) l j' i‖ < 1 := fun l j' i => by
      simp only [mappedCoeffTableInr]
      rw [extendByZero_apply_coe π' ⟨_, hmem l _ i⟩]
      exact hcl _
    have hBB : ∀ l j' i,
        ‖mappedCoeffTableInl X t (extendByZero π') l j' i - mappedCoeffTableInl X t (fun z => j z) l j' i‖ < 1 := fun l j' i => by
      simp only [mappedCoeffTableInl]
      rw [extendByZero_apply_coe π' ⟨_, hmem l _ i⟩]
      exact hcl _
    have hdet : ‖(Matrix.of fun l j' => mappedCoeffTableInr X t (extendByZero π') l j' X.D).det‖ = 1 := by
      rw [mappedCoeffTableInr_additiveDegree_eq_one t _ (extendByZero_zero π') (extendByZero_one π'), Matrix.det_one, norm_one]
    have h0 : ∀ l, additiveSystemEval p X.D (mappedCoeffTableInr X t (fun z => j z)) (fun i => j (τ i)) l +
        additiveSystemEval p X.D (mappedCoeffTableInl X t (fun z => j z)) (fun i => j (σs i)) l = 0 := fun l => by
      rw [add_comm, ← evalAdditiveSystem_additiveSystem_eq_mappedCoeffTable t (fun z => j z) (map_zero j)]
      exact hzero l
    obtain ⟨z, hz, hzc⟩ := exists_additiveSystemEval_solution_near p X.D hSys _ _ _ _ hA hdet hAA hBB one_lt_inv_parameterNorm
      (fun i => j (σs i)) (fun i => j (τ i)) (norm_le_inv_parameterNorm_of_isGenericParameter Z _ _ hgs) (norm_le_inv_parameterNorm_of_isGenericParameter Z _ _ hgt) h0
    refine ⟨z, ?_, ?_⟩
    · have := (X.psi_def S₂ hRa2 hS₂' π' hπ' t (fun i => j (σs i)) z (extendByZero π')
        (fun f => extendByZero_apply_coe π' f)).1
        (fun l => by rw [evalAdditiveSystem_additiveSystem_eq_mappedCoeffTable t (extendByZero π') (extendByZero_zero π'), add_comm]; exact hz l)
      rw [hcomp] at this
      exact this
    · rw [htiny]
      intro i
      exact nnnorm_mul_parameterNorm_lt_one _ (hzc i)

end AdditiveSystems
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
