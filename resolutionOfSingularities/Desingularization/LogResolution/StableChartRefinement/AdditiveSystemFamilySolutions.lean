import Desingularization.LogResolution.StableChartRefinement.GenericSolutionHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem additiveSystem_coeff_mem_localHenselization (t : Fin n) {S₂ : Subalgebra k Ω} (hS₂' : (S₂ : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a))
    (l : Fin X.e) (j' : Fin X.e ⊕ Fin X.e) (i : ℕ) : (X.ψ t l j').coeff i ∈ S₂ := by
  rw [← SetLike.mem_coe, hS₂']
  exact mem_localHenselization_of_mem _ _ (fun c hc => le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType c hc))) _
    (X.ψ_mem t l j' i).1

theorem targetCoeffTable_degreeBound_eq_one (t : Fin n) (c : Ω → Ω) (h0 : c 0 = 0) (h1 : c 1 = 1) :
    (Matrix.of fun l j => targetCoeffTable X t c l j X.D) = 1 := by
  ext l j
  simp only [Matrix.of_apply, targetCoeffTable, (X.ψ_lead t).1 l j, Matrix.one_apply]
  split_ifs <;> assumption

theorem exists_isAdditiveSystemSolution_mapByFamily (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hSys : AdditiveSystemsSolvable p Ω)
    (hGS : SolutionsPreserveGeneric (X := X) (Y := Y)) (hPN : PointsNearAutExtend (X := X) (Y := Y)) (hGI : IsGenericAtIdentity (X := X) (Y := Y))
    (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (t : Fin n) (ht : t ∈ J) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtensionOfFamily Z t g) (P : ChartDynamics.Point Z) (hP : D.E0 P) :
    ∃ s t₀, D.Gen (mapByFamily Z true t P) s ∧ D.Gen P t₀ ∧ X.Psi t P.1 s t₀ ∧
      ∀ P' ∈ D.disc P t₀, ∃ t', X.Psi t P'.1 s t' ∧ t₀ - t' ∈ D.tiny := by
  obtain ⟨hLev, -, -, -, hE0, -, hGen, -, -, htiny, -, -, -, -, hGa, hp, hch, -⟩ := id hH
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hPl : P.1 ∈ X.Lev 6 := by
    have := D.E0_lev P hP; rw [hLev] at this; exact this.1
  rw [hE0] at hP
  obtain ⟨j, hj, hja, hj1, hj2⟩ := hP
  obtain ⟨eP, eφ, -⟩ := eq_mapByAut_identityPoint_and_mapByFamily hP1 hLF Z hGa t g hG P j hj hj1 hj2 hPl
  have hi := hG.1
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) hP1 hLF hGK
  have hg0 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := hGI Z D J R₀ A₀ hH
  let σs : Fin X.e → Ω := fun i => g ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)
  have hgσ : ChartDynamics.IsGenericParam Z (mapByAut Z g (ChartDynamics.identityPoint Z)) σs := isGenericParam_map_aut Z g hi _ _ hg0
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin X.e → Ω, ∀ l, additiveSystemValue p (X.ψ t l) id σs τ = 0 := by
    obtain ⟨τ, hτ⟩ := hSys X.e X.D (targetCoeffTable X t id)
      (by rw [targetCoeffTable_degreeBound_eq_one t id rfl rfl, Matrix.det_one]; exact one_ne_zero)
      (fun l => -additiveSystemEval p X.D (sourceCoeffTable X t id) σs l)
    refine ⟨τ, fun l => ?_⟩
    rw [additiveSystemValue_eq_add_additiveSystemEval t id rfl, hτ l, add_neg_cancel]
  have hgτ : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) τ := (hGS Z D J R₀ A₀ hH t ht g hG σs τ hτ).1 hgσ
  have hgs : ChartDynamics.IsGenericParam Z (mapByFamily Z true t P) (fun i => j (σs i)) := by
    rw [eφ]; exact isGenericParam_map_aut Z (g.trans j) (fun z => by rw [AlgEquiv.trans_apply, hj, hi]) _ _ hg0
  have hgt : ChartDynamics.IsGenericParam Z P (fun i => j (τ i)) := by rw [eP]; exact isGenericParam_map_aut Z j hj _ _ hgτ
  have hπ := isCentredPoint_comp_of_norm_eq hpt j hj
  have hPe : ((j : Ω →ₐ[k] Ω).comp S₂.val).comp (Subalgebra.inclusion hRa2) = P.1 :=
    AlgHom.ext fun f => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion, hj1 f,
        AlgEquiv.coe_toAlgHom]
  have hzero : ∀ l, additiveSystemValue p (X.ψ t l) (fun z => j z) (fun i => j (σs i)) (fun i => j (τ i)) = 0 := by
    intro l
    have := additiveSystemValue_map (p := p) j (X.ψ t l) id σs τ
    rw [hτ l, map_zero] at this
    exact this
  refine ⟨fun i => j (σs i), fun i => j (τ i), by rw [hGen]; exact hgs, by rw [hGen]; exact hgt, ?_, ?_⟩
  · have := (X.psi_def S₂ hRa2 hS₂' _ hπ t (fun i => j (σs i)) (fun i => j (τ i)) (fun z => j z)
      (fun f => rfl)).1 hzero
    rw [hPe] at this; exact this
  · intro P' hP'
    rw [eP] at hP'
    obtain ⟨π', hπ', hcomp, hcl⟩ :=
      hPN Z D J R₀ A₀ hH S₂ hRa2 hS₂' j hj hja _ (by rw [← eP]; exact hgt) P' hP'
    have hmem := additiveSystem_coeff_mem_localHenselization (X := X) t hS₂'
    have hA : ∀ l j' i, ‖targetCoeffTable X t (extendByZero π') l j' i‖ ≤ 1 := fun l j' i => by
      simp only [targetCoeffTable]; rw [extendByZero_coe π' ⟨_, hmem l _ i⟩]; exact (hπ'.1 _).1
    have hAA : ∀ l j' i, ‖targetCoeffTable X t (extendByZero π') l j' i - targetCoeffTable X t (fun z => j z) l j' i‖ < 1 :=
      fun l j' i => by
        simp only [targetCoeffTable]; rw [extendByZero_coe π' ⟨_, hmem l _ i⟩]; exact hcl _
    have hBB : ∀ l j' i, ‖sourceCoeffTable X t (extendByZero π') l j' i - sourceCoeffTable X t (fun z => j z) l j' i‖ < 1 :=
      fun l j' i => by
        simp only [sourceCoeffTable]; rw [extendByZero_coe π' ⟨_, hmem l _ i⟩]; exact hcl _
    have hdet : ‖(Matrix.of fun l j' => targetCoeffTable X t (extendByZero π') l j' X.D).det‖ = 1 := by
      rw [targetCoeffTable_degreeBound_eq_one t _ (extendByZero_zero π') (extendByZero_one π'), Matrix.det_one, norm_one]
    have h0 : ∀ l, additiveSystemEval p X.D (targetCoeffTable X t (fun z => j z)) (fun i => j (τ i)) l +
        additiveSystemEval p X.D (sourceCoeffTable X t (fun z => j z)) (fun i => j (σs i)) l = 0 := fun l => by
      rw [add_comm, ← additiveSystemValue_eq_add_additiveSystemEval t (fun z => j z) (map_zero j)]; exact hzero l
    obtain ⟨z, hz, hzc⟩ := exists_solution_near_of_coeffs_near p X.D hSys _ _ _ _ hA hdet hAA hBB one_lt_inv_gaussRadius
      (fun i => j (σs i)) (fun i => j (τ i)) (norm_le_inv_gaussRadius_of_isGenericParam Z _ _ hgs) (norm_le_inv_gaussRadius_of_isGenericParam Z _ _ hgt) h0
    refine ⟨z, ?_, ?_⟩
    · have := (X.psi_def S₂ hRa2 hS₂' π' hπ' t (fun i => j (σs i)) z (extendByZero π')
        (fun f => extendByZero_coe π' f)).1
        (fun l => by rw [additiveSystemValue_eq_add_additiveSystemEval t (extendByZero π') (extendByZero_zero π'), add_comm]; exact hz l)
      rw [hcomp] at this; exact this
    · rw [htiny]; intro i; exact nnnorm_mul_gaussRadius_lt_one _ (hzc i)

end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
