import Desingularization.LogResolution.StableChartRefinement.NearAlgHomExtension
import Desingularization.LogResolution.StableChartRefinement.GenericSolutionHypotheses
import Desingularization.LogResolution.StableChartRefinement.NormValuationBounds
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

theorem tuple_mem_centerSubalgebraAdjoin (i : Fin N) : a i ∈ centerSubalgebraSupAdjoin X.C₁ a :=
  le_centerSubalgebra _ _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ X.C₁.R ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem pointsNearAutExtend (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω)
    (hGI : IsGenericAtIdentity (X := X) (Y := Y)) (hEq : DomainEquivariant (X := X) (Y := Y)) : PointsNearAutExtend (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S₂ hRa hS₂ j hj hja τ hτ P' hP'
  obtain ⟨-, -, -, -, hE0, -, hGen, -, -, -, -, -, -, -, hGa, -, -, -, -, ⟨hG₀, hBI⟩, -, -, hMo, hC2⟩ := id hH
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hE : D.E0 (mapByAut Z j (ChartDynamics.identityPoint Z)) := by
    rw [hE0]; exact ⟨j, hj, hja, fun f => rfl, fun i => rfl⟩
  have hg0 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := hGI Z D J R₀ A₀ hH
  have hgj := isGenericParam_map_aut Z j hj _ _ hg0
  have hDeq := (Desingularization.HenselianFunctions.disc_independent_of_param (ChartDynamics.Point Z) (Fin X.e → Ω) D).1 _ _ _ hE (by rw [hGen]; exact hτ)
    (by rw [hGen]; exact hgj)
  rw [hDeq] at hP'
  obtain ⟨P'', hP'', eP'⟩ := hEq Z D J R₀ A₀ hH j hj hja _ hg0 P' hP'
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ _ R₀ hG₀
  obtain ⟨π, hπ, h1, ha, -⟩ := (hBI S₀ hS₀ P'').mp hP''
  have hC2S : X.C₂.R ≤ S₀ := fun f hf => hRS₀ (hC2 hf)
  let φ : X.C₂.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion hC2S)
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => norm_lt_one_of_normValuation_lt_one (hπ.normValuation_sub_lt_one _)
  let α : Fin N → Ω := fun i => P''.1 ⟨a i, tuple_mem_centerSubalgebraAdjoin i⟩
  have hα : ∀ i, ‖α i - a i‖ < 1 := fun i => ha i _ rfl
  obtain ⟨P₂, hP₂b, hP₂a, hP₂c⟩ := exists_algHom_centerSubalgebra_extending_near (B := X.C₂.R) (fun f hf => mem_of_mem_centerRing X.C₂ f hf)
    (fun f hf => norm_le_one_of_normValuation_le_one (normValuation_le_one_of_mem_centerRing X.C₂ f hf)) hGK φ hφ α hα
  obtain ⟨C', hC', -, hG', -⟩ := hP1 K X.C₂ N a hGK
  have hC'S : C'.R ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂]; rw [hC'] at hf; exact mem_localHenselization_of_mem _ _ (fun c hc => le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType c hc))) f hf
  have hS₂C : (S₂ : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS₂, hC']
  let π₀ : C'.R →ₐ[k] Ω := P₂.comp (Subalgebra.inclusion (le_of_eq hC'))
  obtain ⟨⟨S', hS', -, hS'1, -⟩, -⟩ := hLF _ _ C' (hG' _ X.secondChart_isCenterOfFiniteType)
  have hS1 : ∀ f ∈ S₂, ‖f‖ ≤ 1 := fun f hf => by
    have : f ∈ S' := by rw [← SetLike.mem_coe, hS', ← hS₂C]; exact hf
    exact norm_le_one_of_normValuation_le_one (hS'1 f this)
  have h0c : ∀ f : C'.R, ‖π₀ f - f‖ < 1 := fun f => hP₂c (Subalgebra.inclusion (le_of_eq hC') f)
  have hL := hPointsExtend _ _ C' (hG' _ X.secondChart_isCenterOfFiniteType) (isFull_adjoinTuple X.vff.1.1 X.full hGK) S₂ hC'S hS₂C
  obtain ⟨π₂, ⟨hπ₂p, hπ₂e⟩, -⟩ := hL.1 π₀ ⟨fun f => by
    have e : π₀ f = (π₀ f - f) + f := by ring
    rw [e]
    exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h0c f).le (hS1 _ (hC'S f.2))),
      fun hf => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h0c f) hf)⟩, fun i => i.elim0⟩
  have hπ₂c' : ∀ f : S₂, ‖π₂ f - f‖ < 1 :=
    (hL.2.1 S₂.val ⟨fun f => ⟨hS1 _ f.2, id⟩, fun i => i.elim0⟩ π₂ hπ₂p).1 fun f => by
      have := h0c f
      rw [← hπ₂e] at this
      exact this
  have hval : ∀ (f : S₂) (f₂ : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = f₂ → π₂ f = P₂ f₂ := by
    intro f f₂ e
    have hf' : (f₂ : Ω) ∈ C'.R := by rw [hC']; exact f₂.2
    have q : f = Subalgebra.inclusion hC'S ⟨f₂, hf'⟩ := Subtype.ext e
    rw [q, ← AlgHom.comp_apply, hπ₂e]
    rfl
  have hpt : IsCentredPoint S₂ X.C₂.x π₂ := by
    refine ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩
    · have e : π₂ f = (π₂ f - f) + f := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπ₂c' f).le (hS1 _ f.2))
    · have e : π₂ f = (π₂ f - f) + f := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπ₂c' f) hf)
    · have hx2 : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
      have hxa : X.C₂.x i ∈ centerSubalgebraSupAdjoin X.C₂ a := le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) hx2)
      rw [hval f ⟨_, hxa⟩ hf, hP₂b ⟨_, hxa⟩ ⟨_, hx2⟩ rfl]
      have := normValuation_map_monomial_of_isInUnitBall R₀ S₀ hRS₀ π hπ ⟨X.C₂.x i, hC2S hx2⟩ (hMo i)
      exact norm_eq_of_normValuation_eq this
  have hcomp : π₂.comp (Subalgebra.inclusion hRa) = P''.1 := by
    refine centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · have hf2 : (f : Ω) ∈ X.C₂.R := (X.h₂ true).le.1.1 hf
      have hfa : (f : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) hf2)
      rw [AlgHom.comp_apply, hval _ ⟨_, hfa⟩ rfl, hP₂b ⟨_, hfa⟩ ⟨_, hf2⟩ rfl,
        h1 f ⟨f, hC2S hf2⟩ rfl]
      rfl
    · have hfa : (f : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := by
        rw [hf]; exact le_centerSubalgebra _ _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _)
          (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [AlgHom.comp_apply, hval _ ⟨_, hfa⟩ rfl, hP₂a ⟨_, hfa⟩ i hf]
      show P''.1 ⟨a i, tuple_mem_centerSubalgebraAdjoin i⟩ = P''.1 f
      congr 1; exact Subtype.ext hf.symm
  refine ⟨(j : Ω →ₐ[k] Ω).comp π₂, isCentredPoint_comp_of_norm_eq hpt j hj, ?_, fun f => ?_⟩
  · rw [eP']
    refine AlgHom.ext fun x => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    show j (π₂ (Subalgebra.inclusion hRa x)) = j (P''.1 x)
    rw [← AlgHom.comp_apply π₂, hcomp]
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_sub, hj]
    exact hπ₂c' f

end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
