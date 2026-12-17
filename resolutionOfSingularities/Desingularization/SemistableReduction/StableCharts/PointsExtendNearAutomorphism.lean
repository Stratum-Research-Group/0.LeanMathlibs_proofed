import Desingularization.SemistableReduction.StableCharts.AdjoinExtensionNearby
import Desingularization.SemistableReduction.StableCharts.SolutionGenericity
import Desingularization.SemistableReduction.StableCharts.PointExtensionToHenselization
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

theorem mem_productChartRing_firstChart (i : Fin N) : a i ∈ productChartRing X.C₁ a :=
  le_centerSubalgebra _ _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ X.C₁.R ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem pointsExtendNearAutomorphism_of_isEquivariantAtIdentity (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω)
    (hGI : IsGenericAtIdentity (X := X) (Y := Y)) (hEq : IsEquivariantAtIdentity (X := X) (Y := Y)) : PointsExtendNearAutomorphism (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S₂ hRa hS₂ j hj hja τ hτ P' hP'
  obtain ⟨-, -, -, -, hE0, -, hGen, -, -, -, -, -, -, -, hGa, -, -, -, -, hBI, -, -, hMo, hC2⟩ := id hH
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hE : D.E0 (autPoint Z j (TowerExtensions.identityPoint Z)) := by
    rw [hE0]; exact ⟨j, hj, hja, fun f => rfl, fun i => rfl⟩
  have hg0 : TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u) := hGI Z D J R₀ A₀ hH
  have hgj := isGenericParameter_autPoint_of_isometry Z j hj _ _ hg0
  have hDeq := (Desingularization.HenselianFunctions.disc_independent_of_param (TowerExtensions.Point Z) (Fin X.e → Ω) D).1 _ _ _ hE (by rw [hGen]; exact hτ)
    (by rw [hGen]; exact hgj)
  rw [hDeq] at hP'
  obtain ⟨P'', hP'', eP'⟩ := hEq Z D J R₀ A₀ hH j hj hja _ hg0 P' hP'
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ R₀
  obtain ⟨π, hπ, h1, ha, -⟩ := (hBI S₀ hS₀ P'').mp hP''
  have hC2S : X.C₂.R ≤ S₀ := fun f hf => hRS₀ (hC2 hf)
  let φ : X.C₂.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion hC2S)
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => norm_lt_one_of_normValuation_lt_one (hπ.1 _)
  let α : Fin N → Ω := fun i => P''.1 ⟨a i, mem_productChartRing_firstChart i⟩
  have hα : ∀ i, ‖α i - a i‖ < 1 := fun i => ha i _ rfl
  obtain ⟨P₂, hP₂b, hP₂a, hP₂c⟩ := exists_algHom_sup_adjoin_extend_near (B := X.C₂.R) (fun f hf => mem_of_mem_localRing X.C₂ f hf)
    (fun f hf => norm_le_one_of_normValuation_le_one (normValuation_le_one_of_mem_localRing X.C₂ f hf)) hGK φ hφ α hα
  obtain ⟨C', hC', -⟩ := hP1 K X.C₂ N a hGK
  have hC'S : C'.R ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂]; rw [hC'] at hf; exact mem_localHenselization_of_mem _ _ f hf
  have hS₂C : (S₂ : Set Ω) = localHenselization (normValuation Ω) C'.R := by rw [hS₂, hC']
  let π₀ : C'.R →ₐ[k] Ω := P₂.comp (Subalgebra.inclusion (le_of_eq hC'))
  obtain ⟨π₂, hπ₂c, hπ₂e⟩ := pointExtendsToHenselization_of_pointsExtendToHenselization hLF hPointsExtend _ C' S₂ hC'S hS₂C π₀ fun f => by
    have := hP₂c (Subalgebra.inclusion (le_of_eq hC') f)
    have h' : ‖(π₀ f - f : Ω)‖₊ < 1 := by exact_mod_cast this
    exact h'
  have hπ₂c' : ∀ f : S₂, ‖π₂ f - f‖ < 1 := fun f => norm_lt_one_of_normValuation_lt_one (hπ₂c f)
  have hval : ∀ (f : S₂) (f₂ : productChartRing X.C₂ a), (f : Ω) = f₂ → π₂ f = P₂ f₂ := by
    intro f f₂ e
    have hf' : (f₂ : Ω) ∈ C'.R := by rw [hC']; exact f₂.2
    have q : f = Subalgebra.inclusion hC'S ⟨f₂, hf'⟩ := Subtype.ext e
    rw [q, ← AlgHom.comp_apply, hπ₂e]
    rfl
  obtain ⟨⟨S', hS', -, hS'1, -⟩, -⟩ := hLF _ C'
  have hS1 : ∀ f ∈ S₂, ‖f‖ ≤ 1 := fun f hf => by
    have : f ∈ S' := by rw [← SetLike.mem_coe, hS', ← hS₂C]; exact hf
    exact norm_le_one_of_normValuation_le_one (hS'1 f this)
  have hpt : IsCentredPoint S₂ X.C₂.x π₂ := by
    refine ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩
    · have e : π₂ f = (π₂ f - f) + f := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπ₂c' f).le (hS1 _ f.2))
    · have e : π₂ f = (π₂ f - f) + f := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπ₂c' f) hf)
    · have hx2 : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
      have hxa : X.C₂.x i ∈ productChartRing X.C₂ a := le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) hx2)
      rw [hval f ⟨_, hxa⟩ hf, hP₂b ⟨_, hxa⟩ ⟨_, hx2⟩ rfl]
      have := normValuation_map_of_isMonomial R₀ S₀ hRS₀ π hπ ⟨X.C₂.x i, hC2S hx2⟩ (hMo i)
      exact norm_eq_of_normValuation_eq this
  have hcomp : π₂.comp (Subalgebra.inclusion hRa) = P''.1 := by
    refine productChartRing_algHom_ext X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · have hf2 : (f : Ω) ∈ X.C₂.R := (X.h₂ true).le.1.1 hf
      have hfa : (f : Ω) ∈ productChartRing X.C₂ a := le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) hf2)
      rw [AlgHom.comp_apply, hval _ ⟨_, hfa⟩ rfl, hP₂b ⟨_, hfa⟩ ⟨_, hf2⟩ rfl,
        h1 f ⟨f, hC2S hf2⟩ rfl]
      rfl
    · have hfa : (f : Ω) ∈ productChartRing X.C₂ a := by
        rw [hf]; exact le_centerSubalgebra _ _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _)
          (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [AlgHom.comp_apply, hval _ ⟨_, hfa⟩ rfl, hP₂a ⟨_, hfa⟩ i hf]
      show P''.1 ⟨a i, mem_productChartRing_firstChart i⟩ = P''.1 f
      congr 1; exact Subtype.ext hf.symm
  refine ⟨(j : Ω →ₐ[k] Ω).comp π₂, isCentredPoint_algEquiv_comp hpt j hj, ?_, fun f => ?_⟩
  · rw [eP']
    refine AlgHom.ext fun x => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    show j (π₂ (Subalgebra.inclusion hRa x)) = j (P''.1 x)
    rw [← AlgHom.comp_apply π₂, hcomp]
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_sub, hj]
    exact hπ₂c' f

end AdditiveSystems
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
