import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.WeakFactorization
open Desingularization.SingleBlowup.BlowupResolutions

def IsRegularScheme (X : Scheme.{u}) : Prop := ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

def IsBlowupAtRegularCenter {V' V : Scheme.{u}} (π : V' ⟶ V) (B : Set V) : Prop :=
  ∃ C : V.IdealSheafData, IsRegularScheme C.subscheme ∧ (C.support : Set V) ⊆ B ∧ Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π C

def IsFactorizationStep {Y V V' : Scheme.{u}} (g : V ⟶ Y) (g' : V' ⟶ Y) (B : Set Y) : Prop :=
  (∃ π : V' ⟶ V, π ≫ g = g' ∧ IsBlowupAtRegularCenter π (g.base ⁻¹' B)) ∨
  (∃ π : V ⟶ V', π ≫ g' = g ∧ IsBlowupAtRegularCenter π (g'.base ⁻¹' B))

def HasWeakFactorization {X Y : Scheme.{u}} (φ : X ⟶ Y) (B : Set Y) : Prop :=
  ∃ (l : ℕ) (V : Fin (l + 1) → Scheme.{u}) (g : ∀ i, V i ⟶ Y),
    (∀ i, IsIntegral (V i) ∧ IsRegularScheme (V i) ∧
      ∃ J : Y.IdealSheafData, (J.support : Set Y) ⊆ B ∧ Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (g i) J) ∧
    (∃ e : V 0 ≅ X, e.hom ≫ φ = g 0) ∧ IsIso (g (Fin.last l)) ∧
    ∀ i : Fin l, IsFactorizationStep (g i.castSucc) (g i.succ) B

def WeakFactorization : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f], IsRegularScheme Y →
    ∀ (I : Y.IdealSheafData) (X : Scheme.{u}) (φ : X ⟶ Y), I ≠ ⊥ → Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong φ I → IsRegularScheme X →
      HasWeakFactorization φ (I.support : Set Y)

def rationalCone {m : ℕ} (s : Finset (Fin m → ℤ)) : Set (Fin m → ℚ) :=
  {x | ∃ c : (Fin m → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • (fun i => (v i : ℚ))}

structure RegularFan (m : ℕ) where
  cones : Finset (Finset (Fin m → ℤ))
  face_mem : ∀ σ ∈ cones, ∀ τ ⊆ σ, τ ∈ cones
  unimodular : ∀ σ ∈ cones, ∃ b : Module.Basis (Fin m) ℤ (Fin m → ℤ), (σ : Set (Fin m → ℤ)) ⊆ Set.range b
  cone_inter : ∀ σ ∈ cones, ∀ τ ∈ cones, rationalCone σ ∩ rationalCone τ = rationalCone (σ ∩ τ)

namespace RegularFan
variable {m : ℕ}

def support (Δ : RegularFan m) : Set (Fin m → ℚ) := ⋃ σ ∈ Δ.cones, rationalCone σ

def IsRefinement (Δ' Δ : RegularFan m) : Prop :=
  Δ'.support = Δ.support ∧ ∀ σ' ∈ Δ'.cones, ∃ σ ∈ Δ.cones, rationalCone σ' ⊆ rationalCone σ

def IsStarSubdivision (Δ' Δ : RegularFan m) (τ : Finset (Fin m → ℤ)) : Prop :=
  τ ∈ Δ.cones ∧ 2 ≤ τ.card ∧ ∀ σ, σ ∈ Δ'.cones ↔
    (σ ∈ Δ.cones ∧ ¬ τ ⊆ σ) ∨
    ∃ ρ ∈ Δ.cones, ¬ τ ⊆ ρ ∧ ρ ∪ τ ∈ Δ.cones ∧ σ = insert (∑ v ∈ τ, v) ρ

def IsProjectiveOver (Δ Δ₀ : RegularFan m) : Prop :=
  ∃ ψ : (Fin m → ℚ) → ℚ, ∀ σ₀ ∈ Δ₀.cones, ∀ σ ∈ Δ.cones, rationalCone σ ⊆ rationalCone σ₀ → σ.card = σ₀.card →
    ∃ ℓ : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone σ₀, ψ x ≤ ℓ x ∧ (ψ x = ℓ x ↔ x ∈ rationalCone σ)

end RegularFan

def ToricWeakFactorization : Prop :=
  ∀ (m : ℕ) (Δ₀ Δ' : RegularFan m), Δ'.IsRefinement Δ₀ → Δ'.IsProjectiveOver Δ₀ →
    ∃ (l : ℕ) (F : Fin (l + 1) → RegularFan m), (F 0).cones = Δ'.cones ∧ (F (Fin.last l)).cones = Δ₀.cones ∧
      (∀ i, (F i).IsRefinement Δ₀ ∧ (F i).IsProjectiveOver Δ₀) ∧
      ∀ i : Fin l, ∃ τ, (F i.succ).IsStarSubdivision (F i.castSucc) τ ∨ (F i.castSucc).IsStarSubdivision (F i.succ) τ

def WeakFactorizationOfToric : Prop := ToricWeakFactorization → WeakFactorization.{u}

end Desingularization.WeakFactorization
