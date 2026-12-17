import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MixedLaurentMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ K K₁ K₂ K₃ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁]
  [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁]
  [IsScalarTower Λ K₁ K₂] [IsScalarTower Λ K₂ K₃]
  {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)} {F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)}
  {α : Fin r → ℕ} {X : Fin r → K₂} {ι : K →ₐ[Λ] K₃}
  {zc : BoundaryZariskiChart (k := Λ) (K := K) F.p (pullback F.X F.π) F.X}
  {zc₁ : BoundaryZariskiChart (k := Λ) (K := K₁) F₁.p (pullback F₁.X F₁.π) F₁.X}
  {zc₂ : BoundaryZariskiChart (k := Λ) (K := K₂) F₂.p (pullback F₂.X F₂.π) F₂.X}
  {zh : BoundaryZariskiChart (k := Λ) (K := K₃) F₃.p (pullback F₃.X F₃.π) F₃.X}
  {A₁ : Subalgebra Λ K₁} {a : K₁} {h : K} {e₁ e₂ : ℕ} {f : Fin (e₁ + e₂) → K₁} {h₂ : K₂} {e₃ e₄ : ℕ}
  {z : Fin (e₃ + e₄) → K₃} {I : Finset (Fin r)} {J₁ : Finset (Fin zc₁.n)} {μ₁ : {i // i ∈ I} ≃ {l // l ∈ J₁}}
  {lam : Fin r → K₂} {σ₁ : Fin zc₁.n ≃ Fin zc.n ⊕ Fin (e₁ + e₂)}
  {σ₂ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J₁} ⊕ {i // i ∈ I}} {σ₃ : Fin zh.n ≃ Fin zc₂.n ⊕ Fin (e₃ + e₄)}

variable (σ₁ J₁) in
def matchedLogCoords : Finset (Fin zc.n) := Finset.univ.filter (fun l => σ₁.symm (Sum.inl l) ∈ J₁)

variable (K₂ f z) in
noncomputable def fiberCoords : Fin (e₁ + e₂ + (e₃ + e₄)) → K₃ :=
  fun k => Sum.elim (fun k => algebraMap K₂ K₃ (algebraMap K₁ K₂ (f k))) z (finSumFinEquiv.symm k)

variable (K₃) in
noncomputable def algebraMapFamily (v : Fin r → K₂) : Fin r → K₃ := fun i => algebraMap K₂ K₃ (v i)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
