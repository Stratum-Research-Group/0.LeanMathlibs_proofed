import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

namespace ChartLiftSupremum

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_zero (V : PerfectCompleteValuation p O) (ξ : WittVector p O) : untiltNorm V ξ 0 = 0 := by
  unfold untiltNorm
  refine le_antisymm ?_ bot_le
  exact csInf_le (OrderBot.bddBelow _)
    ⟨0, show (0 : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p 0, ξ} : Set (WittVector p O)) from
      Ideal.zero_mem _, map_zero _⟩

theorem dist_self (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S)
    (j : S →+* WittVector p O) : chartDistance V C j j = 0 := by
  unfold chartDistance
  simp only [sub_self, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.untiltNorm_zero, zero_div]
  exact Finset.sup_bot _

theorem near_self (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S)
    (j : S →+* WittVector p O) : IsNear V C j j :=
  ⟨0, by rw [V.v.map_zero]; exact zero_lt_one, fun s => by
    rw [RingHom.comp_apply, sub_self]; exact Ideal.zero_mem _⟩
end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem le_of_mem_spec {A R : Subalgebra Λ K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_of_mem_isCoherentIdeal {V : PointSpace Λ K} {J : IdealSheaf Λ K} (hV : ∀ R ∈ V, ∃ A : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V)
    (hJ : IsCoherentIdeal V J) {R : Subalgebra Λ K} (hR : R ∈ V) {f : K} (hf : f ∈ J R) : f ∈ R := by
  obtain ⟨A, hA, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  rw [hS R hRA] at hf
  have hSR : S ⊆ (R : Set K) := fun x hx => le_of_mem_spec hRA (hSA hx)
  have h2 : Submodule.span R S ≤ Subalgebra.toSubmodule (Algebra.ofId R K).range := by
    refine Submodule.span_le.2 fun x hx => ?_
    exact ⟨⟨x, hSR hx⟩, rfl⟩
  obtain ⟨y, hy⟩ := h2 hf
  rw [← hy]; exact y.2

theorem untiltIdealNorm_le_one {V : PointSpace Λ K} {J : IdealSheaf Λ K}
    (hV : ∀ R ∈ V, ∃ A : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V)
    (hJ : IsCoherentIdeal V J) (Q : UntiltPoint Vp Λ K t) : untiltIdealNorm V J Q ≤ 1 := by
  unfold untiltIdealNorm
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨R, hR, hc, f, hf, rfl⟩
  exact (hc.2 f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.mem_of_mem_isCoherentIdeal hV hJ hR hf)).1

end

variable (Λ : Type u) [CommRing Λ]

def NormLeOnClosedBallOfOpenBall : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
  [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
  (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ), MonicPolynomialsHaveRoots Vp → WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ J₁, IsCoherentIdeal V J₁ → F.G.IsHomogeneousIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) → ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V,
    (∀ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal true →
      untiltIdealNorm V J₁ Q ≤ untiltIdealNorm V J₁ P) →
    ∀ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal false →
      untiltIdealNorm V J₁ Q ≤ untiltIdealNorm V J₁ P

end ChartLiftSupremum

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
