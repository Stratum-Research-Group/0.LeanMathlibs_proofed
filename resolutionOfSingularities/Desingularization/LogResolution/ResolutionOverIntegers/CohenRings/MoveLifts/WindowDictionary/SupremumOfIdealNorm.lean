import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ClosedBallNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltCenterHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

namespace ChartLiftSupremum

namespace CoherentIdealMembership
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_of_mem_isCoherentIdeal {V : PointSpace k K} {J : IdealSheaf k K} (hV : ∀ R ∈ V, ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V)
    (hJ : IsCoherentIdeal V J) {R : Subalgebra k K} (hR : R ∈ V) {f : K} (hf : f ∈ J R) : f ∈ R := by
  obtain ⟨A, hA, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  rw [hS R hRA] at hf
  have hSR : S ⊆ (R : Set K) := fun x hx => le_of_mem_spec hRA (hSA hx)
  have h2 : Submodule.span R S ≤ Subalgebra.toSubmodule (Algebra.ofId R K).range := by
    refine Submodule.span_le.2 fun x hx => ?_
    exact ⟨⟨x, hSR hx⟩, rfl⟩
  obtain ⟨y, hy⟩ := h2 hf
  rw [← hy]; exact y.2

theorem one_mem_spanIn_of_isUnit {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ spanIn R S) (hu : IsUnitIn R x) :
    (1 : K) ∈ spanIn R S := by
  obtain ⟨-, hx0, hxi⟩ := hu
  have := Submodule.smul_mem (Submodule.span R S) (⟨x⁻¹, hxi⟩ : R) hx
  rw [Subalgebra.smul_def] at this
  change (1 : K) ∈ Submodule.span R S
  simpa [inv_mul_cancel₀ hx0] using this
end CoherentIdealMembership

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem inBall_self {π : IdealSheaf Λ K} {U : PointSpace Λ K} {P : UntiltPoint Vp Λ K t}
    (h : ∃ (c : ZariskiChart p π U) (jj : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c (AlgHom.id Λ K) P jj τ)
    (r : NNReal) : InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P P r false := by
  obtain ⟨c, jj, τ, hl⟩ := h
  refine ⟨c, jj, jj, τ, τ, hl, hl, near_self Vp c.C jj, ?_⟩
  simp only [Bool.false_eq_true, if_false, dist_self]
  exact zero_le

variable {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (V : PointSpace Λ K) (T : IdealSheaf Λ K)

theorem bddAbove_untiltIdealNorm_ball {J : IdealSheaf Λ K} (hV : ∀ R ∈ V, ∃ A : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V)
    (hJ : IsCoherentIdeal V J) (P : UntiltPoint Vp Λ K t) (r : NNReal) (b : Bool) :
    BddAbove {x | ∃ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q r b ∧ x = untiltIdealNorm V J Q} := by
  refine ⟨1, ?_⟩
  rintro x ⟨Q, -, rfl⟩
  exact untiltIdealNorm_le_one hV hJ Q

theorem untiltIdealNorm_le_supremum {J : IdealSheaf Λ K} (hV : ∀ R ∈ V, ∃ A : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V)
    (hJ : IsCoherentIdeal V J) (P : UntiltPoint Vp Λ K t)
    (hP : InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P P (untiltIdealNorm V T P).toNNReal false) :
    untiltIdealNorm V J P ≤ ballSupNorm F V T J P :=
  le_csSup (bddAbove_untiltIdealNorm_ball F V hV hJ P _ false) ⟨P, hP, rfl⟩

theorem supremum_eq_untiltIdealNorm {J : IdealSheaf Λ K} (P : UntiltPoint Vp Λ K t)
    (hP : InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P P (untiltIdealNorm V T P).toNNReal false)
    (hV : ∀ R ∈ V, ∃ A : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) (hJ : IsCoherentIdeal V J)
    (hcl : ∀ Q, InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ K) P Q (untiltIdealNorm V T P).toNNReal false →
      untiltIdealNorm V J Q ≤ untiltIdealNorm V J P) :
    ballSupNorm F V T J P = untiltIdealNorm V J P := by
  refine le_antisymm ?_ (untiltIdealNorm_le_supremum F V T hV hJ P hP)
  refine csSup_le ⟨_, P, hP, rfl⟩ ?_
  rintro x ⟨Q, hQ, rfl⟩
  exact hcl Q hQ

end
end ChartLiftSupremum

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
