import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SimilarityOfMoveLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

namespace TwistedMoveLift

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem teichmullerCharacter_single {l : ℕ} (γ : Fin l → Oˣ) (i : Fin l) :
    (teichmullerCharacter p γ (Pi.single i 1) : WittVector p O) = WittVector.teichmuller p (γ i : O) := by
  unfold teichmullerCharacter
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem v_eq_one_of_v_sub_one_lt_one {c : O} (hc : Vp.v (c - 1) < 1) : Vp.v c = 1 := by
  have e : c = (c - 1) + 1 := by ring
  apply le_antisymm
  · rw [e]
    exact (Vp.v.map_add _ _).trans (max_le (le_of_lt hc) (by rw [map_one]))
  · by_contra h
    push_neg at h
    have e1 : (1 : O) = c - (c - 1) := by ring
    have key := Vp.v.map_sub c (c - 1)
    rw [← e1, map_one] at key
    exact absurd (lt_of_le_of_lt key (max_lt h hc)) (lt_irrefl _)

theorem v_mul_sub_one_lt_one {a b : O} (ha : Vp.v (a - 1) < 1) (hb : Vp.v (b - 1) < 1) : Vp.v (a * b - 1) < 1 := by
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt ?_ ha)
  rw [map_mul, v_eq_one_of_v_sub_one_lt_one Vp ha, one_mul]
  exact hb

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem isChartLift_base_of_twist {F₀ : InvertibleBoundaryVariety k K 0 p tt} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {Q Q₀ : UntiltPoint Vp k K' tt}
    (γ : Fin l → Oˣ)
    (hhom : ∀ (u : Fin l → ℤ) (f : K'), f ∈ X'.F.G.pc u → (f ∈ Q₀.R ↔ f ∈ Q.R) ∧ Q₀.seminorm f = Q.seminorm f ∧
        ∀ (h : f ∈ Q.R) (h₀ : f ∈ Q₀.R) (x : WittVector p O),
          (Q.η ⟨f, h⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ x) ↔
          Q₀.η ⟨f, h₀⟩ = algebraMap (UntiltRing Vp Q₀.ξ) (UntiltField Vp Q₀.ξ)
            (Ideal.Quotient.mk _ ((teichmullerCharacter p γ u : WittVector p O) * x))))
    {c₁ : ZariskiChart p F₀.π F₀.X} {j' : c₁.S →+* WittVector p O} {τ' : Fin c₁.n → O}
    (hL' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c₁ (IsScalarTower.toAlgHom k K K') Q₀ j' τ') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c₁ (IsScalarTower.toAlgHom k K K') Q j' τ' := by
  have hdeg : ∀ a : K, (IsScalarTower.toAlgHom k K K') a ∈ X'.F.G.pc 0 := fun a => X'.deg0 a
  refine ⟨fun a ha => ?_, hL'.2.1, fun a s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := hL'.1 a ha
    exact ⟨(hhom 0 _ (hdeg a)).1.1 h1, by rw [← (hhom 0 _ (hdeg a)).2.1]; exact h2⟩
  · obtain ⟨h₀, e⟩ := hL'.2.2 a s hs
    have hmem := (hhom 0 _ (hdeg _)).1.1 h₀
    refine ⟨hmem, ?_⟩
    have key := (hhom 0 _ (hdeg _)).2.2 hmem h₀ (j' s)
    rw [teichmullerCharacter_zero, Units.val_one, one_mul] at key
    exact (key.2 e.symm).symm

theorem isMove_of_isMove_twist {F₀ : InvertibleBoundaryVariety k K 0 p tt} {N l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {Q Q₀ : UntiltPoint Vp k K' tt}
    (γ : Fin l → Oˣ) (c : Fin l → O) (hγc : ∀ i, (γ i : O) * c i = 1) (hc : ∀ i, Vp.v (c i - 1) < 1)
    (hX : Q₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F X'.F.X ↔ Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F X'.F.X)
    (hhom : ∀ (u : Fin l → ℤ) (f : K'), f ∈ X'.F.G.pc u → (f ∈ Q₀.R ↔ f ∈ Q.R) ∧ Q₀.seminorm f = Q.seminorm f ∧
        ∀ (h : f ∈ Q.R) (h₀ : f ∈ Q₀.R) (x : WittVector p O),
          (Q.η ⟨f, h⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ x) ↔
          Q₀.η ⟨f, h₀⟩ = algebraMap (UntiltRing Vp Q₀.ξ) (UntiltField Vp Q₀.ξ)
            (Ideal.Quotient.mk _ ((teichmullerCharacter p γ u : WittVector p O) * x))))
    {P' : UntiltPoint Vp k K' tt} (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q₀ true) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q true := by
  obtain ⟨hP', hQ₀, hball, htilt⟩ := hM
  refine ⟨hP', hX.1 hQ₀, ?_, fun i => ?_⟩
  · obtain ⟨c₁, j, j', τ, τ', hL, hL', hsc, hd⟩ := hball
    exact ⟨c₁, j, j', τ, τ', hL, isChartLift_base_of_twist γ hhom hL', hsc, hd⟩
  · obtain ⟨vb, c', ht1, ⟨h₀, e⟩, hc'⟩ := htilt i
    have hc'' : Vp.v (c' - 1) < 1 := by simpa using hc'
    have hdv := X'.degv i
    have hmem := (hhom _ _ hdv).1.1 h₀
    refine ⟨vb, c' * c i, ht1, ⟨hmem, ((hhom _ _ hdv).2.2 hmem h₀ _).2 ?_⟩, ?_⟩
    · rw [e, teichmullerCharacter_single, ← map_mul]
      congr 3
      linear_combination (-(vb * c')) * hγc i
    · simpa using v_mul_sub_one_lt_one Vp hc'' (hc i)

end

end TwistedMoveLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
