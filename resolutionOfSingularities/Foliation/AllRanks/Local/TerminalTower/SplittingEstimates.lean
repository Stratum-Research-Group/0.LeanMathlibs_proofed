import Foliation.AllRanks.Local.TerminalTower.Statements
import Foliation.AllRanks.Local.TerminalTower.CyclicBlockStatements
import Foliation.Curves.Local.ThickTowers.SmallChartSplittingAdapted
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts
import Foliation.Curves.Local.ThickTowers.FixedSplittingStandingFacts

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers Finset

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section Case0W
variable [CharZero Ω] {K : IntermediateField k Ω}

structure SplittingHypotheses (D : Derivation k Ω Ω) (Fr : MonomialFrame K) (abar : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg → Ω) (τ : ℝ) :
    Prop where
  phi_nonneg : ((0 : ℝ) : EReal) ≤ derivationOrder D
  hτ : 0 < τ
  tau_le_nu_coord : ∀ p, (τ : EReal) ≤ addVal (D (Sum.elim Fr.valueCoord Fr.residueCoord p) / Sum.elim Fr.valueCoord (fun _ => (1 : Ω)) p - abar p)
  mapsTo_frameFieldAlgClosure_of_coord : ∀ θ : Derivation k Ω Ω,
    (∀ p, θ (Sum.elim Fr.valueCoord Fr.residueCoord p) = abar p * Sum.elim Fr.valueCoord (fun _ => (1 : Ω)) p) →
    ∀ h ∈ frameFieldAlgClosure Fr, θ h ∈ frameFieldAlgClosure Fr

variable {D : Derivation k Ω Ω} {Fr : MonomialFrame K} {abar : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg → Ω} {τ : ℝ}

theorem lowPartNoTie_estimates (H : SplittingHypotheses D Fr abar τ) (F : BaseDualFrame Fr) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    (∀ p, ‖E (F.ξ p) / F.normalizer p - abar p‖ ≤ Real.exp (-τ)) ∧
    DerivationOrderGeOn (lowComponentBase F abar E) Set.univ (3 * τ / 4) := by
  have hDE := coe_le_phi_iff_derivationOrderGeOn.mp hE
  have hco : ∀ p, ‖E (F.ξ p) / F.normalizer p - abar p‖ ≤ Real.exp (-τ) := by
    intro p
    have h1 : ‖D (F.ξ p) / F.normalizer p - abar p‖ ≤ Real.exp (-τ) := by
      have := coe_le_nu_iff_norm_le.mp (H.tau_le_nu_coord p)
      rw [F.ξ_eq, F.normalizer_eq]; exact this
    have h2 : ‖(D - E) (F.ξ p) / F.normalizer p‖ ≤ Real.exp (-τ) :=
      norm_div_normalizer_le_exp (F.normalizer_ne_zero p) (F.toDualDerivationFrame.norm_coord_le_norm_normalizer p) (hDE _ trivial)
    have : E (F.ξ p) / F.normalizer p - abar p = (D (F.ξ p) / F.normalizer p - abar p) - (D - E) (F.ξ p) / F.normalizer p := by
      rw [Derivation.sub_apply]; ring
    rw [this, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (_root_.max_le h1 (by rwa [norm_neg]))
  exact ⟨hco, (derivationOrderGeOn_frameCombination F.toDualDerivationFrame Finset.univ _ fun p _ => hco p).mono (by linarith)⟩

theorem phi_splitDerivationNoTie_nonneg (H : SplittingHypotheses D Fr abar τ) (F : BaseDualFrame Fr) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    ((0 : ℝ) : EReal) ≤ derivationOrder (splitDerivationBase F abar E) := by
  have hτ := H.hτ
  have b0 : DerivationOrderGeOn D Set.univ 0 := coe_le_phi_iff_derivationOrderGeOn.mp H.phi_nonneg
  have b1 : DerivationOrderGeOn (D - E) Set.univ 0 := (coe_le_phi_iff_derivationOrderGeOn.mp hE).mono hτ.le
  have b2 : DerivationOrderGeOn (lowComponentBase F abar E) Set.univ 0 := (lowPartNoTie_estimates H F hη hE).2.mono (by linarith)
  refine coe_le_phi_iff_derivationOrderGeOn.mpr (((b0.sub_of_same_bound b1).sub_of_same_bound b2).congr fun x _ => ?_)
  simp [splitDerivationBase]

theorem splitDerivationNoTie_apply_coord (F : BaseDualFrame Fr) (E : Derivation k Ω Ω) (p : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg) :
    splitDerivationBase F abar E (Sum.elim Fr.valueCoord Fr.residueCoord p) = abar p * Sum.elim Fr.valueCoord (fun _ => (1 : Ω)) p := by
  have := splitDerivationBase_coord (abar := abar) F E p; rwa [F.ξ_eq, F.normalizer_eq] at this

theorem splitDerivationNoTie_sub_splitDerivationNoTie_estimate (H : SplittingHypotheses D Fr abar τ) (F F' : BaseDualFrame Fr) (hη : F.η < τ / 4)
    (hη' : F'.η < τ / 4) (E E' : Derivation k Ω Ω)
    (hE : ((τ : ℝ) : EReal) ≤ derivationOrder (D - E)) (hE' : ((τ : ℝ) : EReal) ≤ derivationOrder (D - E')) :
    splitDerivationBase F abar E - splitDerivationBase F' abar E' ∈ boundedDerivationsKilling (frameFieldAlgClosure Fr) ∧
    ((3 * τ / 4 : ℝ) : EReal) ≤ derivationOrder (splitDerivationBase F abar E - splitDerivationBase F' abar E') := by
  have hτ := H.hτ
  have b1 : DerivationOrderGeOn (D - E) Set.univ (3 * τ / 4) := (coe_le_phi_iff_derivationOrderGeOn.mp hE).mono (by linarith)
  have b2 : DerivationOrderGeOn (D - E') Set.univ (3 * τ / 4) := (coe_le_phi_iff_derivationOrderGeOn.mp hE').mono (by linarith)
  have b3 := (lowPartNoTie_estimates H F hη hE).2
  have b4 := (lowPartNoTie_estimates H F' hη' hE').2
  have hβ : DerivationOrderGeOn (splitDerivationBase F abar E - splitDerivationBase F' abar E') Set.univ (3 * τ / 4) :=
    (((b2.sub_of_same_bound b1).sub_of_same_bound b3).add_of_same_bound b4).congr fun x _ => by simp [splitDerivationBase]; ring
  have hx := splitDerivationNoTie_apply_coord (abar := abar) F E
  have hx' := splitDerivationNoTie_apply_coord (abar := abar) F' E'
  refine ⟨mem_boundedDerivationsKilling_of_derivationOrderGeOn_of_forall_eq_zero hβ ?_, coe_le_phi_iff_derivationOrderGeOn.mpr hβ⟩
  refine derivation_vanishes_on_frameFieldAlgClosure Fr _ (fun l => ?_) (fun j => ?_)
  · have := hx (Sum.inl l); have := hx' (Sum.inl l)
    simp_all [Derivation.sub_apply]
  · have := hx (Sum.inr j); have := hx' (Sum.inr j)
    simp_all [Derivation.sub_apply]

end Case0W

end

end Foliation.AllRanks.Local.TerminalTower
