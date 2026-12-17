import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CompletedBallRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe w

noncomputable section

variable {p n : ℕ} [hp : Fact p.Prime] {S : Type w} [CommRing S]

def completionChartMap (C : StrictLogChart p n S) (γ : Fin n → ℕ) : MvPolynomial (Fin (n + n)) ℤ →+* completedBallRing C γ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun k => polynomialToCompletion C γ (chartCoordinates C k))

theorem coordinateMap_X (C : StrictLogChart p n S) (γ : Fin n → ℕ) (k : Fin (n + n)) :
    completionChartMap C γ (MvPolynomial.X k) = polynomialToCompletion C γ (chartCoordinates C k) := MvPolynomial.eval₂Hom_X' _ _ _

theorem isFPair_and_isNoetherianRing (hCN : AdicCompletionNoetherian.{w}) (C : StrictLogChart p n S) (γ : Fin n → ℕ) :
    IsPBasisPair p (fun k => completionChartMap C γ (MvPolynomial.X k)) ∧ IsNoetherianRing (completedBallRing C γ) := by
  have : IsNoetherianRing S := C.noeth
  have hN : IsNoetherianRing (completedBallRing C γ) := hCN _ _
  refine ⟨?_, hN⟩
  show IsSMulRegular _ _ ∧ IsAdicComplete _ _ ∧ NilpotentLifting.IsPBasis _ _
  refine ⟨?_, ?_, ?_⟩
  · have h0 : IsSMulRegular (MvPolynomial (Fin n) S) ((p : ℕ) : MvPolynomial (Fin n) S) :=
      PBasisPair.isSMulRegular_natCast_mvPolynomial C.fpair.1
    have h1 := FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat (A := localizedPolynomialRing n S) h0
    have h2 := FrobeniusIdealRefinement.isSMulRegular_algebraMap_of_flat (A := completedBallRing C γ) h1
    simpa using h2
  · refine isAdicComplete_of_fg_of_le_map_adicIdeal C γ _ (Submodule.fg_span_singleton _) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact natCast_p_mem_map_adicIdeal C γ
  · have h := FrobeniusIdealRefinement.isPBasis_quotient_adicCompletion_away hp.out (isPBasis_mod_p_coordinates C) 1 (completionIdeal C γ) hN
    simp only [coordinateMap_X]
    exact h

theorem isClosedIdeal_of_isNoetherianRing {D : Type*} [CommRing D] [IsNoetherianRing D] (dd : Ideal D)
    (hc : IsAdicComplete dd D) (I : Ideal D) : NilpotentLifting.IsAdicClosed dd I := by
  apply le_antisymm
  · intro z hz
    have hH := (FrobeniusIdealRefinement.isAdicComplete_map_quotient dd hc I).toIsHausdorff
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine hH.haus' _ fun m => ?_
    rw [FrobeniusIdealRefinement.smodEq_pow_smul_top_iff_sub_mem, sub_zero]
    have h1 : z ∈ I ⊔ dd ^ m := (Ideal.mem_iInf.1 hz) m
    have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) h1
    rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow] at h2
  · exact le_iInf fun m => le_sup_left

def monomialIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) : Ideal (completedBallRing C γ) := Ideal.span {baseToCompletion C γ (logMonomial C γ)}

def shiftTopologyIdeal (C : StrictLogChart p n S) (γ : Fin n → ℕ) : Ideal (completedBallRing C γ) := Ideal.span {(p : completedBallRing C γ), baseToCompletion C γ (logMonomial C γ)}

def shiftPair (C : StrictLogChart p n S) (γ : Fin n → ℕ) : NilpotentLifting.ReductionWithLiftedGenerators (fun i => C.coord i) (monomialIdeal C γ) :=
  ⟨((Ideal.Quotient.mk (monomialIdeal C γ)).comp (baseToCompletion C γ),
    fun i => baseToCompletion C γ (C.coord i) + baseToCompletion C γ (C.logFactor i * logMonomial C γ) * ballCoordinate C γ i), fun i => by
    show Ideal.Quotient.mk _ (_ + _) = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.eq, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.2 ⟨baseToCompletion C γ (C.logFactor i) * ballCoordinate C γ i, by rw [map_mul]; ring⟩⟩

theorem bijective_toPair_shiftIdeal (hCN : AdicCompletionNoetherian.{w}) (C : StrictLogChart p n S) (γ : Fin n → ℕ) :
    Function.Bijective (NilpotentLifting.toReductionWithLiftedGenerators (fun i => C.coord i) (monomialIdeal C γ)) := by
  have : IsNoetherianRing (completedBallRing C γ) := (isFPair_and_isNoetherianRing hCN C γ).2
  have hfg : (shiftTopologyIdeal C γ).FG := by
    classical
    exact ⟨{(p : completedBallRing C γ), baseToCompletion C γ (logMonomial C γ)}, by simp [shiftTopologyIdeal]⟩
  have hc : IsAdicComplete (shiftTopologyIdeal C γ) (completedBallRing C γ) := by
    refine isAdicComplete_of_fg_of_le_map_adicIdeal C γ _ hfg ?_
    rw [shiftTopologyIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨natCast_p_mem_map_adicIdeal C γ, gammaMonomial_mem_map_adicIdeal C γ⟩
  have hle : monomialIdeal C γ ≤ shiftTopologyIdeal C γ := Ideal.span_mono (Set.singleton_subset_iff.2 (by simp))
  exact PBasisExpansionLifting.formallyEtaleAdicLifting p hp.out S n (fun i => C.coord i) C.fpair (completedBallRing C γ) (shiftTopologyIdeal C γ) hfg hc
    ⟨1, by rw [pow_one]; exact Ideal.subset_span (Set.mem_insert _ _)⟩ (monomialIdeal C γ) hle
    (isClosedIdeal_of_isNoetherianRing _ hc _)

def shiftMap (hCN : AdicCompletionNoetherian.{w}) (C : StrictLogChart p n S) (γ : Fin n → ℕ) : S →+* completedBallRing C γ :=
  Classical.choose ((bijective_toPair_shiftIdeal hCN C γ).2 (shiftPair C γ))

theorem toPair_shift_eq_shiftPair (hCN : AdicCompletionNoetherian.{w}) (C : StrictLogChart p n S) (γ : Fin n → ℕ) :
    NilpotentLifting.toReductionWithLiftedGenerators (fun i => C.coord i) (monomialIdeal C γ) (shiftMap hCN C γ) = shiftPair C γ :=
  Classical.choose_spec ((bijective_toPair_shiftIdeal hCN C γ).2 (shiftPair C γ))

theorem shift_apply_coordinate (hCN : AdicCompletionNoetherian.{w}) (C : StrictLogChart p n S) (γ : Fin n → ℕ) (i : Fin n) :
    shiftMap hCN C γ (C.coord i) = baseToCompletion C γ (C.coord i) + baseToCompletion C γ (C.logFactor i * logMonomial C γ) * ballCoordinate C γ i :=
  congrFun (congrArg (fun q => q.1.2) (toPair_shift_eq_shiftPair hCN C γ)) i

theorem shift_sub_mem_span_gammaMonomial (hCN : AdicCompletionNoetherian.{w}) (C : StrictLogChart p n S) (γ : Fin n → ℕ) (s : S) :
    shiftMap hCN C γ s - baseToCompletion C γ s ∈ Ideal.span {baseToCompletion C γ (logMonomial C γ)} := by
  have h := RingHom.congr_fun (congrArg (fun q => q.1.1) (toPair_shift_eq_shiftPair hCN C γ)) s
  simp only [NilpotentLifting.toReductionWithLiftedGenerators, shiftPair, RingHom.comp_apply] at h
  exact Ideal.Quotient.eq.1 h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
