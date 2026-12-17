import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SeparableAlgebraicExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
open scoped Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

def EtaleDomainLocallyMonogenic : Prop := ∀ (R₀ B : Type u) [CommRing R₀] [CommRing B] [IsDomain B] [Algebra R₀ B] [Algebra.Etale R₀ B]
  (Q : Ideal B) [Q.IsPrime], ∃ θ : B, ∃ G : R₀[X], G.Monic ∧ Polynomial.aeval θ G = 0 ∧
    Polynomial.aeval θ (Polynomial.derivative G) ∉ Q ∧
    ∀ b : B, ∃ P₁ P₂ : R₀[X], Polynomial.aeval θ P₂ ∉ Q ∧ Polynomial.aeval θ P₂ * b = Polynomial.aeval θ P₁

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem map_val_injective {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ R}
    (h : MvPowerSeries.map R.val.toRingHom F = MvPowerSeries.map R.val.toRingHom G) : F = G := by
  ext d
  have := congrArg (coeff d) h
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
  exact this

def restrictCoeffs (R : Subalgebra vk.integer K) (F : MvPowerSeries σ K) (h : HasCoeffsIn (R : Set K) F) : MvPowerSeries σ R :=
  fun d => ⟨coeff d F, h d⟩

theorem map_restrictCoeffs (R : Subalgebra vk.integer K) (F : MvPowerSeries σ K) (h : HasCoeffsIn (R : Set K) F) :
    MvPowerSeries.map R.val.toRingHom (restrictCoeffs R F h) = F := by
  ext d
  rw [MvPowerSeries.coeff_map]
  rfl

noncomputable def restrictCoeffsRingHom (R : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (R : Set K) b) :
    B →+* MvPowerSeries σ R where
  toFun b := restrictCoeffs R (b : MvPowerSeries σ K) (hB b b.2)
  map_one' := map_val_injective (by rw [map_restrictCoeffs, map_one]; rfl)
  map_mul' x y := map_val_injective (by rw [map_mul, map_restrictCoeffs, map_restrictCoeffs, map_restrictCoeffs]; rfl)
  map_zero' := map_val_injective (by rw [map_restrictCoeffs, map_zero]; rfl)
  map_add' x y := map_val_injective (by rw [RingHom.map_add, map_restrictCoeffs, map_restrictCoeffs, map_restrictCoeffs]; rfl)

theorem coeff_restrictCoeffsRingHom (R : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K)) (hB : ∀ b ∈ B, HasCoeffsIn (R : Set K) b)
    (b : B) (d : σ →₀ ℕ) : ((coeff d (restrictCoeffsRingHom R B hB b) : R) : K) = coeff d (b : MvPowerSeries σ K) := rfl

theorem hasUnitCoeff_of_not_hasCoeffsIn_nonunitsIn {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (h : ¬ HasCoeffsIn (nonunitsIn R) F) : HasUnitCoeff R F := by
  obtain ⟨d, hd⟩ : ∃ d, coeff d F ∉ nonunitsIn R := by
    by_contra h'
    simp only [not_exists, not_not] at h'
    exact h h'
  exact ⟨d, by by_contra h'; exact hd ⟨hF d, h'⟩⟩

theorem eval₂_coe_eq_eval_map {R₀ : Type*} [CommRing R₀] (B : Subalgebra vk.integer (MvPowerSeries σ K)) (s : R₀ →+* B) (θ : B)
    (P : R₀[X]) : ((P.eval₂ s θ : B) : MvPowerSeries σ K) = (P.map (B.val.toRingHom.comp s)).eval ((θ : B) : MvPowerSeries σ K) := by
  rw [Polynomial.eval_map]
  exact Polynomial.hom_eval₂ P s B.val.toRingHom θ

theorem exists_monic_simple_root_of_etale (hE : EtaleDomainLocallyMonogenic.{u}) {R₀ B : Type u} [CommRing R₀] [CommRing B] [IsDomain B] (s : R₀ →+* B)
    (hs : s.Etale) (Q : Ideal B) [Q.IsPrime] : ∃ θ : B, ∃ G : R₀[X], G.Monic ∧ G.eval₂ s θ = 0 ∧
      (Polynomial.derivative G).eval₂ s θ ∉ Q ∧
      ∀ b : B, ∃ P₁ P₂ : R₀[X], P₂.eval₂ s θ ∉ Q ∧ P₂.eval₂ s θ * b = P₁.eval₂ s θ := by
  letI := s.toAlgebra
  haveI : Algebra.Etale R₀ B := hs
  obtain ⟨θ, G, hGm, hG0, hGd, hrep⟩ := hE R₀ B Q
  exact ⟨θ, G, hGm, hG0, hGd, hrep⟩

set_option maxHeartbeats 800000 in
theorem exists_isInHenselization_of_isAlgebraicOn (hBase : SpecLocalizationProperties vk) (hE : EtaleDomainLocallyMonogenic.{u}) (hES : EtaleSeriesHaveCoeffsInFieldOfDefinition vk) (p : LocalPresentation vk K) (A R : Subalgebra vk.integer K)
    (hA : GlobalPrincipalization.IsAffineChart A) (hp : p.IsAlgebraicOn A) (hR : R ∈ spec A) (hT : p.T ∈ nonunitsIn R) : ∃ S, A ≤ S ∧ IsInHenselization R S p.τ := by
  obtain ⟨hRloc, hAR⟩ := hBase.spec_iff.1 hR
  have hLR := isLocalRing_of_isLocalSubalgebra hRloc
  obtain ⟨hTA, B, s, t, hBA, hsX, htX, hsC, htC, hs, ht, hres⟩ := hp
  have hBR : ∀ b ∈ B, HasCoeffsIn (R : Set K) b := fun b hb d => hAR.1 (hBA b hb d)
  let ψ : B →+* MvPowerSeries (Fin p.N) (IsLocalRing.ResidueField R) :=
    (MvPowerSeries.map (IsLocalRing.residue R)).comp (restrictCoeffsRingHom R B hBR)
  have : IsDomain (MvPowerSeries (Fin p.N) (IsLocalRing.ResidueField R)) := NoZeroDivisors.to_isDomain _
  let Q := RingHom.ker ψ
  have hQ : Q.IsPrime := RingHom.ker_isPrime ψ
  have memQ : ∀ b : B, b ∈ Q ↔ HasCoeffsIn (nonunitsIn R) (b : MvPowerSeries (Fin p.N) K) := by
    intro b
    rw [RingHom.mem_ker]
    constructor
    · intro h d
      have := congrArg (coeff d) h
      rw [RingHom.comp_apply, MvPowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnitIn] at this
      exact ⟨hBR b b.2 d, this⟩
    · intro h
      ext d
      rw [RingHom.comp_apply, MvPowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnitIn]
      exact (h d).2
  have hU : ∀ b : B, b ∉ Q → HasUnitCoeff R (b : MvPowerSeries (Fin p.N) K) := fun b hb =>
    hasUnitCoeff_of_not_hasCoeffsIn_nonunitsIn (hBR b b.2) (fun h => hb ((memQ b).2 h))
  have hCT : ∀ b : B, (b : MvPowerSeries (Fin p.N) K) = C p.T → b ∈ Q := by
    classical
    intro b hb
    refine (memQ b).2 fun d => ?_
    rw [hb, coeff_C]
    split_ifs
    · exact hT
    · exact ⟨Subalgebra.zero_mem _, fun h => h.2.1 rfl⟩
  obtain ⟨θ, G, hGm, hG0, hGd, hrep⟩ := exists_monic_simple_root_of_etale hE s hs Q
  let ι : MvPolynomial (Fin p.N) A →+* MvPowerSeries (Fin p.N) K := B.val.toRingHom.comp s
  have hι : ∀ P, ι P ∈ polynomialSubalgebra A (Fin p.N) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      show ((s (MvPolynomial.C a) : B) : MvPowerSeries (Fin p.N) K) ∈ _
      rw [hsC]
      exact Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩)
    | add P P' hP hP' =>
      rw [RingHom.map_add]
      exact Subalgebra.add_mem _ hP hP'
    | mul_X P i hP =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hP ?_
      show ((s (MvPolynomial.X i) : B) : MvPowerSeries (Fin p.N) K) ∈ _
      rw [hsX]
      exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hkey : ∀ P : (MvPolynomial (Fin p.N) A)[X],
      ((P.eval₂ s θ : B) : MvPowerSeries (Fin p.N) K) = (P.map ι).eval (θ : MvPowerSeries (Fin p.N) K) :=
    fun P => eval₂_coe_eq_eval_map B s θ P
  have hpoly : ∀ P : (MvPolynomial (Fin p.N) A)[X], ((P.eval₂ s θ : B) : MvPowerSeries (Fin p.N) K) ∈
      polynomialSubalgebra A (Fin p.N) ⊔ Algebra.adjoin vk.integer {(θ : MvPowerSeries (Fin p.N) K)} := by
    intro P
    have hθm : (θ : MvPowerSeries (Fin p.N) K) ∈ polynomialSubalgebra A (Fin p.N) ⊔ Algebra.adjoin vk.integer {(θ : MvPowerSeries (Fin p.N) K)} :=
      le_sup_right (a := polynomialSubalgebra A (Fin p.N)) (Algebra.subset_adjoin (Set.mem_singleton _))
    have hιm : ∀ c, ι c ∈ polynomialSubalgebra A (Fin p.N) ⊔ Algebra.adjoin vk.integer {(θ : MvPowerSeries (Fin p.N) K)} :=
      fun c => le_sup_left (b := Algebra.adjoin vk.integer {(θ : MvPowerSeries (Fin p.N) K)}) (hι c)
    rw [hkey, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hιm _) (Subalgebra.pow_mem _ hθm _)
  have keeps : MapsCoeffsInto p.τ (A : Set K) := by
    intro f hf d
    rw [← htC ⟨f, hf⟩]
    exact hBA _ (t _).2 d
  obtain ⟨⟨n, d, hd, hnd⟩, -⟩ := hres Q hQ hCT θ
  refine ⟨A, le_rfl, hAR.1, keeps, (θ : MvPowerSeries (Fin p.N) K), ι n, ι d, G.map ι, hBA θ θ.2, hGm.map ι,
    fun i => by rw [Polynomial.coeff_map]; exact hι _, by rw [← hkey, hG0]; rfl, ?_, hι n, hι d, hU _ hd, ?_, ?_⟩
  · rw [Polynomial.derivative_map, ← hkey]
    exact hU _ hGd
  · intro e
    have := (memQ _).1 hnd e
    rwa [Subalgebra.coe_sub, Subalgebra.coe_mul] at this
  · refine ⟨fun f hf => ?_, hES A B s hA hBA hsX hsC hs θ θ.2⟩
    obtain ⟨P₁, P₂, h2, he⟩ := hrep (t (MvPolynomial.C ⟨f, hf⟩))
    refine ⟨_, hpoly P₁, _, hpoly P₂, hU _ h2, ?_⟩
    rw [← htC ⟨f, hf⟩, ← Subalgebra.coe_mul, he]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords
