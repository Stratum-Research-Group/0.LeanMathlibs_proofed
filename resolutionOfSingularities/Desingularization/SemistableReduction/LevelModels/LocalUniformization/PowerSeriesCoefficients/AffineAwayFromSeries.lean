import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CongruentToOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (p : LocalPresentation vk K)

theorem exists_constantCoeff_eq_one_expansion_sub_C_mem (B : Subalgebra vk.integer (MvPowerSeries (Fin p.N) K)) {P A₀ : Subalgebra vk.integer K}
    (hPA : P ≤ A₀) (hFU : (Subalgebra.inclusion hPA).toRingHom.FormallyUnramified)
    (hFT : (Subalgebra.inclusion hPA).toRingHom.FiniteType)
    (hC : ∀ a ∈ A₀, C a ∈ B) (hτ : ∀ a ∈ A₀, p.τ a ∈ B) (hCT : C p.T ∈ B)
    (hdiff : ∀ f ∈ P, ∃ g ∈ B, p.τ f - C f = C p.T * g) :
    ∃ h : B, constantCoeff (h : MvPowerSeries (Fin p.N) K) = 1 ∧ ∀ q : Ideal B, q.IsPrime → h ∉ q →
      (∀ b : B, (b : MvPowerSeries (Fin p.N) K) = C p.T → b ∈ q) →
      ∀ a (ha : a ∈ A₀), (⟨p.τ a, hτ a ha⟩ : B) - ⟨C a, hC a ha⟩ ∈ q := by
  let cB : A₀ →+* B := ((C : K →+* MvPowerSeries (Fin p.N) K).comp A₀.val.toRingHom).codRestrict B
    (fun a => hC a a.2)
  let τB : A₀ →+* B := (p.τ.toRingHom.comp A₀.val.toRingHom).codRestrict B (fun a => hτ a a.2)
  have hcB : ∀ a, (cB a : MvPowerSeries (Fin p.N) K) = C (a : K) := fun a => rfl
  have hτB : ∀ a, (τB a : MvPowerSeries (Fin p.N) K) = p.τ (a : K) := fun a => rfl
  obtain ⟨S', hS1, hS2⟩ := exists_sum_mul_eq_one_of_formallyUnramified _ hFU hFT
  refine ⟨∑ x ∈ S', cB x.1 * τB x.2, ?_, ?_⟩
  · have e : ((∑ x ∈ S', cB x.1 * τB x.2 : B) : MvPowerSeries (Fin p.N) K) =
        ∑ x ∈ S', C (x.1 : K) * p.τ x.2 := by
      push_cast; simp only [hcB, hτB]
    rw [e, map_sum]
    simp only [map_mul, constantCoeff_C, p.id0]
    have := congrArg (fun a : A₀ => (a : K)) hS1
    push_cast at this
    exact this
  · intro q hq hh hT a ha
    haveI := hq
    have key := hS2 (D := B ⧸ q) ((Ideal.Quotient.mk q).comp cB) ((Ideal.Quotient.mk q).comp τB) ?_ ?_
    · have h1 := RingHom.congr_fun key ⟨a, ha⟩
      simp only [RingHom.comp_apply] at h1
      rw [Ideal.Quotient.eq] at h1
      have e : (⟨p.τ a, hτ a ha⟩ : B) - ⟨C a, hC a ha⟩ = -(cB ⟨a, ha⟩ - τB ⟨a, ha⟩) := by
        apply Subtype.ext
        push_cast
        simp only [hcB, hτB]
        ring
      rw [e]; exact q.neg_mem h1
    · intro p'
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq]
      obtain ⟨g, hg, e⟩ := hdiff p' p'.2
      have e' : cB ((Subalgebra.inclusion hPA).toRingHom p') - τB ((Subalgebra.inclusion hPA).toRingHom p')
          = ⟨C p.T, hCT⟩ * ⟨-g, B.neg_mem hg⟩ := by
        apply Subtype.ext
        push_cast
        simp only [hcB, hτB]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion]
        linear_combination -e
      rw [e']
      exact q.mul_mem_right _ (hT _ rfl)
    · simp only [RingHom.comp_apply, ← map_mul, ← (Ideal.Quotient.mk q).map_finsetSum]
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
      exact hh

theorem mem_closure_of_val_mem_map {σ : Type} {B : Subalgebra vk.integer (MvPowerSeries σ K)} (Gs : Set B) (y : B)
    (h : (y : MvPowerSeries σ K) ∈ (Subring.closure Gs).map (B.val : B →+* MvPowerSeries σ K)) :
    y ∈ Subring.closure Gs := by
  obtain ⟨z, hz, e⟩ := Subring.mem_map.mp h
  have : z = y := Subtype.ext e
  exact this ▸ hz

theorem val_mem_map_closure_of_mem {σ : Type} {B : Subalgebra vk.integer (MvPowerSeries σ K)} {Gs : Set B} {y : B} (h : y ∈ Gs) :
    (y : MvPowerSeries σ K) ∈ (Subring.closure Gs).map (B.val : B →+* MvPowerSeries σ K) :=
  Subring.mem_map.mpr ⟨y, Subring.subset_closure h, rfl⟩

theorem isAffineAwayFromSeries_of_gens {σ : Type} (T : K) (A : Subalgebra vk.integer K) (G : Set (MvPowerSeries σ K))
    (u : MvPolynomial σ A →+* Algebra.adjoin vk.integer G)
    (halg : ∀ c : vk.integer, ∃ n, u n = algebraMap vk.integer _ c)
    (h : Algebra.adjoin vk.integer G) (hh1 : constantCoeff (h : MvPowerSeries σ K) = 1)
    (hG : ∀ q : Ideal (Algebra.adjoin vk.integer G), q.IsPrime → h ∉ q →
      (∀ b : Algebra.adjoin vk.integer G, (b : MvPowerSeries σ K) = C T → b ∈ q) →
      ∀ g (hg : g ∈ G), ∃ n, (⟨g, Algebra.subset_adjoin hg⟩ : Algebra.adjoin vk.integer G) - u n ∈ q) :
    IsAffineAwayFromSeries T A (Algebra.adjoin vk.integer G) u := by
  refine ⟨h, hh1, fun q hq hhq hTq b => ?_⟩
  let Q : Subring (Algebra.adjoin vk.integer G) :=
    ((Ideal.Quotient.mk q).comp u).range.comap (Ideal.Quotient.mk q)
  have hQ : ∀ y, y ∈ Q ↔ ∃ n, y - u n ∈ q := by
    intro y
    show (∃ n, (Ideal.Quotient.mk q) (u n) = Ideal.Quotient.mk q y) ↔ _
    simp only [Ideal.Quotient.eq]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [← neg_sub]; exact q.neg_mem hn⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [← neg_sub]; exact q.neg_mem hn⟩
  have hall := forall_mem_of_algebraMap_mem_of_gen_mem G Q (fun c => by
      obtain ⟨n, hn⟩ := halg c
      exact (hQ _).mpr ⟨n, by rw [hn, sub_self]; exact q.zero_mem⟩)
    (fun g hg => (hQ _).mpr (hG q hq hhq hTq g hg))
  obtain ⟨n, hn⟩ := (hQ b).mp (hall b)
  refine ⟨n, 1, ?_, ?_⟩
  · rw [map_one]; exact (Ideal.ne_top_iff_one q).mp hq.ne_top
  · rw [map_one, one_mul]; exact hn

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
