import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BlowupChartRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallLemma
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.mem_range_of_mem_adjoin_range {T : Type u} [CommRing T] (θ : T →+* L)
    (hk : ∀ c : k, ∃ x, θ x = algebraMap k L c) {y : L} (hy : y ∈ Algebra.adjoin k (Set.range θ)) :
    ∃ x, θ x = y := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap c => exact hk c
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.exists_adjoin_ringHom_mul_pow_eq (Vp : PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    {T : Type u} [CommRing T] (θ : T →+* L)
    (ι0 : T →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}))
    (hk : ∀ c : k, ∃ x, θ x = algebraMap k L c)
    (hker : ∀ x, θ x = 0 → ι0 x = 0)
    (hICl : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k (Algebra.adjoin k (Set.range θ)))
    (hfrac : ∀ x : L, ∃ a b, θ b ≠ 0 ∧ x = θ a / θ b)
    {r : ℕ} (s0 : T) (num : Fin r → T) (gen : Fin r → L) (a0 : O)
    (hπ : Vp.v π₀ < 1) (ha0 : a0 ≠ 0) (hs0 : θ s0 ≠ 0)
    (hnum : ∀ i, gen i * θ s0 = θ (num i))
    (hn0 : ∀ ε ψ g, IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = ι0 s0 →
      untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ g) = Vp.v a0)
    (hni : ∀ i ε ψ g, IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = ι0 (num i) →
      untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ g) ≤ Vp.v a0) :
    ∃ κ : ↥(Algebra.adjoin k (Set.range gen)) →+*
        (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}),
      ∀ (y : Algebra.adjoin k (Set.range gen)) (a : T) (d : ℕ), (y : L) * θ s0 ^ d = θ a →
        κ y * ι0 s0 ^ d = ι0 a := by
  set rangeAdjoin := Algebra.adjoin k (Set.range θ) with hA0
  have memA0 : ∀ x, θ x ∈ rangeAdjoin := fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have : IsFractionRing rangeAdjoin L := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨a, b, -, rfl⟩ := hfrac z
    exact ⟨⟨θ a, memA0 a⟩, ⟨θ b, memA0 b⟩, rfl⟩)
  have : IsIntegrallyClosed rangeAdjoin :=
    (isIntegrallyClosed_iff L).mpr (fun {x} hx => ⟨⟨x, hICl x hx⟩, rfl⟩)
  let φ : T →+* rangeAdjoin := θ.codRestrict rangeAdjoin memA0
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := mem_range_of_mem_adjoin_range θ hk hy
    exact ⟨x, rfl⟩
  have hφv : ∀ x, ((φ x : rangeAdjoin) : L) = θ x := fun x => rfl
  let ιb : rangeAdjoin →+* _ := φ.liftOfSurjective hφ ⟨ι0, fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    exact hker x (by rw [← hφv, hx]; rfl)⟩
  have hιb : ∀ x, ιb (φ x) = ι0 x := fun x =>
    φ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hφ) _ x
  let f : Fin (r + 1) → rangeAdjoin := Fin.cons (φ s0) (fun i => φ (num i))
  have hf0 : f 0 ≠ 0 := by
    intro h0
    apply hs0
    rw [← hφv]
    exact congrArg Subtype.val h0
  obtain ⟨κ', hκ'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.normalizedBlowupChartLiftsToQuotient Vp n rangeAdjoin π₀ h ιb r f a0 hπ ha0 hf0 (by
    intro ε ψ g hψ hg
    have h0 : untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ (g 0)) = Vp.v a0 := hn0 ε ψ (g 0) hψ (by
      rw [hg 0]; exact hιb s0)
    refine ⟨h0, fun i => ?_⟩
    refine Fin.cases (le_of_eq h0) (fun j => ?_) i
    exact hni j ε ψ (g j.succ) hψ (by rw [hg j.succ]; exact hιb (num j)))
  let e : FractionRing rangeAdjoin ≃ₐ[rangeAdjoin] L := FractionRing.algEquiv rangeAdjoin L
  let Bsub := Algebra.adjoin rangeAdjoin (Set.range fun i => algebraMap rangeAdjoin (FractionRing rangeAdjoin) (f i) /
    algebraMap rangeAdjoin (FractionRing rangeAdjoin) (f 0))
  let IC := integralClosure Bsub (FractionRing rangeAdjoin)
  have he : ∀ x, e.symm (θ x) = algebraMap rangeAdjoin (FractionRing rangeAdjoin) (φ x) := by
    intro x
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
    rfl
  have hB : ∀ y ∈ Algebra.adjoin k (Set.range gen), e.symm y ∈ Bsub := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have : e.symm (gen i) = algebraMap rangeAdjoin (FractionRing rangeAdjoin) (f i.succ) /
          algebraMap rangeAdjoin (FractionRing rangeAdjoin) (f 0) := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply, map_div₀, AlgEquiv.commutes, AlgEquiv.commutes]
        show gen i = θ (num i) / θ s0
        rw [eq_div_iff hs0, hnum]
      rw [this]
      exact Algebra.subset_adjoin ⟨i.succ, rfl⟩
    | algebraMap c =>
      obtain ⟨x, hx⟩ := hk c
      rw [← hx, he]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  have hBI : ∀ z ∈ Bsub, z ∈ IC := fun z hz => isIntegral_algebraMap (x := (⟨z, hz⟩ : Bsub))
  let g0 : ↥(Algebra.adjoin k (Set.range gen)) →+* FractionRing rangeAdjoin :=
    (e.symm : L →+* FractionRing rangeAdjoin).comp (Algebra.adjoin k (Set.range gen)).val.toRingHom
  let κ := κ'.comp (g0.codRestrict IC (fun y => hBI _ (hB y.1 y.2)))
  refine ⟨κ, fun y a d hy => ?_⟩
  have hmem : ∀ x, algebraMap rangeAdjoin (FractionRing rangeAdjoin) (φ x) ∈ IC := fun x =>
    hBI _ (Subalgebra.algebraMap_mem _ _)
  have hκ0 : ∀ x, κ' ⟨_, hmem x⟩ = ι0 x := fun x => (hκ' (φ x) (hmem x)).trans (hιb x)
  have key : g0.codRestrict IC (fun y => hBI _ (hB y.1 y.2)) y * ⟨_, hmem s0⟩ ^ d =
      ⟨_, hmem a⟩ := by
    apply Subtype.ext
    have := congrArg e.symm hy
    rw [map_mul, map_pow, he, he] at this
    exact this
  have h2 := congrArg κ' key
  rw [hκ0 a, map_mul, map_pow, hκ0 s0] at h2
  exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient
