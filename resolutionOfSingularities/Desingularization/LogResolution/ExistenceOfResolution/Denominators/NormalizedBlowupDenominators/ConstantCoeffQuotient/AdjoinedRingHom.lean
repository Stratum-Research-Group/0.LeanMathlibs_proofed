import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallLemma
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.AdjoinedRingHom
section

open NNReal

universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.mem_range_of_mem_adjoin_range {T : Type u} [CommRing T] (θ : T →+* L)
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
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.exists_adjoin_ringHom_mul_pow_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    {T : Type u} [CommRing T] (θ : T →+* L)
    (ι0 : T →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}))
    (hk : ∀ c : k, ∃ x, θ x = algebraMap k L c)
    (hker : ∀ x, θ x = 0 → ι0 x = 0)
    (hICl : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k (Algebra.adjoin k (Set.range θ)))
    (hfrac : ∀ x : L, ∃ a b, θ b ≠ 0 ∧ x = θ a / θ b)
    {r : ℕ} (s0 : T) (num : Fin r → T) (gen : Fin r → L) (a0 : O)
    (hπ : Vp.v π₀ < 1) (ha0 : a0 ≠ 0) (hs0 : θ s0 ≠ 0)
    (hnum : ∀ i, gen i * θ s0 = θ (num i))
    (hn0 : ∀ ε ψ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = ι0 s0 →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g) = Vp.v a0)
    (hni : ∀ i ε ψ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = ι0 (num i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g) ≤ Vp.v a0) :
    ∃ κ : ↥(Algebra.adjoin k (Set.range gen)) →+*
        (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}),
      ∀ (y : Algebra.adjoin k (Set.range gen)) (a : T) (d : ℕ), (y : L) * θ s0 ^ d = θ a →
        κ y * ι0 s0 ^ d = ι0 a := by
  set A0 := Algebra.adjoin k (Set.range θ) with hA0
  have memA0 : ∀ x, θ x ∈ A0 := fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have : IsFractionRing A0 L := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨a, b, -, rfl⟩ := hfrac z
    exact ⟨⟨θ a, memA0 a⟩, ⟨θ b, memA0 b⟩, rfl⟩)
  have : IsIntegrallyClosed A0 :=
    (isIntegrallyClosed_iff L).mpr (fun {x} hx => ⟨⟨x, hICl x hx⟩, rfl⟩)
  let φ : T →+* A0 := θ.codRestrict A0 memA0
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.mem_range_of_mem_adjoin_range θ hk hy
    exact ⟨x, rfl⟩
  have hφv : ∀ x, ((φ x : A0) : L) = θ x := fun x => rfl
  let ιb : A0 →+* _ := φ.liftOfSurjective hφ ⟨ι0, fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    exact hker x (by rw [← hφv, hx]; rfl)⟩
  have hιb : ∀ x, ιb (φ x) = ι0 x := fun x =>
    φ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hφ) _ x
  let f : Fin (r + 1) → A0 := Fin.cons (φ s0) (fun i => φ (num i))
  have hf0 : f 0 ≠ 0 := by
    intro h0
    apply hs0
    rw [← hφv]
    exact congrArg Subtype.val h0
  obtain ⟨κ', hκ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.integralClosureLiftsToQuotient Vp n A0 π₀ h ιb r f a0 hπ ha0 hf0 (by
    intro ε ψ g hψ hg
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ (g 0)) = Vp.v a0 := hn0 ε ψ (g 0) hψ (by
      rw [hg 0]; exact hιb s0)
    refine ⟨h0, fun i => ?_⟩
    refine Fin.cases (le_of_eq h0) (fun j => ?_) i
    exact hni j ε ψ (g j.succ) hψ (by rw [hg j.succ]; exact hιb (num j)))
  let e : FractionRing A0 ≃ₐ[A0] L := FractionRing.algEquiv A0 L
  let Bsub := Algebra.adjoin A0 (Set.range fun i => algebraMap A0 (FractionRing A0) (f i) /
    algebraMap A0 (FractionRing A0) (f 0))
  let IC := integralClosure Bsub (FractionRing A0)
  have he : ∀ x, e.symm (θ x) = algebraMap A0 (FractionRing A0) (φ x) := by
    intro x
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
    rfl
  have hB : ∀ y ∈ Algebra.adjoin k (Set.range gen), e.symm y ∈ Bsub := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have : e.symm (gen i) = algebraMap A0 (FractionRing A0) (f i.succ) /
          algebraMap A0 (FractionRing A0) (f 0) := by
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
  let g0 : ↥(Algebra.adjoin k (Set.range gen)) →+* FractionRing A0 :=
    (e.symm : L →+* FractionRing A0).comp (Algebra.adjoin k (Set.range gen)).val.toRingHom
  let κ := κ'.comp (g0.codRestrict IC (fun y => hBI _ (hB y.1 y.2)))
  refine ⟨κ, fun y a d hy => ?_⟩
  have hmem : ∀ x, algebraMap A0 (FractionRing A0) (φ x) ∈ IC := fun x =>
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

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ConstantCoeffQuotient.AdjoinedRingHom
