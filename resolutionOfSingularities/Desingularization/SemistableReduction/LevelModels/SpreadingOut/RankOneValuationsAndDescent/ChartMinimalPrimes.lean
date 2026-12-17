import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UniformizerPowerMultiples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RankOneValuationDefs
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
noncomputable section
namespace Desingularization.SemistableReduction.LevelSubrings.MinimalPrimes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers
universe u

theorem minimalPrimes_finite_of_isLocalization_away {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] (ϖ : R) [IsLocalization.Away ϖ B]
    [IsNoetherianRing B] (M : Ideal R) [IsNoetherianRing (R ⧸ M)]
    (hM : ∀ P : Ideal R, P.IsPrime → ϖ ∈ P → M ≤ P) (I : Ideal R) : I.minimalPrimes.Finite := by
  have h1 : (Ideal.comap (algebraMap R B) '' (I.map (algebraMap R B)).minimalPrimes).Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing B _).image _
  have h2 : (I ⊔ M).minimalPrimes.Finite := by
    have : I ⊔ M = ((I ⊔ M).map (Ideal.Quotient.mk M)).comap (Ideal.Quotient.mk M) :=
      (Ideal.comap_map_mk le_sup_right).symm
    rw [this, Ideal.comap_minimalPrimes_eq_of_surjective Ideal.Quotient.mk_surjective]
    exact (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).image _
  refine (h1.union h2).subset fun P hP => ?_
  have hPp : P.IsPrime := hP.1.1
  by_cases hϖ : ϖ ∈ P
  · right
    refine ⟨⟨hPp, sup_le hP.1.2 (hM P hPp hϖ)⟩, fun Q hQ hQP => hP.2 ⟨hQ.1, le_sup_left.trans hQ.2⟩ hQP⟩
  · left
    have hd : Disjoint (Submonoid.powers ϖ : Set R) (P : Set R) := by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ h
      exact hϖ (hPp.mem_of_pow_mem n h)
    have hc : (P.map (algebraMap R B)).comap (algebraMap R B) = P :=
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers ϖ) B hPp hd
    refine ⟨P.map (algebraMap R B), ?_, hc⟩
    rw [IsLocalization.minimalPrimes_map (Submonoid.powers ϖ) B I]
    show (P.map (algebraMap R B)).comap (algebraMap R B) ∈ I.minimalPrimes
    rw [hc]; exact hP

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def uniformizer (A : Subalgebra vk.integer K) : A := ⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), algebraMap_uniformizer_mem A⟩

def maximalIdealMap (A : Subalgebra vk.integer K) : Ideal A := Ideal.map (algebraMap vk.integer A) (valuationLtOneIdeal (vk := vk))

theorem maximalIdealMap_le_of_uniformizer_mem (A : Subalgebra vk.integer K) (p : Ideal A) (hp : p.IsPrime) (hϖ : uniformizer A ∈ p) : maximalIdealMap A ≤ p := by
  have h0 : 0 < vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)))
  rw [maximalIdealMap, Ideal.map_le_iff_le_comap]
  intro c hc
  change vk (c : k) < 1 at hc
  rw [Ideal.mem_comap]
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one h0 hc
  have hy : (c : k) ^ n / Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ∈ vk.integer := by
    rw [Valuation.mem_integer_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hn.le h0.le
  have hcn : algebraMap vk.integer A c ^ n = uniformizer A * algebraMap vk.integer A ⟨_, hy⟩ := by
    apply Subtype.ext
    show (algebraMap vk.integer K c) ^ n = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * algebraMap vk.integer K ⟨_, hy⟩
    rw [algebraMap_integer_apply, algebraMap_integer_apply, ← map_pow, ← map_mul]; congr 1
    field_simp [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)]
  exact hp.mem_of_pow_mem n (hcn ▸ p.mul_mem_right _ hϖ)

theorem isNoetherianRing_quotient_maximalIdealMap {A : Subalgebra vk.integer K} (hA : A.FG) : IsNoetherianRing (A ⧸ maximalIdealMap A) := by
  classical
  obtain ⟨s, hsA⟩ := hA
  have hs : ∀ x ∈ (s : Set K), x ∈ A := fun x hx => hsA ▸ Algebra.subset_adjoin hx
  let I : Ideal A := maximalIdealMap A
  let φ : (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) →+* A ⧸ I :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp (algebraMap vk.integer A))
      (fun c hc => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hc))
  let _ : Algebra (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) (A ⧸ I) := φ.toAlgebra
  let S : Finset (A ⧸ I) := s.attach.image (fun x => Ideal.Quotient.mk I ⟨x.1, hs x.1 x.2⟩)
  have hgen : ∀ x (hx : x ∈ Algebra.adjoin vk.integer (s : Set K)),
      Ideal.Quotient.mk I ⟨x, hsA ▸ hx⟩ ∈ Algebra.adjoin (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) (S : Set (A ⧸ I)) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
    | algebraMap c =>
      have : Ideal.Quotient.mk I ⟨algebraMap vk.integer K c, hsA ▸ Subalgebra.algebraMap_mem _ c⟩ =
          algebraMap (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) (A ⧸ I) (Ideal.Quotient.mk _ c) := by
        show _ = φ (Ideal.Quotient.mk _ c)
        rw [Ideal.Quotient.lift_mk]; rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    | add x y hx' hy' hx hy =>
      have : Ideal.Quotient.mk I ⟨x + y, hsA ▸ add_mem hx' hy'⟩ =
          Ideal.Quotient.mk I ⟨x, hsA ▸ hx'⟩ + Ideal.Quotient.mk I ⟨y, hsA ▸ hy'⟩ := by rw [← (Ideal.Quotient.mk I).map_add]; rfl
      rw [this]; exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have : Ideal.Quotient.mk I ⟨x * y, hsA ▸ mul_mem hx' hy'⟩ =
          Ideal.Quotient.mk I ⟨x, hsA ▸ hx'⟩ * Ideal.Quotient.mk I ⟨y, hsA ▸ hy'⟩ := by rw [← map_mul]; rfl
      rw [this]; exact mul_mem hx hy
  have hft : Algebra.FiniteType (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) (A ⧸ I) := by
    refine ⟨⟨S, eq_top_iff.2 fun y _ => ?_⟩⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : (a : K) ∈ Algebra.adjoin vk.integer (s : Set K) := hsA.symm ▸ a.2
    exact hgen a ha
  have hκ : IsNoetherianRing (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) := by
    letI := Ideal.Quotient.field (valuationLtOneIdeal (vk := vk)); infer_instance
  exact Algebra.FiniteType.isNoetherianRing (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) _

theorem minimalPrimes_finite_of_fg {A : Subalgebra vk.integer K} (hA : A.FG) (I : Ideal A) : I.minimalPrimes.Finite := by
  classical
  have hN := isNoetherianRing_quotient_maximalIdealMap hA
  obtain ⟨s, hsA⟩ := hA
  have hs : (s : Set K) ⊆ A := fun x hx => hsA ▸ Algebra.subset_adjoin hx
  obtain ⟨B, hB⟩ : ∃ B : Subalgebra k K, B = Algebra.adjoin k (s : Set K) := ⟨_, rfl⟩
  have hAB : ∀ x ∈ A, x ∈ B := by
    intro x hx
    rw [← hsA] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact hB ▸ Algebra.subset_adjoin hy
    | algebraMap c => exact B.algebraMap_mem (c : k)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  have : IsNoetherianRing B := isNoetherianRing_of_fg ⟨s, hB.symm⟩
  let ι : A →+* B :=
    { toFun := fun a => ⟨a, hAB a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra A B := ι.toAlgebra
  have hι : ∀ a : A, ((algebraMap A B a : B) : K) = a := fun _ => rfl
  have hne : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ≠ 0 := by
    simpa using Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)
  have hloc : IsLocalization.Away (uniformizer A) B := by
    refine ⟨⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, n, rfl⟩
      rw [map_pow]
      refine IsUnit.pow n (IsUnit.of_mul_eq_one (⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹, B.algebraMap_mem _⟩ : B) ?_)
      apply Subtype.ext
      show algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)), map_one]
    · intro z
      obtain ⟨N, hN⟩ := exists_uniformizer_pow_mul_mem_of_mem_adjoin (vk := vk) hs (by rw [← hB]; exact z.2)
      refine ⟨(⟨_, hN⟩, ⟨uniformizer A ^ N, N, rfl⟩), ?_⟩
      apply Subtype.ext
      show (z : K) * (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) ^ N = _
      rw [mul_comm]; rfl
    · intro x y hxy
      refine ⟨1, ?_⟩
      have : (x : K) = y := congrArg (fun b : B => (b : K)) hxy
      rw [Subtype.ext this]
  exact minimalPrimes_finite_of_isLocalization_away (B := B) (uniformizer A) (maximalIdealMap A) (maximalIdealMap_le_of_uniformizer_mem A) I

end Desingularization.SemistableReduction.LevelSubrings.MinimalPrimes

namespace Desingularization.SemistableReduction.LevelSubrings
universe u
theorem chartMinimalPrimesSpanFinite_of_discretelyValuedBaseSubfield {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartMinimalPrimesSpanFinite.{u} vk :=
  fun hA f => MinimalPrimes.minimalPrimes_finite_of_fg hA.1 _
theorem chartMinimalPrimesSpanFinite_valuation {kk : Type u} [Field kk] (g : ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartMinimalPrimesSpanFinite.{u} g.vE := chartMinimalPrimesSpanFinite_of_discretelyValuedBaseSubfield g.vE
end Desingularization.SemistableReduction.LevelSubrings
