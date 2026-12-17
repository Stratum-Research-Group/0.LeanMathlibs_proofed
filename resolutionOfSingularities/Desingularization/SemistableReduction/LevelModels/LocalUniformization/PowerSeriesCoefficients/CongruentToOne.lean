import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.OnePlusMulXInverse
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {σ : Type} (B : Subalgebra vk.integer (MvPowerSeries σ K)) (T : K)

def IsCongrOneModT (y : MvPowerSeries σ K) : Prop := y ∈ B ∧ ∃ g ∈ B, y - 1 = C T * g

theorem isCongrOneModT_one : IsCongrOneModT B T 1 := ⟨B.one_mem, 0, B.zero_mem, by simp⟩

theorem isCongrOneModT_mul {y z : MvPowerSeries σ K} (hy : IsCongrOneModT B T y) (hz : IsCongrOneModT B T z) : IsCongrOneModT B T (y * z) := by
  obtain ⟨hyB, g, hg, e⟩ := hy
  obtain ⟨hzB, g', hg', e'⟩ := hz
  exact ⟨B.mul_mem hyB hzB, y * g' + g, B.add_mem (B.mul_mem hyB hg') hg,
    by linear_combination y * e' + e⟩

theorem isCongrOneModT_pow {y : MvPowerSeries σ K} (hy : IsCongrOneModT B T y) (m : ℕ) : IsCongrOneModT B T (y ^ m) := by
  induction m with
  | zero => simpa using isCongrOneModT_one B T
  | succ m ih => rw [pow_succ]; exact isCongrOneModT_mul B T ih hy

theorem isCongrOneModT_onePlusMulXZpow (hX : ∀ i, X i ∈ B) (hw : ∀ i, invOnePlusMulX T i ∈ B) (hCT : C T ∈ B) (i : σ) (n : ℤ) :
    IsCongrOneModT B T (onePlusMulXZpow T i n) := by
  unfold onePlusMulXZpow
  split_ifs
  · exact isCongrOneModT_pow B T ⟨B.add_mem B.one_mem (B.mul_mem hCT (hX i)), X i, hX i, by ring⟩ _
  · exact isCongrOneModT_pow B T ⟨hw i, _, B.neg_mem (B.mul_mem (hX i) (hw i)), invOnePlusMulX_sub_one T i⟩ _

theorem isCongrOneModT_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ K) (h : ∀ i ∈ s, IsCongrOneModT B T (f i)) :
    IsCongrOneModT B T (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsCongrOneModT B T) (fun _ _ => isCongrOneModT_mul B T) (isCongrOneModT_one B T) h

end

variable (p : LocalPresentation vk K)

def IsMonomialGeneratingSet (x : Fin p.N → K) (S : Set K) : Prop :=
  ∀ f ∈ S, (∃ i, p.ε i = false ∧ f = x i) ∨
    ∃ (c : k) (a : Fin p.N → ℤ), c ≠ 0 ∧ (∀ i, p.ε i = false → a i = 0) ∧ f = algebraMap k K c * ∏ i, x i ^ a i

theorem expansion_algebraMap_mul_prod_zpow (x : Fin p.N → K) (hT : IsTranslationBy p.τ x p.ε X p.T) (hx : ∀ i, p.ε i = true → x i ≠ 0) (c : k)
    (a : Fin p.N → ℤ) (ha : ∀ i, p.ε i = false → a i = 0) :
    p.τ (algebraMap k K c * ∏ i, x i ^ a i) = C (algebraMap k K c * ∏ i, x i ^ a i) * ∏ i, onePlusMulXZpow p.T i (a i) := by
  have h1 : p.τ (algebraMap k K c) = C (algebraMap k K c) := by rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  rw [map_mul p.τ, h1, expansion_prod_zpow p x hT hx a ha, map_mul (C : K →+* MvPowerSeries (Fin p.N) K), mul_assoc]

theorem exists_expansion_sub_C_eq_C_radius_mul (B : Subalgebra vk.integer (MvPowerSeries (Fin p.N) K)) {P A₀ : Subalgebra vk.integer K} (hPA : P ≤ A₀)
    (hC : ∀ a ∈ A₀, C a ∈ B) (hτ : ∀ a ∈ A₀, p.τ a ∈ B) (hX : ∀ i, X i ∈ B)
    (hw : ∀ i, invOnePlusMulX p.T i ∈ B) (hCT : C p.T ∈ B) (x : Fin p.N → K) (hT : IsTranslationBy p.τ x p.ε X p.T)
    (hx : ∀ i, p.ε i = true → x i ≠ 0) (S : Set K) (hPS : P = Algebra.adjoin vk.integer S) (hS : IsMonomialGeneratingSet p x S) :
    ∀ f ∈ P, ∃ g ∈ B, p.τ f - C f = C p.T * g := by
  intro f hf
  have hA0 : ∀ f ∈ Algebra.adjoin vk.integer S, f ∈ A₀ := fun f hf => hPA (hPS ▸ hf)
  rw [hPS] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    have hf0 := hA0 f (Algebra.subset_adjoin hf)
    rcases hS f hf with ⟨i, hi, rfl⟩ | ⟨c, a, -, ha, rfl⟩
    · refine ⟨X i, hX i, ?_⟩
      simp only [hT i, hi, Bool.false_eq_true, ↓reduceIte]; ring
    · obtain ⟨_, g, hg, e⟩ := isCongrOneModT_prod B p.T Finset.univ (fun i => onePlusMulXZpow p.T i (a i))
        (fun i _ => isCongrOneModT_onePlusMulXZpow B p.T hX hw hCT i (a i))
      refine ⟨C (algebraMap k K c * ∏ i, x i ^ a i) * g, B.mul_mem (hC _ hf0) hg, ?_⟩
      rw [expansion_algebraMap_mul_prod_zpow p x hT hx c a ha]
      linear_combination C (algebraMap k K c * ∏ i, x i ^ a i) * e
  | algebraMap c =>
    refine ⟨0, B.zero_mem, ?_⟩
    rw [IsScalarTower.algebraMap_apply (↥vk.integer) k, AlgHom.commutes, MvPowerSeries.algebraMap_apply]; simp
  | add f g _ _ hf hg =>
    obtain ⟨g₁, hg₁, e₁⟩ := hf
    obtain ⟨g₂, hg₂, e₂⟩ := hg
    exact ⟨g₁ + g₂, B.add_mem hg₁ hg₂, by rw [map_add, map_add]; linear_combination e₁ + e₂⟩
  | mul f g hf' hg' hf hg =>
    obtain ⟨g₁, hg₁, e₁⟩ := hf
    obtain ⟨g₂, hg₂, e₂⟩ := hg
    refine ⟨p.τ f * g₂ + C g * g₁, B.add_mem (B.mul_mem (hτ f (hA0 f hf')) hg₂)
      (B.mul_mem (hC g (hA0 g hg')) hg₁), ?_⟩
    rw [map_mul, map_mul]; linear_combination p.τ f * e₂ + C g * e₁

theorem onePlusMulXZpow_mem (Q : Subring (MvPowerSeries (Fin p.N) K)) (hCT : C p.T ∈ Q) (hX : ∀ i, X i ∈ Q)
    (hw : ∀ i, invOnePlusMulX p.T i ∈ Q) (i : Fin p.N) (n : ℤ) : onePlusMulXZpow p.T i n ∈ Q := by
  unfold onePlusMulXZpow
  split_ifs
  · exact Q.pow_mem (Q.add_mem Q.one_mem (Q.mul_mem hCT (hX i))) _
  · exact Q.pow_mem (hw i) _

theorem expansion_mem_of_forall_C_mem (Q : Subring (MvPowerSeries (Fin p.N) K)) {P A : Subalgebra vk.integer K} (hPA : P ≤ A)
    (hT0 : p.T ∈ A) (hC : ∀ a ∈ A, C a ∈ Q) (hX : ∀ i, X i ∈ Q) (hw : ∀ i, invOnePlusMulX p.T i ∈ Q)
    (halg : ∀ c : vk.integer, algebraMap vk.integer (MvPowerSeries (Fin p.N) K) c ∈ Q)
    (x : Fin p.N → K) (hT : IsTranslationBy p.τ x p.ε X p.T)
    (hx : ∀ i, p.ε i = true → x i ≠ 0) (S : Set K) (hPS : P = Algebra.adjoin vk.integer S) (hS : IsMonomialGeneratingSet p x S) :
    ∀ f ∈ P, p.τ f ∈ Q := by
  intro f hf
  have hA : ∀ f ∈ S, f ∈ A := fun f hf => hPA (hPS ▸ Algebra.subset_adjoin hf)
  rw [hPS] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    have hfA := hA f hf
    rcases hS f hf with ⟨i, hi, rfl⟩ | ⟨c, a, -, ha, rfl⟩
    · simp only [hT i, hi, Bool.false_eq_true, ↓reduceIte]
      exact Q.add_mem (hC _ hfA) (Q.mul_mem (hC _ hT0) (hX i))
    · rw [expansion_algebraMap_mul_prod_zpow p x hT hx c a ha]
      exact Q.mul_mem (hC _ hfA) (Q.prod_mem fun i _ => onePlusMulXZpow_mem p Q (hC _ hT0) hX hw i (a i))
  | algebraMap c =>
    rw [IsScalarTower.algebraMap_apply (↥vk.integer) k, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]; exact halg c
  | add f g _ _ hf hg => rw [map_add]; exact Q.add_mem hf hg
  | mul f g _ _ hf hg => rw [map_mul]; exact Q.mul_mem hf hg

theorem C_mem_of_forall_expansion_mem (Q : Subring (MvPowerSeries (Fin p.N) K)) {P A : Subalgebra vk.integer K} (hPA : P ≤ A)
    (hT0 : p.T ∈ A) (hτ : ∀ a ∈ A, p.τ a ∈ Q) (hX : ∀ i, X i ∈ Q) (hw : ∀ i, invOnePlusMulX p.T i ∈ Q)
    (halg : ∀ c : vk.integer, algebraMap vk.integer (MvPowerSeries (Fin p.N) K) c ∈ Q)
    (x : Fin p.N → K) (hT : IsTranslationBy p.τ x p.ε X p.T)
    (hx : ∀ i, p.ε i = true → x i ≠ 0) (S : Set K) (hPS : P = Algebra.adjoin vk.integer S) (hS : IsMonomialGeneratingSet p x S) :
    ∀ f ∈ P, (C f : MvPowerSeries (Fin p.N) K) ∈ Q := by
  intro f hf
  have hA : ∀ f ∈ S, f ∈ A := fun f hf => hPA (hPS ▸ Algebra.subset_adjoin hf)
  have hCT : C p.T ∈ Q := by rw [← p.expansion_radius]; exact hτ _ hT0
  rw [hPS] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    have hfA := hA f hf
    rcases hS f hf with ⟨i, hi, rfl⟩ | ⟨c, a, -, ha, rfl⟩
    · have e : C (x i) = p.τ (x i) - C p.T * X i := by
        simp only [hT i, hi, Bool.false_eq_true, ↓reduceIte]; ring
      rw [e]; exact Q.sub_mem (hτ _ hfA) (Q.mul_mem hCT (hX i))
    · have e : C (algebraMap k K c * ∏ i, x i ^ a i) = p.τ (algebraMap k K c * ∏ i, x i ^ a i) * ∏ i, onePlusMulXZpow p.T i (-a i) := by
        rw [expansion_algebraMap_mul_prod_zpow p x hT hx c a ha, mul_assoc, ← Finset.prod_mul_distrib]
        simp [onePlusMulXZpow_mul_neg]
      rw [e]
      exact Q.mul_mem (hτ _ hfA) (Q.prod_mem fun i _ => onePlusMulXZpow_mem p Q hCT hX hw i (-a i))
  | algebraMap c => rw [← MvPowerSeries.algebraMap_apply]; exact halg c
  | add f g _ _ hf hg => rw [map_add]; exact Q.add_mem hf hg
  | mul f g _ _ hf hg => rw [map_mul]; exact Q.mul_mem hf hg

theorem forall_mem_of_algebraMap_mem_of_gen_mem {σ : Type} (G : Set (MvPowerSeries σ K)) (Q : Subring (Algebra.adjoin vk.integer G))
    (halg : ∀ c : vk.integer, algebraMap vk.integer (Algebra.adjoin vk.integer G) c ∈ Q)
    (hG : ∀ g (hg : g ∈ G), (⟨g, Algebra.subset_adjoin hg⟩ : Algebra.adjoin vk.integer G) ∈ Q) :
    ∀ b, b ∈ Q := by
  rintro ⟨b, hb⟩
  induction hb using Algebra.adjoin_induction with
  | mem g hg => exact hG g hg
  | algebraMap c => exact halg c
  | add x y hx hy ihx ihy => exact Q.add_mem ihx ihy
  | mul x y hx hy ihx ihy => exact Q.mul_mem ihx ihy

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CarrierOfBall
