import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.QuotientsInNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.DivisionByPowers
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem div_pow_mem_sup_maximalIdeal_smul {O ξ B : Subalgebra vk.integer K} [IsLocalRing B] {I J N₀ : Submodule O K} {r c e₁ s' e b N : ℕ} {j : K}
    {x : Fin r → K} {y : Fin c → K}
    (hI : ∀ f, f ∈ I ↔ f ∈ O ∧ f ∈ nonunitsIn ξ) (hJ : J ≤ 1) (hj : j ∈ J) (hjξ : IsUnitIn ξ j) (hBξ : B ≤ ξ)
    (hO1B : Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) ≤ B)
    (hs' : ∀ n ≥ s', J ^ n * I ⊓ N₀ ≤ J ^ (n - s') * N₀)
    (hN₀e : J ^ e₁ * N₀ ≤ I * I ⊔ Submodule.span O (Set.range x))
    (he : s' + e₁ ≤ e) (hb : s' + e₁ ≤ b) (hy : ∀ l, y l ∈ I) (hIB : ∀ f ∈ I, f / j ^ b ∈ B)
    (P Q : Submodule B K) (hxQ : ∀ i, x i / j ^ (e + b) ∈ Q) (hyQ : ∀ l, y l / j ^ b ∈ Q)
    (hIP : ∀ f ∈ I, f / j ^ b ∈ P) (f : K) (hf : f ∈ I) (σ : K) (α : Fin c → K) (hσ : σ ∈ J ^ N)
    (hα : ∀ l, α l ∈ J ^ N) (hσu : IsUnitIn B (σ / j ^ N)) (hw : σ * f - ∑ l, α l * y l ∈ N₀) :
    f / j ^ b ∈ Q ⊔ (SMul.smul (M := Submodule B B) (α := Submodule B K) (IsLocalRing.maximalIdeal B) P) := by
  have hj0 := hjξ.2.1
  have hjO : j ∈ O := mem_of_mem_one (hJ hj)
  have hOB : O ≤ B := fun z hz => hO1B (Algebra.subset_adjoin (Or.inl hz))
  have hjB : j ∈ B := hOB hjO
  set T := Q ⊔ (SMul.smul (M := Submodule B B) (α := Submodule B K) (IsLocalRing.maximalIdeal B) P) with hT
  set w := σ * f - ∑ l, α l * y l with hwdef
  have hw1 : w ∈ J ^ N * I :=
    sub_mem (Submodule.mul_mem_mul hσ hf) (sum_mem fun l _ => Submodule.mul_mem_mul (hα l) (hy l))
  have hw2 : j ^ (s' + e₁) * w ∈ J ^ (N + s' + e₁) * I := by
    have := Submodule.mul_mem_mul (Submodule.pow_mem_pow J hj (s' + e₁)) hw1
    rwa [← mul_assoc, ← pow_add, show s' + e₁ + N = N + s' + e₁ by omega] at this
  have hw3 : j ^ (s' + e₁) * w ∈ N₀ := N₀.smul_mem (⟨j ^ (s' + e₁), pow_mem hjO _⟩ : O) hw
  have hw4 := hs' (N + s' + e₁) (by omega) ⟨hw2, hw3⟩
  rw [show N + s' + e₁ - s' = N + e₁ by omega, pow_add, mul_assoc] at hw4
  have hw5 : j ^ (s' + e₁) * w ∈ J ^ N * (I * I ⊔ Submodule.span O (Set.range x)) :=
    (mul_le_mul' (le_refl (J ^ N)) hN₀e) hw4
  have key : ∀ g ∈ J ^ N * (I * I ⊔ Submodule.span O (Set.range x)),
      g / j ^ (N + (b + (s' + e₁))) ∈ T := by
    intro g hg
    refine Submodule.mul_induction_on (C := fun r => r / j ^ (N + (b + (s' + e₁))) ∈ T) hg
      (fun h hh m hm => ?_) (fun x y a b => by simp only [add_div]; exact add_mem a b)
    have hm' : m / j ^ (b + (s' + e₁)) ∈ T := by
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Submodule.mem_sup.1 hm
      rw [add_div]
      refine add_mem ?_ ?_
      · refine Submodule.mul_induction_on (C := fun r => r / j ^ (b + (s' + e₁)) ∈ T) hm1
          (fun f1 hf1 f2 hf2 => ?_) (fun x y a b => by simp only [add_div]; exact add_mem a b)
        obtain ⟨d, hd⟩ : ∃ d, b = s' + e₁ + d := ⟨b - (s' + e₁), by omega⟩
        have hcB : j ^ d * (f2 / j ^ b) ∈ B := B.mul_mem (pow_mem hjB d) (hIB f2 hf2)
        have hcξ : j ^ d * (f2 / j ^ b) ∈ nonunitsIn ξ :=
          mul_mem_nonunitsIn (pow_mem (hBξ hjB) d) (div_pow_mem_nonunitsIn ((hI f2).1 hf2).2 hjξ b)
        have e : f1 * f2 / j ^ (b + (s' + e₁)) = (⟨_, hcB⟩ : B) • (f1 / j ^ b) := by
          change _ = j ^ d * (f2 / j ^ b) * (f1 / j ^ b)
          rw [hd]; simp only [pow_add]; field_simp
        rw [e]; exact Submodule.mem_sup_right (Submodule.smul_mem_smul (mem_maximalIdeal_of_mem_nonunitsIn hBξ hcξ hcB) (hIP f1 hf1))
      · refine div_mem_of_mem_span hOB _ _ T ?_ m2 hm2
        rintro _ ⟨i, rfl⟩
        obtain ⟨d, hd⟩ : ∃ d, e = s' + e₁ + d := ⟨e - (s' + e₁), by omega⟩
        have e' : x i / j ^ (b + (s' + e₁)) = (⟨j ^ d, pow_mem hjB d⟩ : B) • (x i / j ^ (e + b)) := by
          change _ = j ^ d * _
          rw [hd]; simp only [pow_add]; field_simp
        rw [e']; exact Submodule.mem_sup_left (Q.smul_mem _ (hxQ i))
    have e : h * m / j ^ (N + (b + (s' + e₁))) =
        (⟨h / j ^ N, hO1B (div_pow_mem_adjoin_div_of_mem_pow N h hh)⟩ : B) • (m / j ^ (b + (s' + e₁))) := by
      change _ = h / j ^ N * _
      rw [pow_add]; ring
    rw [e]; exact T.smul_mem _ hm'
  have hk := key _ hw5
  have hsum : ∑ l, α l / j ^ N * (y l / j ^ b) ∈ T := by
    refine sum_mem fun l _ => ?_
    have := Q.smul_mem (⟨α l / j ^ N, hO1B (div_pow_mem_adjoin_div_of_mem_pow N _ (hα l))⟩ : B) (hyQ l)
    exact Submodule.mem_sup_left this
  have hσ0 : σ ≠ 0 := fun h0 => hσu.2.1 (by rw [h0, zero_div])
  have final : f / j ^ b = (⟨(σ / j ^ N)⁻¹, hσu.2.2⟩ : B) •
      (∑ l, α l / j ^ N * (y l / j ^ b) + j ^ (s' + e₁) * w / j ^ (N + (b + (s' + e₁)))) := by
    change _ = (σ / j ^ N)⁻¹ * _
    have hs1 : ∑ l, α l / j ^ N * (y l / j ^ b) = (∑ l, α l * y l) / (j ^ N * j ^ b) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun l _ => ?_; field_simp
    rw [hs1, hwdef]
    generalize ∑ l, α l * y l = Sy
    simp only [pow_add]; field_simp; ring
  rw [final]; exact T.smul_mem _ (add_mem hsum hk)

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.DivisionByPowers
