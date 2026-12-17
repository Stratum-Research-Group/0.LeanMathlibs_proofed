import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtension
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem toFun_zero (η : SeminormPoint vk K) : η.v 0 = 0 := by
  have h := η.supp 0 (zero_mem _)
  exact h.2 (fun hu => hu.2.1 rfl)

theorem toFun_mul (η : SeminormPoint vk K) (hR : η.R = ⊤) (x y : K) : η.v (x * y) = η.v x * η.v y :=
  η.mul x (by simp [hR]) y (by simp [hR])

theorem toFun_prod (η : SeminormPoint vk K) (hR : η.R = ⊤) {ι : Type*} (t : Finset ι) (f : ι → K) :
    η.v (∏ x ∈ t, f x) = ∏ x ∈ t, η.v (f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using η.one
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, toFun_mul η hR, ih]

theorem toFun_pow (η : SeminormPoint vk K) (hR : η.R = ⊤) (x : K) (n : ℕ) : η.v (x ^ n) = η.v x ^ n := by
  induction n with
  | zero => simpa using η.one
  | succ n ih => rw [pow_succ, toFun_mul η hR, ih, pow_succ]

theorem exists_mem_toFun_sum_le (η : SeminormPoint vk K) (hR : η.R = ⊤) {ι : Type*} {t : Finset ι} (ht : t.Nonempty) (f : ι → K) :
    ∃ j ∈ t, η.v (∑ x ∈ t, f x) ≤ η.v (f j) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp⟩
  | cons a t ha hs ih =>
    obtain ⟨j, hj, hle⟩ := ih
    rw [Finset.sum_cons]
    have hadd := η.add (f a) (by simp [hR]) (∑ x ∈ t, f x) (by simp [hR])
    rcases le_total (η.v (f a)) (η.v (∑ x ∈ t, f x)) with h | h
    · exact ⟨j, Finset.mem_cons.2 (Or.inr hj), hadd.trans (max_le (h.trans hle) hle)⟩
    · exact ⟨a, Finset.mem_cons_self a t, hadd.trans (max_le le_rfl h)⟩

end

theorem exists_ringHom_comp_eq_of_forall_eq_div {A F Ω : Type*} [CommRing A] [IsDomain A] [Field F] [Field Ω] (ψ : A →+* F) (φ : A →+* Ω)
    (hψ : Function.Injective ψ) (hφ : Function.Injective φ) (hs : ∀ z, ∃ p q, z = ψ p / ψ q) :
    ∃ G : F →+* Ω, ∀ p, G (ψ p) = φ p := by
  let _ : Algebra A F := ψ.toAlgebra
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 hψ
  have : IsFractionRing A F := IsFractionRing.of_field A F hs
  exact ⟨IsFractionRing.lift hφ, fun p => IsFractionRing.lift_algebraMap hφ p⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtension
