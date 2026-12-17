import Foliation.Curves.GlobalStep.InvariantIdealBlowupStatements
import Foliation.Curves.GlobalStep.PreGoodStatements
import Foliation.Curves.GlobalStep.LocalDerivationAlgebra
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {L : Type u} [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def baseFieldImage (k K L : Type u) [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] : IntermediateField k L :=
  (⊥ : IntermediateField K L).restrictScalars k

theorem mem_baseFieldImage {x : L} : x ∈ baseFieldImage k K L ↔ ∃ a : K, algebraMap K L a = x := by
  simp [baseFieldImage, IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]

theorem derivation_iterate_mem' {A' : Subalgebra k L} {δ : Derivation k L L} (hδ : ∀ x ∈ A', δ x ∈ A') :
    ∀ (j : ℕ) {x : L}, x ∈ A' → (⇑δ)^[j] x ∈ A'
  | 0, _, hx => hx
  | j + 1, _, hx => by
    rw [Function.iterate_succ_apply]; exact derivation_iterate_mem' hδ j (hδ _ hx)

variable [CharZero k] {D : Derivation k K K} {X W V : Model k K}

theorem kummerChart_localEquation_ne_zero (ch : KummerChart D X W V L) : ch.G ≠ 0 := by
  have := perfectBaseField_of_charZero' k
  have hR : (⊤ : Subalgebra k K) ∈ spec ch.A := (ChartProperties.subalgebraSpectrumProperties k).top ch.isChart.2.1
  exact (ch.isDeltaLocalEquation _ hR).1

theorem kummerChart_equationRoot_ne_zero (ch : KummerChart D X W V L) : ch.g ≠ 0 := by
  intro h
  have := ch.g_pow
  rw [h, zero_pow ch.m_pos.ne'] at this
  exact kummerChart_localEquation_ne_zero ch ((map_eq_zero_iff _ (algebraMap K L).injective).1 this.symm)

theorem kummerChart_pow_mul_iterate_mem_base (ch : KummerChart D X W V L) (f : K) (j : ℕ) :
    ∃ h : K, algebraMap K L h = ch.g ^ j * (⇑ch.δ)^[j] (algebraMap K L f) := by
  have hg := kummerChart_equationRoot_ne_zero ch
  have hF := rootScaledDerivationIteratePowMem k L (baseFieldImage k K L) (ch.g • ch.δ) ?_ ch.g ch.m hg ch.m_pos ?_ j (algebraMap K L f) ?_
  · have he : ch.g⁻¹ • ch.g • ch.δ = ch.δ := by rw [smul_smul, inv_mul_cancel₀ hg, one_smul]
    rw [he] at hF
    exact mem_baseFieldImage.1 hF
  · intro a ha
    obtain ⟨b, rfl⟩ := mem_baseFieldImage.1 ha
    refine mem_baseFieldImage.2 ⟨ch.l * D b, ?_⟩
    rw [Derivation.smul_apply, ch.δ_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]
  · exact mem_baseFieldImage.2 ⟨ch.G, ch.g_pow.symm⟩
  · exact mem_baseFieldImage.2 ⟨f, rfl⟩

theorem kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V)
    (ch : KummerChart D X W V L) : ∀ x ∈ ch.A', ch.δ x ∈ ch.A' :=
  (h1 k K D X W V hX.1 hX.2.2.1 hW hV ch.A ch.isChart ch.spec_subset ch.l ch.isGeneratorAt ch.m ch.G ch.m_pos ch.isDeltaLocalEquation ch.r ch.T
    ch.T_ne_zero ch.T_isUnit_off_nonGoodLocus L ch.g ch.t ch.g_pow ch.t_pow ch.adjoin_eq_top ch.δ ch.δ_eq ch.A' ch.A'_eq).1

theorem kummerChart_mem_integralClosure_iff (ch : KummerChart D X W V L) (y : L) : y ∈ ch.A' ↔ IsIntegral ch.A y := by
  have := ch.A'_eq
  constructor
  · intro h; have h' : y ∈ (ch.A' : Set L) := h; rw [this] at h'; exact h'
  · intro h; have h' : y ∈ {x | IsIntegral ch.A x} := h; rw [← this] at h'; exact h'

theorem kummerChart_algebraMap_mem_integralClosure' (ch : KummerChart D X W V L) {x : K} (hx : x ∈ ch.A) : algebraMap K L x ∈ ch.A' := by
  rw [kummerChart_mem_integralClosure_iff]
  have : algebraMap K L x = algebraMap ch.A L ⟨x, hx⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem kummerChart_mem_of_algebraMap_mem (ch : KummerChart D X W V L) {x : K} (hx : algebraMap K L x ∈ ch.A') : x ∈ ch.A := by
  rw [kummerChart_mem_integralClosure_iff] at hx
  apply ch.isChart.2.2
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ch.A K L) (algebraMap K L).injective).1 hx

theorem kummerChart_root_mem_of_mem (ch : KummerChart D X W V L) (i₀ : Fin ch.r) (hT : ch.T i₀ ∈ ch.A) : ch.t i₀ ∈ ch.A' := by
  rw [kummerChart_mem_integralClosure_iff]
  refine IsIntegral.of_pow ch.m_pos ?_
  rw [ch.t_pow, ← kummerChart_mem_integralClosure_iff]; exact kummerChart_algebraMap_mem_integralClosure' ch hT

theorem kummerChart_pow_iterate_mem (h1 : RootScaledDerivationPreservesKummerNormalisation.{u}) (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V)
    (ch : KummerChart D X W V L) {f : K} (hf : f ∈ ch.A) (j : ℕ) :
    (∃ x ∈ ch.A, algebraMap K L x = ((⇑ch.δ)^[j] (algebraMap K L f)) ^ ch.m) ∧
      ∀ i₀ : Fin ch.r, ch.T i₀ ∈ ch.A →
        ∃ x ∈ ch.A, algebraMap K L x = (ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L f)) ^ ch.m := by
  obtain ⟨h, hh⟩ := kummerChart_pow_mul_iterate_mem_base ch f j
  have hg := kummerChart_equationRoot_ne_zero ch
  have hδ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation h1 hX hW hV ch
  have hmem : (⇑ch.δ)^[j] (algebraMap K L f) ∈ ch.A' := derivation_iterate_mem' hδ j (kummerChart_algebraMap_mem_integralClosure' ch hf)
  have key : algebraMap K L (h ^ ch.m / ch.G ^ j) = ((⇑ch.δ)^[j] (algebraMap K L f)) ^ ch.m := by
    rw [map_div₀, map_pow, map_pow, hh, ← ch.g_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j ch.m,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hg)]
  refine ⟨⟨_, kummerChart_mem_of_algebraMap_mem ch (by rw [key]; exact pow_mem hmem _), key⟩, fun i₀ hT => ?_⟩
  have key2 : algebraMap K L (ch.T i₀ ^ j * (h ^ ch.m / ch.G ^ j)) =
      (ch.t i₀ ^ j * (⇑ch.δ)^[j] (algebraMap K L f)) ^ ch.m := by
    rw [map_mul, key, map_pow, ← ch.t_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j ch.m]
  refine ⟨_, kummerChart_mem_of_algebraMap_mem ch ?_, key2⟩
  rw [key2]
  exact pow_mem (mul_mem (pow_mem (kummerChart_root_mem_of_mem ch i₀ hT) _) hmem) _

end
end Foliation.Curves.GlobalStep
