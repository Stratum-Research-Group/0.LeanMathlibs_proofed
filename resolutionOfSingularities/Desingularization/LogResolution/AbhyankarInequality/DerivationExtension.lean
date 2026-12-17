import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.DerivationSeparability
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization

theorem existsDerivationByCoordinate_of_henselizationBasicProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsTrivialOn k Ω w) (hHBasic : HenselizationBasicProperties k Ω w) :
    ExistsDerivationByCoordinate k Ω w := by
  intro C F T hC hF hρ
  set K : IntermediateField k Ω := C ⊔ k⟮T⟯
  set ρ := LocalMonomialization.valDist w T C
  have hKF : K ≤ F := fun x hx => by
    rw [← SetLike.mem_coe, hF]; exact (hHBasic K).2.1 hx
  have hsep : ∀ a ∈ F, IsSeparable K a := fun a ha => by
    rw [← SetLike.mem_coe, hF] at ha; exact ha.1
  have hcl : ∀ a ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K, w (a - c) < ε := fun a ha => by
    rw [← SetLike.mem_coe, hF] at ha; exact ha.2
  have hρle : ∀ c ∈ C, ρ ≤ w (T - c) := fun c hc =>
    ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : C)
  have hTC : T ∉ C := fun h => by
    have := hρle T h; rw [sub_self, map_zero] at this; exact hρ.ne' (le_antisymm this zero_le)
  have hTr := DerivationExtension.transcendental_of_not_mem C T hTC
  have hCK : C ≤ K := le_sup_left
  have hTK : T ∈ K := (le_sup_right : k⟮T⟯ ≤ K) (mem_adjoin_simple_self k T)
  have hgen : ∀ x ∈ K, ∃ P Q : Polynomial C, x = aeval T P / aeval T Q :=
    fun x hx => DerivationExtension.exists_eq_div_of_mem_sup_adjoin C T x hx
  obtain ⟨δ, hδC, hδK, hδP⟩ := DerivationExtension.exists_derivation_eq_derivative_aeval C K hCK T hTK hTr hgen
  obtain ⟨hex, -⟩ := DerivationExtension.derivation_extends_unique_of_isSeparable hKF hsep
  obtain ⟨D, hD⟩ := hex δ
  have hbK : ∀ a : K, w (δ a) * ρ ≤ w (a : Ω) :=
    DerivationExtension.valuation_derivation_mul_le w C K hCK T hTK ρ hρle hgen δ hδP
  refine ⟨D, fun a ha => ?_, fun a ha => ?_, fun a => ?_, fun a => ?_⟩
  · have : a = ⟨((⟨a, hCK ha⟩ : K) : Ω), hKF (hCK ha)⟩ := rfl
    rw [this, hD]; exact hδC _ ha
  · have : a = ⟨((⟨T, hTK⟩ : K) : Ω), hKF hTK⟩ := Subtype.ext ha
    rw [this, hD, hδP _ X (by simp)]; simp
  · exact DerivationExtension.derivation_apply_mem_of_isSeparable hKF D a (hsep a a.2) F le_rfl fun b => by rw [hD]; exact hKF (hδK b)
  · have hM : ∀ b : K, w (D ⟨b, hKF b.2⟩) ≤ ρ⁻¹ * w (b : Ω) := fun b => by
      rw [hD, le_inv_mul_iff₀ hρ, mul_comm]; exact hbK b
    have := DerivationExtension.valuation_apply_le_of_isSeparable w hKF D ρ⁻¹ hM a (hsep a a.2) (hcl a a.2)
    rw [le_inv_mul_iff₀ hρ, mul_comm] at this
    exact this

theorem separableOfDerivationNeZero_of_isTrivialOn {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] (hw : IsTrivialOn k Ω w) :
    SeparableOfDerivationNeZero k Ω := by
  intro C F D S T hC hCF hDC hDS hint
  exact DerivationExtension.isSeparable_sup_adjoin_of_derivation_ne_zero p C F D S T hC hCF hDC hDS hint

end Desingularization.LogResolution.Henselization
