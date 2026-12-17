import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsFieldRange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_extend_to_centerSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hφ : ∀ h : B, ‖(h : Ω)‖₊ = 1 → φ h ≠ 0) :
    ∃ φ' : localizationAtCenterSubalgebra (normValuation Ω) B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, ∀ g : B, φ' (Subalgebra.inclusion (le_centerSubalgebra B) g) = φ g := by
  let M : Submonoid B :=
    { carrier := {h | ‖(h : Ω)‖₊ = 1}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        have hx' : ‖(x : Ω)‖₊ = 1 := hx
        have hy' : ‖(y : Ω)‖₊ = 1 := hy
        show ‖(x : Ω) * y‖₊ = 1
        rw [nnnorm_mul, hx', hy', one_mul] }
  let _ : Algebra B (localizationAtCenterSubalgebra (normValuation Ω) B) := (Subalgebra.inclusion (le_centerSubalgebra B)).toRingHom.toAlgebra
  have hloc : IsLocalization M (localizationAtCenterSubalgebra (normValuation Ω) B) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy1 : ‖((y : B) : Ω)‖₊ = 1 := y.2
      have hy0 : ((y : B) : Ω) ≠ 0 := by intro h; rw [h, nnnorm_zero] at hy1; exact zero_ne_one hy1
      refine IsUnit.of_mul_eq_one (⟨((y : B) : Ω)⁻¹, 1, one_mem _, (y : B), (y : B).2, hy1, by simp⟩ :
        localizationAtCenterSubalgebra (normValuation Ω) B) (Subtype.ext ?_)
      show ((y : B) : Ω) * ((y : B) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ hy0
    · obtain ⟨g, hg, h, hh, h1, hz⟩ := z.2
      have h0 : h ≠ 0 := by intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, h1⟩), Subtype.ext ?_⟩
      show (z : Ω) * h = g
      rw [hz, div_mul_cancel₀ _ h0]
    · have : x = y := Subtype.ext (congrArg (fun z : localizationAtCenterSubalgebra (normValuation Ω) B => (z : Ω)) hxy)
      rw [this]
  have hg : ∀ y : M, IsUnit (φ.toRingHom (y : B)) := fun y => (hφ (y : B) y.2).isUnit
  refine ⟨{ IsLocalization.lift (M := M) (S := localizationAtCenterSubalgebra (normValuation Ω) B) hg with commutes' := fun c => ?_ },
    fun g => IsLocalization.lift_eq (M := M) (S := localizationAtCenterSubalgebra (normValuation Ω) B) hg g⟩
  have e : algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (localizationAtCenterSubalgebra (normValuation Ω) B) c =
      algebraMap B (localizationAtCenterSubalgebra (normValuation Ω) B) (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B c) := rfl
  simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe]
  rw [e, IsLocalization.lift_eq]
  exact φ.commutes c

theorem exists_mvPolynomial_eq_eval₂_of_mem_sup_adjoin (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) {N : ℕ} (a : Fin N → Ω) {g : Ω}
    (hg : g ∈ R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) :
    ∃ P : MvPolynomial (Fin N) R, g = eval₂ (R.val : R →+* Ω) a P := by
  rw [← Algebra.adjoin_eq R, ← Algebra.adjoin_union] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · exact ⟨C ⟨x, by simpa using hx⟩, by simp⟩
    · exact ⟨X i, by simp⟩
  | algebraMap c => exact ⟨C (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) R c), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx; obtain ⟨P', rfl⟩ := hy; exact ⟨P + P', by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx; obtain ⟨P', rfl⟩ := hy; exact ⟨P * P', by simp⟩

variable {L : IntermediateField k Ω}

theorem mem_of_mem_chart_ring (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : f ∈ L := by
  obtain ⟨B, hB, g, hg, h, hh, -, rfl⟩ := exists_eq_div_of_mem_chart_ring C hf
  have hgL : g ∈ L := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhL : h ∈ L := (hB.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  exact div_mem hgL hhL

theorem nnnorm_coeff_le_nnnorm_eval₂_of_isGaussTuple (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRL : ∀ f ∈ R, f ∈ L) {N : ℕ} {a : Fin N → Ω}
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (P : MvPolynomial (Fin N) R) (d : Fin N →₀ ℕ) :
    ‖((P.coeff d : R) : Ω)‖₊ ≤ ‖eval₂ (R.val : R →+* Ω) a P‖₊ := by
  let ι : R →+* L := (R.val : R →+* Ω).codRestrict L.toSubfield fun r => hRL r r.2
  have h := hG.2 (MvPolynomial.map ι P) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have e : (L.val : L →+* Ω).comp ι = R.val := RingHom.ext fun _ => rfl
  rw [e] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  exact h

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
