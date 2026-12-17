import Foliation.AllRanks.Local.LieAndTame.EtaleKummerClosureAlgClosed
import Foliation.AllRanks.Local.IndEtale.StandardFacts
import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions
namespace Foliation.AllRanks.Local.LieAndTame end Foliation.AllRanks.Local.LieAndTame

open Polynomial

universe u

namespace Foliation.AllRanks.Local.IndEtale

def _root_.Foliation.AllRanks.Local.LieAndTame.BoundedTraceFrameExists : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] (E : Subfield Ω),
    IsHenselianInside E → HasResidueCharZero Ω →
    ∀ (K' : IntermediateField E Ω) [FiniteDimensional E K'],
    ∃ (n : ℕ) (π πs : Fin n → K'),
      (∀ y : K', y = ∑ i, π i * algebraMap E K' (Algebra.trace E K' (πs i * y))) ∧
      ∀ i, 0 ≤ Curves.Local.Derivations.addVal ((π i : K') : Ω) + Curves.Local.Derivations.addVal ((πs i : K') : Ω)

def _root_.Foliation.AllRanks.Local.LieAndTame.BoundedGaloisTraceFrameExists : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] (E : Subfield Ω),
    IsHenselianInside E → HasResidueCharZero Ω →
    ∀ (K' : IntermediateField E Ω) [FiniteDimensional E K'], IsGalois E K' →
    ∃ (n : ℕ) (π πs : Fin n → K'),
      (∀ y : K', y = ∑ i, ∑ σ : K' ≃ₐ[E] K', π i * σ (πs i * y)) ∧
      ∀ i (σ : K' ≃ₐ[E] K'), 0 ≤ Curves.Local.Derivations.addVal (((π i * σ (πs i) : K')) : Ω)

section

variable {Ω : Type u} [NormedField Ω]

theorem _root_.Foliation.AllRanks.Local.LieAndTame.nu_add_nonneg_of_norm_mul_le_one {a b : Ω} (h : ‖a‖ * ‖b‖ ≤ 1) : 0 ≤ Curves.Local.Derivations.addVal a + Curves.Local.Derivations.addVal b := by
  unfold Curves.Local.Derivations.addVal
  by_cases ha : a = 0
  · simp only [ha, if_true]
    split_ifs <;> simp
  · by_cases hb : b = 0
    · simp [ha, hb]
    · simp only [ha, hb, if_false]
      rw [← EReal.coe_add, EReal.coe_nonneg]
      have hpa : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hpb : 0 < ‖b‖ := norm_pos_iff.mpr hb
      have : Real.log (‖a‖ * ‖b‖) ≤ 0 := Real.log_nonpos (by positivity) h
      rw [Real.log_mul hpa.ne' hpb.ne'] at this
      linarith

theorem _root_.Foliation.AllRanks.Local.LieAndTame.nu_nonneg_of_norm_le_one {a : Ω} (h : ‖a‖ ≤ 1) : 0 ≤ Curves.Local.Derivations.addVal a := by
  have := LieAndTame.nu_add_nonneg_of_norm_mul_le_one (a := a) (b := 1) (by rw [norm_one, mul_one]; exact h)
  unfold Curves.Local.Derivations.addVal at this ⊢
  simpa using this

def _root_.Foliation.AllRanks.Local.LieAndTame.extendScalarsAlgEquiv {E : Subfield Ω} {K M : IntermediateField E Ω} (h : K ≤ M) :
    M ≃ₐ[E] IntermediateField.extendScalars h where
  toFun x := ⟨x, x.2⟩
  invFun x := ⟨x, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

set_option maxHeartbeats 1200000 in
theorem _root_.Foliation.AllRanks.Local.LieAndTame.hasBoundedTraceFrame_of_finiteDimensional [IsUltrametricDist Ω] [IsAlgClosed Ω] (E : Subfield Ω) (hH : IsHenselianInside E)
    (hres : HasResidueCharZero Ω) (K' : IntermediateField E Ω) [FiniteDimensional E K'] :
    LieAndTame.HasBoundedTraceFrame E K' (algebraMap K' Ω) := by
  classical
  haveI : CharZero Ω := charZero_of_inj_zero fun n hn => by
    by_contra h0; have := hres n h0; rw [hn, norm_zero] at this; exact zero_ne_one this

  let b := Module.finBasis E K'
  obtain ⟨M, hM, hMs⟩ := LieAndTame.exists_isEtaleKummerTower_of_subset_etaleKummerClosureSet (E := E) (Finset.univ.image fun i => ((b i : K') : Ω)) (by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    have hi : IsIntegral E ((b i : K') : Ω) := (Algebra.IsIntegral.isIntegral (b i)).map K'.val
    exact LieAndTame.exists_isEtaleKummerTower_mem_of_isAlgebraic hres hi.isAlgebraic)
  have hle : K' ≤ M := by
    intro y hy
    have e : (⟨y, hy⟩ : K') = ∑ i, b.repr ⟨y, hy⟩ i • b i := (b.sum_repr _).symm
    have e2 : y = ((∑ i, b.repr ⟨y, hy⟩ i • b i : K') : Ω) := congrArg Subtype.val e
    rw [e2, IntermediateField.coe_sum]
    exact sum_mem fun i _ => by
      rw [IntermediateField.coe_smul]
      exact M.smul_mem (hMs _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  obtain ⟨hMfin, hMfr⟩ := LieAndTame.finiteDimensional_hasBoundedTraceFrame_of_isEtaleKummerTower hres hM
  haveI := hMfin
  set N := IntermediateField.extendScalars hle
  haveI : FiniteDimensional E N := LinearEquiv.finiteDimensional (LieAndTame.extendScalarsAlgEquiv hle).toLinearEquiv
  haveI : FiniteDimensional K' N := FiniteDimensional.right E K' N
  have hNfr : LieAndTame.HasBoundedTraceFrame E N (algebraMap N Ω) := LieAndTame.hasBoundedTraceFrame_of_algEquiv (LieAndTame.extendScalarsAlgEquiv hle) (fun _ => rfl) hMfr
  refine LieAndTame.hasBoundedTraceFrame_of_separable_of_tower (F := E) (A := K') (B := N) ?_ ?_ hNfr
  · intro σ x
    let σ' : M →ₐ[E] Ω := (σ.restrictScalars E).comp (LieAndTame.extendScalarsAlgEquiv hle).toAlgHom
    calc ‖σ x‖ = ‖σ' ((LieAndTame.extendScalarsAlgEquiv hle).symm x)‖ := rfl
      _ = ‖(((LieAndTame.extendScalarsAlgEquiv hle).symm x : M) : Ω)‖ := hH M hMfin σ' _
      _ = ‖algebraMap N Ω x‖ := rfl
  · exact hres _ (Module.finrank_pos).ne'

theorem _root_.Foliation.AllRanks.Local.LieAndTame.boundedTraceFrameExists : LieAndTame.BoundedTraceFrameExists.{u} := by
  intro Ω _ _ _ E hH hres K' _
  obtain ⟨n, a, b, hy, hn⟩ := LieAndTame.hasBoundedTraceFrame_of_finiteDimensional E hH hres K'
  exact ⟨n, a, b, hy, fun i => LieAndTame.nu_add_nonneg_of_norm_mul_le_one (hn i)⟩

theorem _root_.Foliation.AllRanks.Local.LieAndTame.boundedGaloisTraceFrameExists : LieAndTame.BoundedGaloisTraceFrameExists.{u} := by
  intro Ω _ _ _ E hH hres K' hK' hG
  obtain ⟨n, a, b, hy, hn⟩ := LieAndTame.hasBoundedTraceFrame_of_finiteDimensional E hH hres K'
  refine ⟨n, a, b, fun y => ?_, fun i σ => ?_⟩
  · conv_lhs => rw [hy y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_eq_sum_automorphisms, Finset.mul_sum]
  · apply LieAndTame.nu_nonneg_of_norm_le_one
    have hσ : ‖((σ (b i) : K') : Ω)‖ = ‖((b i : K') : Ω)‖ :=
      hH K' hK' (K'.val.comp σ.toAlgHom) (b i)
    rw [MulMemClass.coe_mul, norm_mul, hσ]
    exact hn i

end

end Foliation.AllRanks.Local.IndEtale
