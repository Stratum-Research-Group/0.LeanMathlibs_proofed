import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace MinorsAndDehomogenization
universe u

theorem exists_ne_zero_mulVec_eq_zero_of_minors_eq_zero {κ : Type u} [Field κ] {N c : ℕ} (M : Matrix (Fin N) (Fin c) κ)
    (h : ∀ s : Fin c → Fin N, (Matrix.of fun a k => M (s a) k).det = 0) :
    ∃ μ : Fin c → κ, μ ≠ 0 ∧ ∀ i, ∑ k, M i k * μ k = 0 := by
  classical
  by_contra H
  push_neg at H
  have hspan : Submodule.span κ (Set.range M) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    let μ : Fin c → κ := fun k => φ (Pi.single k 1)
    have hφμ : ∀ v, φ v = ∑ k, v k * μ k := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    have hμ : μ ≠ 0 := by
      intro h0
      apply hφ0
      refine LinearMap.ext fun v => ?_
      rw [hφμ, h0]
      simp
    obtain ⟨i, hi⟩ := H μ hμ
    apply hi
    have hmem : φ (M i) ∈ (Submodule.span κ (Set.range M)).map φ :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
    rw [hφ, Submodule.mem_bot, hφμ] at hmem
    exact hmem
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent κ (Set.range M)
  let B := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hspan])
  haveI : Fintype b := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card b = c := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let e : Fin c ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  choose idx hidx using fun a : Fin c => hbsub (e a).2
  have hli : LinearIndependent κ (fun a => M (idx a)) := by
    have he : (fun a => M (idx a)) = Subtype.val ∘ e := funext hidx
    rw [he]
    exact hbli.comp e e.injective
  have hu :=
    (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun a k => M (idx a) k)).1 hli
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero (h idx)

end MinorsAndDehomogenization
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
