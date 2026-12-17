import Desingularization.SemistableReduction.PthRootSeries.UltralimitEvaluation
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UltralimitExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem exists_bigIsometricExtension_ultralimit {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hC : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.ExistsRescaledUltralimit.{u}) (hB : Desingularization.SemistableReduction.UniversalPolydiscs.ExistsBigExtension k) (U : Ultrafilter ℕ) :
    ∃ (E : Desingularization.SemistableReduction.AffinoidFrames.BigIsometricExtension k P) (R : Subring (ℕ → P)) (Ψ : R →+* E.Q),
      (∀ x : ℕ → P, (∃ B : ℝ, ∀ n, ‖x n‖ ≤ B) → x ∈ R) ∧
      (∀ x : R, Tendsto (fun n => ‖(x : ℕ → P) n‖) U (𝓝 ‖Ψ x‖)) ∧
      (∀ (c : P) (h : (fun _ : ℕ => c) ∈ R), Ψ ⟨fun _ => c, h⟩ = E.i c) := by
  obtain ⟨K, _, _, R, π, -, hmem, hlim⟩ := hC (fun _ : ℕ => P) (fun _ => 1) U (fun _ => one_pos)
  have hmem' : ∀ x : ℕ → P, (∃ B : ℝ, ∀ n, ‖x n‖ ≤ B) → x ∈ R := fun x ⟨B, hB⟩ =>
    (hmem x).2 ⟨B, fun n => (hB n).trans (by rw [mul_one]; linarith [Real.add_one_le_exp B])⟩
  have hlim' : ∀ x : R, Tendsto (fun n => ‖(x : ℕ → P) n‖) U (𝓝 ‖π x‖) := fun x => by
    simpa using hlim x
  have hc : ∀ c : P, (fun _ : ℕ => c) ∈ R := fun c => hmem' _ ⟨‖c‖, fun _ => le_rfl⟩
  let d : P →+* R := RingHom.codRestrict (Pi.constRingHom ℕ P) R hc
  have hdn : ∀ c, ‖π (d c)‖ = ‖c‖ := fun c =>
    tendsto_nhds_unique (hlim' (d c)) tendsto_const_nhds
  let _ : Algebra k K := ((π.comp d).comp (algebraMap k P)).toAlgebra
  obtain ⟨Q, _, _, _, i, hQ, hiso, -⟩ := hB K (fun c hc0 => by
    rw [RingHom.algebraMap_toAlgebra]; simp only [RingHom.comp_apply]; rw [hdn]
    exact hBig.triv c hc0) 0
  let ι : P →ₐ[k] Q :=
    { toRingHom := i.toRingHom.comp (π.comp d), commutes' := fun c => i.commutes c }
  refine ⟨{ Q := Q, big := hQ, i := ι, iso := fun x => (hiso _).trans (hdn x) }, R,
    i.toRingHom.comp π, hmem', fun x => ?_, fun c h => rfl⟩
  show Tendsto _ _ (𝓝 ‖i (π x)‖)
  rw [hiso]; exact hlim' x

lemma tendsto_norm_sub_atTop_one {P : Type u} [NormedField P] [IsUltrametricDist P] (b : ℕ → P)
    (hb1 : ∀ n, ‖b n‖ < 1) (hbr : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < ‖b n‖) (c : P) (hc : ‖c‖ ≤ 1) :
    Tendsto (fun n => ‖b n - c‖) atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hup : ∀ n, ‖b n - c‖ ≤ 1 := fun n => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (by rw [norm_neg]; exact max_le (hb1 n).le hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr tendsto_const_nhds ?_
    (Eventually.of_forall hup)
  rcases hc.lt_or_eq with hlt | heq
  · filter_upwards [hr.eventually (lt_mem_nhds hlt)] with n hn
    have h := IsUltrametricDist.norm_add_le_max (b n - c) c
    rw [sub_add_cancel] at h
    rcases le_max_iff.1 h with h' | h'
    · linarith [hbr n]
    · linarith [hbr n]
  · refine Eventually.of_forall fun n => ?_
    have h := IsUltrametricDist.norm_add_le_max (c - b n) (b n)
    rw [sub_add_cancel, norm_sub_rev] at h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases le_max_iff.1 h with h' | h'
    · linarith
    · linarith [hb1 n]

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UltralimitExtension
