import Desingularization.SemistableReduction.LevelSubgroups.BaseFiberDecomposition
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

abbrev valueSubring (η : K →ₐ[k] P) : Subring P := (η : K →+* P).range

lemma isIsometricOnCombinations_of_model {S : PowerSeriesModel p η t j} {K' : Subfield P} (dd : K' →+* K')
    (h3 : ∀ (r : ℕ) (c : Fin r → K') (h : Fin r → S.M),
      ‖∑ s, (dd (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖) :
    IsIsometricOnCombinations (L := valueSubring η) dd := by
  intro ι _ c g
  classical
  have hg : ∀ i, ∃ h : K, η h = (g i : P) := fun i => by
    obtain ⟨h, hh⟩ := (g i).2
    exact ⟨h, hh⟩
  choose h hh using hg
  have hq : p ^ S.a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set e := (Fintype.equivFin ι).symm
  have hpow : ∀ (c' : ι → K'), (∑ i, (c' i : P) * g i) ^ p ^ S.a =
      ∑ s : Fin (Fintype.card ι), (((c' (e s)) ^ p ^ S.a : K') : P) * η (h (e s)) ^ p ^ S.a := by
    intro c'
    rw [sum_pow_char_pow, ← e.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow, ← hh]
    push_cast
    rfl
  have e1 := congrArg norm (hpow (fun i => dd (c i)))
  have e2 := congrArg norm (hpow c)
  rw [norm_pow] at e1 e2
  have h3' := h3 _ (fun s => c (e s) ^ p ^ S.a) (fun s => ⟨h (e s) ^ p ^ S.a, S.pow_mem _⟩)
  simp only [map_pow] at h3'
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hq, e1, e2]
  exact h3'

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
