import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightOfPieceElements
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousPullbackSpan
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [FaithfulSMul k K'']
  [Algebra K' K''] [IsScalarTower k K' K'']

theorem mem_span_piece_of_hasWeight (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) {l : ℕ} {G : TorusGrading k K'' (l + 1)} {T : K''}
    (hpc : ∀ d w x, x ∈ G.pc (Fin.snoc d w) → HasWeight (K' := K') T w x)
    (hT : Transcendental K' T) {A R₁ : Subalgebra k K''} (hA : G.IsHomogeneous A) (hR : R₁ ∈ spec A) (w : ℤ)
    {f : K''} (hfR : f ∈ R₁) (hf : HasWeight (K' := K') T w f) :
    f ∈ Submodule.span R₁ {h | h ∈ R₁ ∧ ∃ d : Fin l → ℤ, h ∈ G.pc (Fin.snoc d w)} := by
  classical
  have hT0 := TranscendentalLastCoordinate.ne_zero_of_transcendental hT
  obtain ⟨hloc, hAR, hfrac⟩ := hB.spec_iff.mp hR
  obtain ⟨a, haA, b, hbA, hbU, rfl⟩ := hfrac _ hfR
  obtain ⟨sa, ca, hca, hasum⟩ := hG.decomp hA haA
  obtain ⟨sb, cb, hcb, hbsum⟩ := hG.decomp hA hbA
  set J : Finset ℤ := sb.image (fun e => e (Fin.last l)) ∪ sa.image (fun e => e (Fin.last l) - w) with hJ
  set bj : ℤ → K'' := fun j => ∑ e ∈ sb with e (Fin.last l) = j, cb e with hbj
  set aj : ℤ → K'' := fun j => ∑ e ∈ sa with e (Fin.last l) - w = j, ca e with haj
  have hb_eq : b = ∑ j ∈ J, bj j := by
    rw [hbsum]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun e he => Finset.mem_union_left _ (Finset.mem_image_of_mem (fun e => e (Fin.last l)) he)) _).symm
  have ha_eq : a = ∑ j ∈ J, aj j := by
    rw [hasum]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun e he => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e => e (Fin.last l) - w) he)) _).symm
  have hwb : ∀ j, HasWeight (K' := K') T j (bj j) := fun j => TranscendentalLastCoordinate.hasWeight_sum _ _ (fun e he => by
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := hasWeight_last_of_mem_piece hpc (hcb e).1
    rwa [h1] at h2)
  have hwa : ∀ j, HasWeight (K' := K') T (j + w) (aj j) := fun j => TranscendentalLastCoordinate.hasWeight_sum _ _ (fun e he => by
    have h1 : e (Fin.last l) = j + w := by have := (Finset.mem_filter.mp he).2; omega
    have h2 := hasWeight_last_of_mem_piece hpc (hca e).1
    rwa [h1] at h2)
  have hb0 : b ≠ 0 := hbU.2.1
  have hsum0 : ∑ j ∈ J, (a / b * bj j - aj j) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hb_eq, ← ha_eq, div_mul_cancel₀ a hb0, sub_self]
  have hterm := TranscendentalLastCoordinate.eq_zero_of_sum_eq_zero_of_hasWeight hT J (fun j => j + w) (fun i _ j _ h => by simpa using h)
    (fun j => a / b * bj j - aj j)
    (fun j _ => TranscendentalLastCoordinate.hasWeight_sub (by have := TranscendentalLastCoordinate.hasWeight_mul hT0 hf (hwb j); rwa [add_comm] at this) (hwa j)) hsum0
  have hbjR : ∀ j, bj j ∈ R₁ := fun j => Subalgebra.sum_mem _ (fun e _ => hAR (hcb e).2)
  obtain ⟨j, hjJ, hju⟩ := TranscendentalLastCoordinate.exists_isUnitIn_of_isUnitIn_sum hB hloc J bj (fun j _ => hbjR j) (hb_eq ▸ hbU)
  obtain ⟨e₀, he₀, hu₀⟩ := TranscendentalLastCoordinate.exists_isUnitIn_of_isUnitIn_sum hB hloc (sb.filter (fun e => e (Fin.last l) = j)) cb
    (fun e _ => hAR (hcb e).2) hju
  have hLe₀ : e₀ (Fin.last l) = j := (Finset.mem_filter.mp he₀).2
  have hfj : a / b = aj j / bj j := by
    rw [eq_div_iff hju.2.1]; exact sub_eq_zero.mp (hterm j hjJ)
  rw [hfj]
  have hc0 : cb e₀ ≠ 0 := hu₀.2.1
  have hexp : aj j / bj j = ∑ e ∈ sa with e (Fin.last l) - w = j, (cb e₀ / bj j) * (ca e / cb e₀) := by
    rw [haj]; dsimp only; rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    field_simp
  rw [hexp]
  refine Submodule.sum_mem _ (fun e he => ?_)
  have hcoef : cb e₀ / bj j ∈ R₁ := by rw [div_eq_mul_inv]; exact mul_mem (hAR (hcb e₀).2) hju.2.2
  have hgen : ca e / cb e₀ ∈ {h | h ∈ R₁ ∧ ∃ d : Fin l → ℤ, h ∈ G.pc (Fin.snoc d w)} := by
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem (hAR (hca e).2) hu₀.2.2, Fin.init (e - e₀), ?_⟩
    have hL' : (e - e₀) (Fin.last l) = w := by
      have := (Finset.mem_filter.mp he).2
      simp only [Pi.sub_apply]; omega
    rw [← hL', Fin.snoc_init_self, sub_eq_add_neg, div_eq_mul_inv]
    exact G.mul _ _ _ _ (hca e).1 (G.inv _ _ (hcb e₀).1)
  exact Submodule.smul_mem _ (⟨_, hcoef⟩ : R₁) (Submodule.subset_span hgen)

theorem weightIdeal_eq_weightIdeal_of_isHomogeneous (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) {l : ℕ} {G : TorusGrading k K'' (l + 1)} {T : K''}
    (hpc : ∀ d w x, x ∈ G.pc (Fin.snoc d w) → HasWeight (K' := K') T w x)
    (hT : Transcendental K' T) {A R₁ : Subalgebra k K''} (hA : G.IsHomogeneous A) (hR : R₁ ∈ spec A) (w : ℤ) :
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdeal G w R₁ = weightIdeal (K' := K') T w R₁ := by
  apply Set.Subset.antisymm
  · intro x hx
    refine Submodule.span_mono ?_ hx
    rintro f ⟨hfR, d, hd⟩
    exact ⟨hfR, hpc _ _ _ hd⟩
  · intro x hx
    refine (Submodule.span_le.mpr ?_) hx
    rintro f ⟨hfR, hf⟩
    exact mem_span_piece_of_hasWeight hB hG hpc hT hA hR w hfR hf

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousPullbackSpan
