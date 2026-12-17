import Desingularization.SemistableReduction.SncBlowups.ResidueCoeffVector
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_residueImage {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R : Subalgebra k K} {x : K} (hx : x ∈ ξ)
    (hxR : x ∈ R) : ρ ⟨x, hx⟩ ∈ residueImage ρ R :=
  Subalgebra.mem_map.2 ⟨⟨x, hx⟩, hxR, rfl⟩

theorem mul_mem_nonUnits {ξ : Subalgebra k K} {b f : K} (hb : b ∈ ξ) (hf : f ∈ Desingularization.LogRegularModels.nonUnits ξ) : b * f ∈ Desingularization.LogRegularModels.nonUnits ξ := by
  refine ⟨ξ.mul_mem hb hf.1, fun ⟨_, hne, hinv⟩ => hf.2 ⟨hf.1, right_ne_zero_of_mul hne, ?_⟩⟩
  have hb0 : b ≠ 0 := left_ne_zero_of_mul hne
  have : f⁻¹ = b * (b * f)⁻¹ := by field_simp
  rw [this]; exact ξ.mul_mem hb hinv

theorem exists_isUnitIn_mul_mem_closureIdeal {ξ O R : Subalgebra k K} (hOξ : O ≤ ξ) (hR : IsLocalizationOf O R) (hRξ : R ≤ ξ) {f : K}
    (hf : f ∈ closureIdeal ξ R) : ∃ b ∈ O, Desingularization.LogRegularModels.IsUnitIn R b ∧ b * f ∈ closureIdeal ξ O := by
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hR.2 f hf.1
  refine ⟨b, hb, hbu, ?_⟩
  have e : b * (a / b) = a := mul_div_cancel₀ _ hbu.2.1
  refine ⟨by rw [e]; exact ha, fun _ => ?_⟩
  exact mul_mem_nonUnits (hOξ hb) (hf.2 hRξ)

theorem isLocalizationOf_self (O : Subalgebra k K) : IsLocalizationOf O O :=
  ⟨le_rfl, fun x hx => ⟨x, hx, 1, O.one_mem, ⟨O.one_mem, one_ne_zero, by simp [O.one_mem]⟩, by simp⟩⟩

theorem conormalMinors_mono {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {c : ℕ} (y : Fin c → K) {I J : Set K}
    (h : I ⊆ J) : conormalMinors ρ y I ⊆ conormalMinors ρ y J :=
  fun _ ⟨f, a, hfa, e⟩ => ⟨f, a, fun i => ⟨h (hfa i).1, (hfa i).2⟩, e⟩

theorem closureIdeal_mono {ξ O R : Subalgebra k K} (hOR : O ≤ R) : closureIdeal ξ O ⊆ closureIdeal ξ R :=
  fun _ hf => ⟨hOR hf.1, fun hRξ => hf.2 (hOR.trans hRξ)⟩

theorem exists_finite_spanning_conormalMinors (hB : SubalgebraSpectrumProperties k) {ξ O : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {c : ℕ} {y : Fin c → K}
    (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGeneratingSystem ξ y) (hOξ : O ≤ ξ) (hO : IsNoetherianRing O) :
    ∃ D : Set K', D.Finite ∧ D ⊆ conormalMinors ρ y (closureIdeal ξ O) ∧ ∀ (R : Subalgebra k K) (R' : Subalgebra k K'),
      IsLocalizationOf O R → R ≤ ξ → residueImage ρ R ≤ R' → conormalMinors ρ y (closureIdeal ξ R) ⊆ Desingularization.LogRegularModels.spanIn R' D := by
  classical
  obtain ⟨T, hTsub, hTfin, hTspan⟩ := hB.fin_span hO (fun x hx => hx.1 : closureIdeal ξ O ⊆ O)
  have := hTfin.fintype
  have hTn : ∀ j : T, (j : K) ∈ Desingularization.LogRegularModels.nonUnits ξ := fun j => (hTsub j.2).2 hOξ
  choose A hA using fun j : T => exists_isResidueCoeffVector ρ hy (hTn j)
  refine ⟨Set.range fun σ : Fin c → T => (Matrix.of fun i => A (σ i)).det, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨σ, rfl⟩
    exact ⟨fun i => σ i, fun i => A (σ i), fun i => ⟨hTsub (σ i).2, hA _⟩, rfl⟩
  · intro R R' hR hRξ hRR'
    refine conormalMinors_subset_spanIn_det hρ hy (S := R') (fun j : T => (j : K)) A hA ?_
    intro f hf
    obtain ⟨b, _, hbu, hbf⟩ := exists_isUnitIn_mul_mem_closureIdeal hOξ hR hRξ hf
    have hmem : b * f ∈ Submodule.span O (Set.range fun j : T => (j : K)) := by
      rw [Subtype.range_coe]
      have := Submodule.subset_span (R := O) hbf
      unfold Desingularization.LogRegularModels.spanIn at hTspan
      rw [← hTspan] at this
      exact this
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hmem
    refine ⟨fun j => ⟨(g j : K) * b⁻¹, ξ.mul_mem (hOξ (g j).2) (hRξ hbu.2.2)⟩,
      fun j => hRR' (mem_residueImage _ _ (R.mul_mem (hR.1 (g j).2) hbu.2.2)), ?_⟩
    have hb0 := hbu.2.1
    calc f = b⁻¹ * (b * f) := by field_simp
      _ = _ := by
        rw [← hg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Subalgebra.smul_def, smul_eq_mul]
        ring

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mulInvIdeal_conormalMinors_eq_spanIn (hB : SubalgebraSpectrumProperties k) {ξ O : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {c : ℕ} {y : Fin c → K}
    (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGeneratingSystem ξ y) (hOξ : O ≤ ξ) (hO : IsNoetherianRing O) {N : Subalgebra k K'}
    (hN : residueImage ρ O ≤ N) {R : Subalgebra k K} (hR : IsLocalizationOf O R) (hRξ : R ≤ ξ) {R' : Subalgebra k K'}
    (hR' : IsLocalizationOf N R') (hRR' : residueImage ρ R ≤ R') :
    mulInvIdeal R' (conormalMinors ρ y (closureIdeal ξ R)) = Desingularization.LogRegularModels.spanIn R' (mulInvIdeal N (conormalMinors ρ y (closureIdeal ξ O))) := by
  obtain ⟨D, hDf, hDsub, hD⟩ := exists_finite_spanning_conormalMinors hB hρ hy hOξ hO
  rw [mulInvIdeal_congr (S := R') (hD R R' hR hRξ hRR')
      (fun δ hδ => Submodule.subset_span (conormalMinors_mono ρ y (closureIdeal_mono hR.1) (hDsub hδ))),
    mulInvIdeal_eq_spanIn_of_isLocalizationOf hR' hDf,
    mulInvIdeal_congr (S := N) (fun δ hδ => Submodule.subset_span (hDsub hδ)) (hD O N (isLocalizationOf_self O) hOξ hN)]

theorem exists_ne_zero_mem_mulInvIdeal_conormalMinors (hB : SubalgebraSpectrumProperties k) {ξ O : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {c : ℕ} {y : Fin c → K}
    (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGeneratingSystem ξ y) (hOξ : O ≤ ξ) (hO : IsNoetherianRing O) (hξO : IsLocalizationOf O ξ)
    {N : Subalgebra k K'} (hN : residueImage ρ O ≤ N) (hfrac : ∀ x : K', ∃ a ∈ N, ∃ b ∈ N, b ≠ 0 ∧ x = a / b) :
    ∃ x ∈ mulInvIdeal N (conormalMinors ρ y (closureIdeal ξ O)), x ≠ 0 := by
  classical
  obtain ⟨D, hDf, -, hD⟩ := exists_finite_spanning_conormalMinors hB hρ hy hOξ hO
  obtain ⟨t, rfl⟩ := hDf.exists_finset_coe
  obtain ⟨β, -, hβ0, hβ⟩ := exists_common_denominator hfrac t
  have hz : ∀ δ ∈ conormalMinors ρ y (closureIdeal ξ O), β * δ ∈ N := fun δ hδ =>
    mul_mem_of_mem_spanIn hβ δ (hD O N (isLocalizationOf_self O) hOξ hN hδ)
  have hyl : ∀ l, y l ∈ Desingularization.LogRegularModels.nonUnits ξ := fun l => MulInvIdealMinorsHasCoeffs.mem_nonUnits hy.1 l
  choose a ha b hb hbu hab using fun l => hξO.2 (y l) (hyl l).1
  have hδ₀ : (Matrix.diagonal fun l => ρ ⟨b l, hOξ (hb l)⟩).det ∈ conormalMinors ρ y (closureIdeal ξ O) := by
    refine ⟨fun l => b l * y l, fun i => Pi.single i (ρ ⟨b i, hOξ (hb i)⟩), fun i => ⟨?_, ?_⟩, ?_⟩
    · refine ⟨?_, fun _ => mul_mem_nonUnits (hOξ (hb i)) (hyl i)⟩
      show b i * y i ∈ O
      rw [hab i, mul_div_cancel₀ _ (hbu i).2.1]; exact ha i
    · refine ⟨Pi.single i ⟨b i, hOξ (hb i)⟩, ?_, fun l => ?_⟩
      · rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
        simp
      · by_cases h : l = i
        · subst h; simp
        · simp [h]
    · congr 1; ext i l
      by_cases h : i = l
      · subst h; simp
      · simp [h, Ne.symm h]
  refine ⟨_, Submodule.subset_span ⟨_, hδ₀, β, hz, rfl⟩, mul_ne_zero hβ0 ?_⟩
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun l _ h0 => ((hρ.2 _).1 h0) (hbu l)

theorem det_mem {S : Subalgebra k K'} {c : ℕ} (M : Matrix (Fin c) (Fin c) K') (h : ∀ i j, M i j ∈ S) :
    M.det ∈ S := by
  rw [Matrix.det_apply]
  exact Subalgebra.sum_mem _ fun σ _ => by
    rw [Units.smul_def]; exact zsmul_mem (Subalgebra.prod_mem _ fun i _ => h _ _) _

end
end Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction
