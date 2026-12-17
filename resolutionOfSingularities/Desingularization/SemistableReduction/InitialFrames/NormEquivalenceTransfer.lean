import Desingularization.SemistableReduction.InitialFrames.OrthogonalWithConstant
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
open UniformSpace

theorem isUltrametricDist_completion (H : Type u) [NormedField H] [IsUltrametricDist H] :
    IsUltrametricDist (Completion H) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (continuous_fst.add continuous_snd).norm (continuous_fst.norm.max continuous_snd.norm)
  | ih a b =>
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma norm_sum_mul_map_le_mul {K₀ : Type u} [NormedField K₀] (ψ : K₀ →+* F) (hψ : ∀ y, ‖ψ y‖ = ‖y‖) {r : ℕ}
    (u : Fin r → F) (z : Fin r → K₀) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hu : ∀ s, ‖u s‖ ≤ δ)
    (hz : ∀ s, ‖z s‖ ≤ B) : ‖∑ s, u s * ψ (z s)‖ ≤ δ * B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hδ hB) fun s _ => by
    rw [norm_mul, hψ]; exact mul_le_mul (hu s) (hz s) (norm_nonneg _) hδ

lemma sum_mul_map_eq_sum_mul_sum {K₀ : Type u} [NormedField K₀] (ψ : K₀ →+* F) {r m : ℕ} (c : Fin r → F) (e : Fin m → F)
    (A : Fin m → Fin r → F) (hcA : ∀ s, c s = ∑ i, e i * A i s) (z : Fin r → K₀) :
    ∑ s, c s * ψ (z s) = ∑ i, e i * ∑ s, A i s * ψ (z s) := by
  simp_rw [hcA, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

lemma le_of_forall_mul_le_of_lt_one {N ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ α : ℝ, 0 < α → α < 1 → α * N ≤ ρ) : N ≤ ρ := by
  by_contra hN; push Not at hN
  have hN0 : 0 < N := lt_of_le_of_lt hρ hN
  have h1 := h ((ρ + N) / (2 * N)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have : (ρ + N) / (2 * N) * N = (ρ + N) / 2 := by field_simp
  rw [this] at h1; linarith

lemma forall_norm_sum_mul_map_le_of_isometry {K₀ : Type u} [NormedField K₀] (ψ : K₀ →+* F) (hψ : ∀ y, ‖ψ y‖ = ‖y‖) {ι : Type} {r : ℕ}
    (x x' : ι → Fin r → K₀) (C : ℝ) (hC : ∀ I s, ‖x I s‖ ≤ C ∧ ‖x' I s‖ ≤ C)
    (hyp : ∀ (c : Fin r → K₀) (ρ : ℝ), (∀ I, ‖∑ s, c s * x I s‖ ≤ ρ) → ∀ I, ‖∑ s, c s * x' I s‖ ≤ ρ)
    (c : Fin r → F) (ρ : ℝ) (hc : ∀ I, ‖∑ s, c s * ψ (x I s)‖ ≤ ρ) :
    ∀ I, ‖∑ s, c s * ψ (x' I s)‖ ≤ ρ := by
  set K₁ := ψ.fieldRange.topologicalClosure
  have hK : IsClosed (K₁ : Set F) := Subfield.isClosed_topologicalClosure _
  set B := |C|
  have hB : 0 ≤ B := abs_nonneg C
  have hx : ∀ I s, ‖x I s‖ ≤ B := fun I s => (hC I s).1.trans (le_abs_self C)
  have hx' : ∀ I s, ‖x' I s‖ ≤ B := fun I s => (hC I s).2.trans (le_abs_self C)
  have hmem : ∀ y, ψ y ∈ K₁ := fun y => Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have hA : ∀ d : Fin r → F, (∀ s, d s ∈ K₁) → ∀ ρ : ℝ, (∀ I, ‖∑ s, d s * ψ (x I s)‖ ≤ ρ) →
      ∀ I, ‖∑ s, d s * ψ (x' I s)‖ ≤ ρ := by
    intro d hd ρ hρ I0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := ε / 2 / (B + 1)
    have hδ : 0 < δ := by positivity
    have hδB : δ * B ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have happ : ∀ s, ∃ y, dist (d s) (ψ y) < δ := fun s => by
      obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.1 (hd s) δ hδ
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hb
      exact ⟨y, hdb⟩
    choose c0 hc0 using happ
    have hn : ∀ s, ‖ψ (c0 s) - d s‖ ≤ δ := fun s => by rw [← dist_eq_norm, dist_comm]; exact (hc0 s).le
    have hn' : ∀ s, ‖d s - ψ (c0 s)‖ ≤ δ := fun s => by rw [← dist_eq_norm]; exact (hc0 s).le
    have hsplit : ∀ (z : Fin r → K₀) (u u' : Fin r → F), ∑ s, u s * ψ (z s) =
        ∑ s, u' s * ψ (z s) + ∑ s, (u s - u' s) * ψ (z s) := fun z u u' => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    have hnorm : ∀ z : Fin r → K₀, ‖∑ s, c0 s * z s‖ = ‖∑ s, ψ (c0 s) * ψ (z s)‖ := fun z => by
      rw [← hψ]; simp [map_sum, map_mul]
    have h1 : ∀ I, ‖∑ s, c0 s * x I s‖ ≤ ρ + ε / 2 := fun I => by
      rw [hnorm, hsplit (x I) _ d]
      refine (norm_add_le _ _).trans (add_le_add (hρ I) ?_)
      exact (norm_sum_mul_map_le_mul ψ hψ _ _ hδ.le hB hn (hx I)).trans hδB
    have h2 := hyp c0 (ρ + ε / 2) h1 I0
    rw [hnorm] at h2
    rw [hsplit (x' I0) _ (fun s => ψ (c0 s))]
    refine (norm_add_le _ _).trans ?_
    have := (norm_sum_mul_map_le_mul ψ hψ _ _ hδ.le hB hn' (hx' I0)).trans hδB
    linarith
  intro I0
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hc I0)
  refine le_of_forall_mul_le_of_lt_one hρ fun α hα hα1 => ?_
  obtain ⟨m, e, A, hAK, hcA, he⟩ := exists_isOrthogonalWithConstant_decomposition K₁ hK r c α hα hα1
  have hyK : ∀ (z : Fin r → K₀) i, ∑ s, A i s * ψ (z s) ∈ K₁ := fun z i =>
    K₁.sum_mem fun s _ => K₁.mul_mem (hAK i s) (hmem _)
  have hbd : ∀ i, ‖e i‖ * ‖∑ s, A i s * ψ (x' I0 s)‖ ≤ ρ / α := by
    intro i
    by_cases hei : e i = 0
    · simp [hei]; positivity
    · have hpos : 0 < α * ‖e i‖ := mul_pos hα (norm_pos_iff.2 hei)
      have hy : ∀ I, ‖∑ s, A i s * ψ (x I s)‖ ≤ ρ / (α * ‖e i‖) := fun I => by
        rw [le_div_iff₀ hpos]
        have := he _ (fun i => hyK (x I) i) i
        rw [← sum_mul_map_eq_sum_mul_sum ψ c e A hcA] at this
        nlinarith [hc I]
      have := hA (A i) (hAK i) _ hy I0
      rw [le_div_iff₀ hα]
      rw [le_div_iff₀ hpos] at this
      nlinarith
  rw [sum_mul_map_eq_sum_mul_sum ψ c e A hcA, mul_comm, ← le_div_iff₀ hα]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by
    rw [norm_mul]; exact hbd i

end

theorem normEquivalenceTransferOfBounded : NormEquivalenceTransferOfBounded.{u} := by
  intro K₀ H _ _ _ φ ι r x x' C hφ hC hyp c ρ
  have := isUltrametricDist_completion H
  set ψ : K₀ →+* Completion H := (Completion.coeRingHom : H →+* Completion H).comp φ
  have hψ : ∀ y, ‖ψ y‖ = ‖y‖ := fun y => by
    show ‖((φ y : H) : Completion H)‖ = _
    rw [Completion.norm_coe, hφ]
  have hn : ∀ z : ι → Fin r → K₀, ∀ I, ‖∑ s, c s * φ (z I s)‖ = ‖∑ s, (c s : Completion H) * ψ (z I s)‖ :=
    fun z I => by
      have e : Completion.coeRingHom (∑ s, c s * φ (z I s)) = ∑ s, (c s : Completion H) * ψ (z I s) := by
        rw [map_sum]; simp only [map_mul]; rfl
      rw [← Completion.norm_coe]; exact congrArg norm e
  simp_rw [hn]
  exact ⟨forall_norm_sum_mul_map_le_of_isometry ψ hψ x x' C hC (fun c ρ h => (hyp c ρ).1 h) _ ρ,
    forall_norm_sum_mul_map_le_of_isometry ψ hψ x' x C (fun I s => (hC I s).symm) (fun c ρ h => (hyp c ρ).2 h) _ ρ⟩

end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
