import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LocalizationAtContraction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters.NormalizationLocalization

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_normalization (B : Subalgebra k K) : B ≤ normalization B := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral B x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))

theorem normalization_mono {B B' : Subalgebra k K} (h : B ≤ B') : normalization B ≤ normalization B' :=
  normalization_le_of_integral_mem (h.trans (le_normalization B')) (mem_normalization_of_isIntegral B')

theorem div_pow_mem_of_mem_span_pow (R B : Subalgebra k K) (hRB : R ≤ B) (I : Set K) (j : K)
    (hI : ∀ f ∈ I, f / j ∈ B) (n : ℕ) :
    ∀ g ∈ (Submodule.span R I) ^ n, g / j ^ n ∈ B := by
  induction n with
  | zero =>
    intro g hg
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hg
    simpa using hRB y.2
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro m hm s hs
      have h1 := ih m hm
      have h2 : s / j ∈ B := by
        refine Submodule.span_induction (p := fun s _ => s / j ∈ B) (fun f hf => hI f hf)
          (by simp) (fun x y _ _ hx hy => by rw [add_div]; exact B.add_mem hx hy) (fun r x _ hx => ?_) hs
        show (r : K) * x / j ∈ B
        rw [mul_div_assoc]; exact B.mul_mem (hRB r.2) hx
      have : m * s / j ^ (n + 1) = (m / j ^ n) * (s / j) := by rw [pow_succ, mul_div_mul_comm]
      rw [this]; exact B.mul_mem h1 h2
    · intro x y hx hy; rw [add_div]; exact B.add_mem hx hy

end

theorem normalizedBlowup_subset_normalizedBlowup_idealPow (k K : Type u) [CommRing k] [Field K] [Algebra k K] (W : PointSpace k K) (J : IdealSheaf k K) (D : ℕ)
    (hD : 1 ≤ D) : normalizedBlowup W J ⊆ normalizedBlowup W (idealPow J D) := by
  intro R' hR'
  obtain ⟨R, hRW, j, hj, hj0, A, hA, hspec, hdom⟩ := hR'
  have hjD : j ^ D ∈ idealPow J D R := by
    show j ^ D ∈ ((Submodule.span R (J R)) ^ D : Submodule R K)
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hj) D
  refine ⟨R, hRW, j ^ D, hjD, pow_ne_zero _ hj0, _, rfl, ?_, hdom⟩
  set B := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)
  set B₁ := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j ^ D) '' idealPow J D R)
  have hRB : R ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have h1 : B₁ ≤ B := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨g, hg, rfl⟩)
    · exact hRB hx
    · exact div_pow_mem_of_mem_span_pow R B hRB (J R) j (fun f hf => Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)) D g hg
  have h2 : B ≤ normalization B₁ := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact le_normalization B₁ (Algebra.subset_adjoin (Or.inl hx))
    · apply Algebra.subset_adjoin
      show IsIntegral B₁ (f / j)
      apply IsIntegral.of_pow (n := D) (by omega)
      have hm : (f / j) ^ D ∈ B₁ := by
        rw [div_pow]
        refine Algebra.subset_adjoin (Or.inr ⟨f ^ D, ?_, rfl⟩)
        show f ^ D ∈ ((Submodule.span R (J R)) ^ D : Submodule R K)
        exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) D
      exact isIntegral_algebraMap (x := (⟨_, hm⟩ : B₁))
  have heq : normalization B₁ = A := by
    rw [hA]
    exact le_antisymm (normalization_mono h1) (normalization_le_of_integral_mem h2 (mem_normalization_of_isIntegral B₁))
  rw [heq]; exact hspec

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem localSeminorm_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem mem_and_localSeminorm_le_pow_of_mem_span_pow (w : LocalSeminorm k K) (R : Subalgebra k K) (hC : w.IsCentredAt R) (I : Set K) (hI : I ⊆ (R : Set K))
    (M : ℝ) (hM : 0 ≤ M) (hIM : ∀ f ∈ I, w.v f ≤ M) (n : ℕ) :
    ∀ g ∈ (Submodule.span R I) ^ n, g ∈ R ∧ w.v g ≤ M ^ n := by
  have hS : ∀ s ∈ Submodule.span R I, s ∈ R ∧ w.v s ≤ M := by
    intro s hs
    refine Submodule.span_induction (p := fun s _ => s ∈ R ∧ w.v s ≤ M) (fun f hf => ⟨hI hf, hIM f hf⟩)
      ⟨R.zero_mem, by rw [localSeminorm_zero w]; exact hM⟩ (fun x y _ _ hx hy => ⟨R.add_mem hx.1 hy.1,
        (w.add x (hC.1 hx.1) y (hC.1 hy.1)).trans (max_le hx.2 hy.2)⟩) (fun r x _ hx => ?_) hs
    show (r : K) * x ∈ R ∧ w.v ((r : K) * x) ≤ M
    refine ⟨R.mul_mem r.2 hx.1, ?_⟩
    rw [w.mul _ (hC.1 r.2) _ (hC.1 hx.1)]
    calc w.v r * w.v x ≤ 1 * M := mul_le_mul ((hC.2 _ r.2).1) hx.2 (w.nonneg _) zero_le_one
      _ = M := one_mul M
  induction n with
  | zero =>
    intro g hg
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hg
    exact ⟨y.2, by simpa using (hC.2 _ y.2).1⟩
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on (C := fun g => g ∈ R ∧ w.v g ≤ M ^ (n + 1)) hg ?_ ?_
    · intro m hm s hs
      obtain ⟨h1, h2⟩ := ih m hm
      obtain ⟨h3, h4⟩ := hS s hs
      refine ⟨R.mul_mem h1 h3, ?_⟩
      rw [w.mul _ (hC.1 h1) _ (hC.1 h3), pow_succ]
      exact mul_le_mul h2 h4 (w.nonneg _) (pow_nonneg hM n)
    · intro x y hx hy
      exact ⟨R.add_mem hx.1 hy.1, (w.add x (hC.1 hx.1) y (hC.1 hy.1)).trans (max_le hx.2 hy.2)⟩

theorem localSeminorm_pow (w : LocalSeminorm k K) {f : K} (hf : f ∈ w.R) (n : ℕ) : w.v (f ^ n) = w.v f ^ n := by
  induction n with
  | zero => simpa using w.one
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hf n) _ hf, ih, pow_succ]

end

theorem idealNorm_idealPow (k K : Type u) [CommRing k] [Field K] [Algebra k K] (W : PointSpace k K) (J : IdealSheaf k K) (w : LocalSeminorm k K)
    (D : ℕ) (hD : 1 ≤ D) (hJ : ∀ R ∈ W, w.IsCentredAt R → J R ⊆ (R : Set K)) : idealNorm W (idealPow J D) w = idealNorm W J w ^ D := by
  unfold idealNorm
  set T := {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ J R, t = w.v f}
  set TD := {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ idealPow J D R, t = w.v f}
  set M := sSup T
  have hT1 : ∀ t ∈ T, t ≤ 1 := by
    rintro t ⟨R, hR, hC, f, hf, rfl⟩; exact (hC.2 f (hJ R hR hC hf)).1
  have hbT : BddAbove T := ⟨1, hT1⟩
  have hM : 0 ≤ M := Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)
  have hTD : ∀ t ∈ TD, t ≤ M ^ D := by
    rintro t ⟨R, hR, hC, g, hg, rfl⟩
    exact (mem_and_localSeminorm_le_pow_of_mem_span_pow w R hC (J R) (hJ R hR hC) M hM
      (fun f hf => le_csSup hbT ⟨R, hR, hC, f, hf, rfl⟩) D g hg).2
  have hN : 0 ≤ sSup TD := Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)
  refine le_antisymm (Real.sSup_le hTD (pow_nonneg hM D)) ?_
  rcases Set.eq_empty_or_nonempty T with hE | hne
  · rw [show M = 0 by simp [M, hE], zero_pow (by omega)]; exact hN
  · have hD0 : D ≠ 0 := by omega
    set r := sSup TD ^ ((D : ℝ)⁻¹)
    have hr : 0 ≤ r := Real.rpow_nonneg hN _
    have hMr : M ≤ r := by
      refine csSup_le hne ?_
      rintro t ⟨R, hR, hC, f, hf, rfl⟩
      rw [← pow_le_pow_iff_left₀ (w.nonneg f) hr hD0, Real.rpow_inv_natCast_pow hN hD0]
      refine le_csSup ⟨M ^ D, hTD⟩ ⟨R, hR, hC, f ^ D, ?_, (localSeminorm_pow w (hC.1 (hJ R hR hC hf)) D).symm⟩
      show f ^ D ∈ ((Submodule.span R (J R)) ^ D : Submodule R K)
      exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) D
    calc M ^ D ≤ r ^ D := pow_le_pow_left₀ hM hMr D
      _ = sSup TD := Real.rpow_inv_natCast_pow hN hD0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
