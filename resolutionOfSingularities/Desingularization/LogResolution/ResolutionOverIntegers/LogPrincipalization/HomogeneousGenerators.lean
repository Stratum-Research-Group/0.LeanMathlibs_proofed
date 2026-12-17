import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FiniteChartCover
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ExistsClosedEmbeddingIntoAmbient
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_of_isUnitIn_mul {R : Subalgebra k K} {x y : K} (h : IsUnitIn R (x * y)) (hx : x ∈ R) (hy : y ∈ R) : IsUnitIn R x := by
  obtain ⟨-, h0, hi⟩ := h
  refine ⟨hx, left_ne_zero_of_mul h0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
    field_simp
  rw [this]; exact R.mul_mem hy hi

theorem mem_spec_away_of_isUnitIn_pow_mul (hB : ChartAxioms k) {X : PointSpace k K} {N : ℕ} {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0)
    (hXo : IsOpenSubspace X (projectiveClosure (k := k) s)) {a a' : Fin (N + 1)} {f : K} (hf : f ∈ projectiveChart (k := k) s a)
    (hf0 : f ≠ 0) {E : ℕ} (hE : (s a / s a') ^ E * f ∈ projectiveChart (k := k) s a') {R : Subalgebra k K}
    (hRX : R ∈ X) (hloc : IsLocalSubalgebra R) (hC' : projectiveChart (k := k) s a' ≤ R)
    (hU : IsUnitIn R ((s a / s a') ^ (E + 1) * f)) : R ∈ spec (away (projectiveChart (k := k) s a) f) := by
  have hw : s a / s a' ∈ R := hC' (div_mem_projectiveChart s a' a)
  have hwE : (s a / s a') ^ E * f ∈ R := hC' hE
  have heq : (s a / s a') ^ (E + 1) * f = (s a / s a') * ((s a / s a') ^ E * f) := by ring
  rw [heq] at hU
  have hwU := isUnitIn_of_isUnitIn_mul hU hw hwE
  have hfU := isUnitIn_of_isUnitIn_mul (by rw [mul_comm] at hU; exact hU) hwE hw
  have hw0 : s a / s a' ≠ 0 := div_ne_zero (hs a) (hs a')
  have hCa : projectiveChart (k := k) s a ≤ R := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    have : s i / s a = (s i / s a') * (s a / s a')⁻¹ := by field_simp [hs a, hs a']
    simp only; rw [this]
    exact R.mul_mem (hC' (div_mem_projectiveChart s a' i)) hwU.2.2
  have hfi : f⁻¹ ∈ R := by
    have : f⁻¹ = (s a / s a') ^ E * ((s a / s a') ^ E * f)⁻¹ := by field_simp
    rw [this]; exact R.mul_mem (R.pow_mem hw _) hfU.2.2
  have hle := away_le hCa hfi
  obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := hB.centre hloc hle
  obtain ⟨O, hO, hOR⟩ := hB.val_ex hloc
  have hR0P : R0 ∈ projectiveClosure (k := k) s := spec_projectiveChart_subset s a (spec_away_subset hB hf hf0 hR0)
  have := eq_of_dominates_of_mem_projectiveClosure hB hs (hXo.1 hRX) hR0P hO hOR (dominates_trans hOR hdom)
  rw [this]; exact hR0

theorem exists_pow_mul_mem_spanIn_away (hB : ChartAxioms k) {X : PointSpace k K} {J : IdealSheaf k K} {N : ℕ} {s : Fin (N + 1) → K}
    (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace X (projectiveClosure (k := k) s)) {τ τ' : Fin (N + 1) × K × Set K}
    (hτ : IsChartGeneratedBy s X J τ) (hτ' : IsChartGeneratedBy s X J τ') {E : ℕ}
    (hE : (s τ.1 / s τ'.1) ^ E * τ.2.1 ∈ projectiveChart (k := k) s τ'.1) {σ : K} (hσ : σ ∈ τ.2.2) :
    ∃ n, ∀ m ≥ n, ((s τ.1 / s τ'.1) ^ (E + 1) * τ.2.1) ^ m * σ ∈
      spanIn (away (projectiveChart (k := k) s τ'.1) τ'.2.1) τ'.2.2 := by
  obtain ⟨a, f, S⟩ := τ
  obtain ⟨a', f', S'⟩ := τ'
  obtain ⟨hf, hf0, -, -, -, hgen⟩ := hτ
  obtain ⟨-, hf'0, -, -, -, hgen'⟩ := hτ'
  simp only at *
  set B' := away (projectiveChart (k := k) s a') f'
  set g := (s a / s a') ^ (E + 1) * f with hg
  have hw : s a / s a' ∈ projectiveChart (k := k) s a' := div_mem_projectiveChart s a' a
  have hgC : g ∈ projectiveChart (k := k) s a' := by
    have : g = (s a / s a') * ((s a / s a') ^ E * f) := by rw [hg]; ring
    rw [this]; exact Subalgebra.mul_mem _ hw hE
  have hgB : g ∈ B' := le_away _ _ hgC
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ (div_ne_zero (hs a) (hs a'))) hf0
  have hloc : σ ∈ spanIn (away B' g) S' := by
    refine (hB.span_local).2 fun R hR => ?_
    have hRB : R ∈ spec B' := spec_away_subset hB hgB hg0 hR
    obtain ⟨hRX, hJR⟩ := hgen' R hRB
    have hgU : IsUnitIn R g := ⟨NormalizedBlowupProperties.le_of_mem_spec hR (le_away _ _ hgB), hg0,
      NormalizedBlowupProperties.le_of_mem_spec hR (inv_mem_away _ _)⟩
    have hC' : projectiveChart (k := k) s a' ≤ R := (le_away _ _).trans (NormalizedBlowupProperties.le_of_mem_spec hRB)
    have hlocR : IsLocalSubalgebra R := ((hB.spec_iff).1 hR).1
    have hRa := mem_spec_away_of_isUnitIn_pow_mul hB hs hXo hf hf0 hE hRX hlocR hC' hgU
    rw [← hJR, (hgen R hRa).2]
    exact subset_spanIn R S hσ
  obtain ⟨n, hn⟩ := (hB.span_away hgB hg0).1 hloc
  refine ⟨n, fun m hm => ?_⟩
  have : g ^ m * σ = g ^ (m - n) * (g ^ n * σ) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  rw [this]; exact mul_mem_spanIn (Subalgebra.pow_mem _ hgB _) hn

theorem exists_homogeneous_generators_of_isCoherentIdeal (hB : ChartAxioms k) {X : PointSpace k K} {J : IdealSheaf k K} (hXv : IsNormalVariety X) (hJ : IsCoherentIdeal X J) {N : ℕ}
    {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) (hXo : IsOpenSubspace X (projectiveClosure (k := k) s)) :
    ∃ (d : ℕ) (G : Set K), G.Finite ∧ G.Nonempty ∧ (∀ g ∈ G, g ≠ 0) ∧
      ∀ R ∈ X, ∀ b, projectiveChart (k := k) s b ≤ R → J R = spanIn R ((fun g => g / s b ^ d) '' G) := by
  classical
  obtain ⟨F, hFfin, hFg, hFc⟩ := exists_finite_chart_cover hB hXv hJ hs hXo
  obtain ⟨E, hE⟩ : ∃ E, ∀ τ ∈ F, ∀ m ≥ E, ∀ τ' ∈ F,
      (s τ.1 / s τ'.1) ^ m * τ.2.1 ∈ projectiveChart (k := k) s τ'.1 := by
    refine exists_uniform_bound_of_finite hFfin fun τ hτ => ?_
    obtain ⟨n, hn⟩ := exists_uniform_bound_of_finite hFfin
      (Q := fun τ' m => (s τ.1 / s τ'.1) ^ m * τ.2.1 ∈ projectiveChart (k := k) s τ'.1) fun τ' _ => by
        obtain ⟨n, hn⟩ := exists_pow_mul_mem_projectiveChart s hs τ.1 τ'.1 (hFg τ hτ).1
        refine ⟨n, fun m hm => ?_⟩
        have : (s τ.1 / s τ'.1) ^ m * τ.2.1 = (s τ.1 / s τ'.1) ^ (m - n) * ((s τ.1 / s τ'.1) ^ n * τ.2.1) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
        rw [this]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (div_mem_projectiveChart s τ'.1 τ.1) _) hn
    exact ⟨n, fun m hm τ' hτ' => hn τ' hτ' m hm⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ τ ∈ F, ∀ m ≥ M, ∀ σ ∈ τ.2.2, ∀ τ' ∈ F,
      ((s τ.1 / s τ'.1) ^ (E + 1) * τ.2.1) ^ m * σ ∈
        spanIn (away (projectiveChart (k := k) s τ'.1) τ'.2.1) τ'.2.2 := by
    refine exists_uniform_bound_of_finite hFfin fun τ hτ => ?_
    obtain ⟨n, hn⟩ := exists_uniform_bound_of_finite (hFg τ hτ).2.2.1 (Q := fun σ m => ∀ τ' ∈ F,
      ((s τ.1 / s τ'.1) ^ (E + 1) * τ.2.1) ^ m * σ ∈
        spanIn (away (projectiveChart (k := k) s τ'.1) τ'.2.1) τ'.2.2) fun σ hσ => by
      obtain ⟨n, hn⟩ := exists_uniform_bound_of_finite hFfin (Q := fun τ' m =>
        ((s τ.1 / s τ'.1) ^ (E + 1) * τ.2.1) ^ m * σ ∈
          spanIn (away (projectiveChart (k := k) s τ'.1) τ'.2.1) τ'.2.2) fun τ' hτ' =>
        exists_pow_mul_mem_spanIn_away hB hs hXo (hFg τ hτ) (hFg τ' hτ') (hE τ hτ E le_rfl τ' hτ') hσ
      exact ⟨n, fun m hm τ' hτ' => hn τ' hτ' m hm⟩
    exact ⟨n, fun m hm σ hσ => hn σ hσ m hm⟩
  set d := (E + 1) * M with hd
  let Gf : Fin (N + 1) × K × Set K → K → K := fun τ σ => σ * τ.2.1 ^ M * s τ.1 ^ d
  have hGid : ∀ τ τ' : Fin (N + 1) × K × Set K, ∀ σ, Gf τ σ / s τ'.1 ^ d =
      ((s τ.1 / s τ'.1) ^ (E + 1) * τ.2.1) ^ M * σ := by
    intro τ τ' σ
    simp only [Gf, hd]
    rw [mul_pow, ← pow_mul, div_pow]
    field_simp [hs τ'.1]
  refine ⟨d, ⋃ τ ∈ F, Gf τ '' (τ.2.2 \ {0}), hFfin.biUnion fun τ hτ => ((hFg τ hτ).2.2.1.sdiff).image _,
    ?_, ?_, ?_⟩
  · obtain ⟨⟨cs, -, ⟨A, hA⟩, hch, hXeq⟩, -⟩ := hXv
    have htop : (⊤ : Subalgebra k K) ∈ X := by
      rw [hXeq]; exact Set.mem_biUnion hA (hB.top (hch A hA).2.1)
    obtain ⟨τ, hτ, -⟩ := hFc _ htop
    obtain ⟨σ, hσ, hσ0⟩ := (hFg τ hτ).2.2.2.1
    exact ⟨_, Set.mem_biUnion hτ ⟨σ, ⟨hσ, hσ0⟩, rfl⟩⟩
  · intro g hg
    obtain ⟨τ, hτ, σ, ⟨-, hσ0⟩, rfl⟩ : ∃ τ ∈ F, ∃ σ ∈ τ.2.2 \ {0}, Gf τ σ = g := by simpa using hg
    exact mul_ne_zero (mul_ne_zero hσ0 (pow_ne_zero _ (hFg τ hτ).2.1)) (pow_ne_zero _ (hs _))
  · intro R hR b hb
    obtain ⟨τ', hτ', hRτ'⟩ := hFc R hR
    have hg' := hFg τ' hτ'
    have hJR : J R = spanIn R τ'.2.2 := (hg'.2.2.2.2.2 R hRτ').2
    have hBR : away (projectiveChart (k := k) s τ'.1) τ'.2.1 ≤ R := NormalizedBlowupProperties.le_of_mem_spec hRτ'
    have hC'R : projectiveChart (k := k) s τ'.1 ≤ R := (le_away _ _).trans hBR
    have hfi : τ'.2.1⁻¹ ∈ R := hBR (inv_mem_away _ _)
    rw [hJR]
    apply Set.Subset.antisymm
    · refine spanIn_subset_of_subset fun σ' hσ' => ?_
      by_cases h0 : σ' = 0
      · rw [h0]; exact Submodule.zero_mem _
      have heq : σ' = ((s b / s τ'.1) ^ d * (τ'.2.1⁻¹) ^ M) * (Gf τ' σ' / s b ^ d) := by
        simp only [Gf]; rw [div_pow, inv_pow]
        have h1 : s b ^ d ≠ 0 := pow_ne_zero _ (hs b)
        have h2 : s τ'.1 ^ d ≠ 0 := pow_ne_zero _ (hs τ'.1)
        have h3 : τ'.2.1 ^ M ≠ 0 := pow_ne_zero _ hg'.2.1
        field_simp
      rw [heq]
      refine mul_mem_spanIn (R.mul_mem (R.pow_mem (hC'R (div_mem_projectiveChart s τ'.1 b)) _) (R.pow_mem hfi _)) ?_
      exact subset_spanIn R _ ⟨Gf τ' σ', Set.mem_biUnion hτ' ⟨σ', ⟨hσ', h0⟩, rfl⟩, rfl⟩
    · refine spanIn_subset_of_subset ?_
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨τ, hτ, σ, ⟨hσ, -⟩, rfl⟩ : ∃ τ ∈ F, ∃ σ ∈ τ.2.2 \ {0}, Gf τ σ = g := by simpa using hg
      have heq : Gf τ σ / s b ^ d = (s τ'.1 / s b) ^ d * (Gf τ σ / s τ'.1 ^ d) := by
        rw [div_pow]; field_simp [hs b, hs τ'.1]
      simp only
      rw [heq, hGid]
      exact mul_mem_spanIn (R.pow_mem (hb (div_mem_projectiveChart s b τ'.1)) _)
        (spanIn_subset_spanIn_of_le hBR (hM τ hτ M le_rfl σ hσ τ' hτ'))

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
