import Desingularization.LogResolution.IsometricExtensions.IsometricGraph
import Desingularization.HahnEmbedding.LeadingTermGraph
open Polynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

variable {E₁ E₂ : Type*} [NormedField E₁] [NormedField E₂]

noncomputable def comapAbsoluteValue {L : Type*} [Field L] (lh : L →+* E₁) : AbsoluteValue L ℝ where
  toFun z := ‖lh z‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (lh x) (lh y)

lemma exists_norm_eval₂_eq_of_isRoot_of_isComplete [IsUltrametricDist E₁] [IsAlgClosed E₂] {K : Type*} [Field K] (φ : K →+* E₁)
    (ψ : K →+* E₂) (hφψ : ∀ x, ‖φ x‖ = ‖ψ x‖) (hc : IsComplete (Set.range φ))
    (hnt : ∃ x, 1 < ‖φ x‖) (b : E₁) (f : K[X]) (hf : f ≠ 0) (hb : f.eval₂ φ b = 0) :
    ∃ y : E₂, ∀ p : K[X], ‖p.eval₂ φ b‖ = ‖p.eval₂ ψ y‖ := by
  letI nK : NormedField K := NormedField.induced K E₁ φ φ.injective
  letI : NontriviallyNormedField K :=
    { nK with non_trivial := by obtain ⟨x, hx⟩ := hnt; exact ⟨x, hx⟩ }
  haveI : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun x y => by
      change ‖φ (x + y)‖ ≤ max ‖φ x‖ ‖φ y‖
      rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  have hiso : Isometry φ := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; rfl
  haveI : CompleteSpace K := (completeSpace_iff_isComplete_range hiso.isUniformInducing).2 hc
  letI : Algebra K E₁ := φ.toAlgebra
  have hint : IsIntegral K b := by
    refine (isAlgebraic_iff_isIntegral).1 ⟨f, hf, ?_⟩
    rw [aeval_def]; exact hb
  set q := minpoly K b with hq
  haveI : Fact (Irreducible q) := ⟨minpoly.irreducible hint⟩
  have hq0 : q ≠ 0 := minpoly.ne_zero hint
  have hqb : q.eval₂ φ b = 0 := by
    have := minpoly.aeval K b
    rw [aeval_def] at this; exact this
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_eval₂_eq_zero ψ q
    (by rw [degree_eq_natDegree hq0]; exact_mod_cast (minpoly.natDegree_pos hint).ne')
  let l₁ : AdjoinRoot q →+* E₁ := AdjoinRoot.lift φ b hqb
  let l₂ : AdjoinRoot q →+* E₂ := AdjoinRoot.lift ψ y hy
  haveI : Module.Finite K (AdjoinRoot q) := (AdjoinRoot.powerBasis hq0).finite
  haveI : Algebra.IsAlgebraic K (AdjoinRoot q) := Algebra.IsAlgebraic.of_finite K _
  have e1 := spectralNorm_unique_field_norm_ext (K := K) (L := AdjoinRoot q) (f := comapAbsoluteValue l₁)
    (fun x => by
      change ‖l₁ (algebraMap K (AdjoinRoot q) x)‖ = ‖φ x‖
      simp [l₁, AdjoinRoot.algebraMap_eq])
  have e2 := spectralNorm_unique_field_norm_ext (K := K) (L := AdjoinRoot q)
    (f := comapAbsoluteValue (E₁ := E₂) l₂)
    (fun x => by
      change ‖l₂ (algebraMap K (AdjoinRoot q) x)‖ = ‖φ x‖
      simp [l₂, AdjoinRoot.algebraMap_eq, hφψ])
  refine ⟨y, fun p => ?_⟩
  have h1 := e1 (AdjoinRoot.mk q p)
  have h2 := e2 (AdjoinRoot.mk q p)
  change ‖l₁ (AdjoinRoot.mk q p)‖ = _ at h1
  change ‖l₂ (AdjoinRoot.mk q p)‖ = _ at h2
  simp only [l₁, l₂, AdjoinRoot.lift_mk] at h1 h2
  rw [h1, h2]

open Desingularization.AbsorbingWords.SphericallyCompleteRoots in
lemma norm_eq_one_of_isRoot_of_trivialNorm [IsUltrametricDist E₁] {K : Type*} [Field K] (φ : K →+* E₁)
    (htr : ∀ c, c ≠ 0 → ‖φ c‖ = 1) (z : E₁) (hz : z ≠ 0) (g : K[X]) (hg : g.Monic)
    (hgz : g.eval₂ φ z = 0) (h0 : g.coeff 0 ≠ 0) : ‖z‖ = 1 := by
  have hle : ∀ c, ‖φ c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (htr c hc).le
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e := hg.as_sum
  rw [e, eval₂_add, eval₂_finsetSum] at hgz
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow] at hgz
  set n := g.natDegree
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := by
      rcases Nat.eq_zero_or_pos n with h' | h'
      · exfalso
        rw [h'] at hgz; simp at hgz
      · exact ⟨n - 1, by omega⟩
    rw [hm, Finset.sum_range_succ'] at hgz
    simp only [pow_zero, mul_one] at hgz
    have h1 : ‖z ^ (m + 1) + ∑ i ∈ Finset.range m, φ (g.coeff (i + 1)) * z ^ (i + 1)‖ < 1 := by
      refine Desingularization.AbsorbingWords.SphericallyCompleteRoots.norm_add_lt_of_lt ?_ (Desingularization.AbsorbingWords.SphericallyCompleteRoots.norm_sum_lt _ _ one_pos fun i _ => ?_)
      · rw [norm_pow]; exact pow_lt_one₀ hz0.le h (by omega)
      · rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (hle _)).trans_lt
          (pow_lt_one₀ hz0.le h (by omega))
    have h2 : ‖φ (g.coeff 0)‖ = 1 := htr _ h0
    have : φ (g.coeff 0) = -(z ^ (m + 1) + ∑ i ∈ Finset.range m, φ (g.coeff (i + 1)) * z ^ (i + 1)) := by
      linear_combination hgz
    rw [this, norm_neg] at h2
    linarith
  · exact h
  · exfalso
    have h1 : ‖∑ i ∈ Finset.range n, φ (g.coeff i) * z ^ i‖ < ‖z ^ n‖ := by
      refine Desingularization.AbsorbingWords.SphericallyCompleteRoots.norm_sum_lt _ _ (by rw [norm_pow]; exact pow_pos hz0 _) fun i hi => ?_
      rw [norm_mul, norm_pow, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (hle _)).trans_lt
        (pow_lt_pow_right₀ h (Finset.mem_range.1 hi))
    have : z ^ n = -∑ i ∈ Finset.range n, φ (g.coeff i) * z ^ i := by linear_combination hgz
    rw [this, norm_neg] at h1
    exact lt_irrefl _ h1

lemma norm_eval₂_eq_one_of_isIntegral_of_trivialNorm {E : Type*} [NormedField E] [IsUltrametricDist E] {K : Type*} [Field K]
    (χ : K →+* E) (w : E) (hw : @IsIntegral K E _ _ χ.toAlgebra w) (htrχ : ∀ c, c ≠ 0 → ‖χ c‖ = 1)
    (p : K[X]) (hp : p.eval₂ χ w ≠ 0) : ‖p.eval₂ χ w‖ = 1 := by
  letI : Algebra K E := χ.toAlgebra
  have hi : IsIntegral K (aeval w p) :=
    adjoin_le_integralClosure hw (Polynomial.aeval_mem_adjoin_singleton K w)
  have ha : aeval w p = p.eval₂ χ w := by rw [aeval_def]; rfl
  rw [ha] at hi
  have hm := minpoly.aeval K (p.eval₂ χ w)
  rw [aeval_def] at hm
  exact norm_eq_one_of_isRoot_of_trivialNorm χ htrχ _ hp _ (minpoly.monic hi) hm (minpoly.coeff_zero_ne_zero hi hp)

lemma exists_norm_eval₂_eq_of_isRoot_of_trivialNorm [IsUltrametricDist E₁] [IsUltrametricDist E₂] [IsAlgClosed E₂] {K : Type*}
    [Field K] (φ : K →+* E₁) (ψ : K →+* E₂) (hφψ : ∀ x, ‖φ x‖ = ‖ψ x‖)
    (htr : ∀ c, c ≠ 0 → ‖φ c‖ = 1) (b : E₁) (f : K[X]) (hf : f ≠ 0) (hb : f.eval₂ φ b = 0) :
    ∃ y : E₂, ∀ p : K[X], ‖p.eval₂ φ b‖ = ‖p.eval₂ ψ y‖ := by
  letI : Algebra K E₁ := φ.toAlgebra
  letI : Algebra K E₂ := ψ.toAlgebra
  have hint : IsIntegral K b := by
    refine (isAlgebraic_iff_isIntegral).1 ⟨f, hf, ?_⟩
    rw [aeval_def]; exact hb
  set q := minpoly K b with hq
  have hirr : Irreducible q := minpoly.irreducible hint
  have hq0 : q ≠ 0 := minpoly.ne_zero hint
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_eval₂_eq_zero ψ q
    (by rw [degree_eq_natDegree hq0]; exact_mod_cast (minpoly.natDegree_pos hint).ne')
  have hy' : aeval y q = 0 := by rw [aeval_def]; exact hy
  have hqy : q = minpoly K y := minpoly.eq_of_irreducible_of_monic hirr hy' (minpoly.monic hint)
  have hinty : IsIntegral K y := by
    by_contra hc
    rw [minpoly.eq_zero hc] at hqy
    exact hq0 hqy
  have htr2 : ∀ c, c ≠ 0 → ‖ψ c‖ = 1 := fun c hc => (hφψ c) ▸ htr c hc
  refine ⟨y, fun p => ?_⟩
  have hqb' : q.eval₂ φ b = 0 := by
    have := minpoly.aeval K b
    rw [aeval_def] at this; exact this
  by_cases hp : p.eval₂ φ b = 0
  · have : q ∣ p := minpoly.dvd K b (by rw [aeval_def]; exact hp)
    obtain ⟨r, rfl⟩ := this
    rw [eval₂_mul, eval₂_mul, hy, hqb', zero_mul, zero_mul, norm_zero, norm_zero]
  · have hp' : p.eval₂ ψ y ≠ 0 := by
      intro h
      have : q ∣ p := by rw [hqy]; exact minpoly.dvd K y (by rw [aeval_def]; exact h)
      obtain ⟨r, rfl⟩ := this
      rw [eval₂_mul, hqb', zero_mul] at hp
      exact hp rfl
    rw [norm_eval₂_eq_one_of_isIntegral_of_trivialNorm φ b hint htr p hp, norm_eval₂_eq_one_of_isIntegral_of_trivialNorm ψ y hinty htr2 p hp']

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph
