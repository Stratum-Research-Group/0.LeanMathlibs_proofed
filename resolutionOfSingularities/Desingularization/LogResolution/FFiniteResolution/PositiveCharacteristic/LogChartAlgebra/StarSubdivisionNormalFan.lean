import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TruncationVerticesGenerate
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation in
theorem starSubdivisionNormalFan_of_farkasLemma (hFk : FarkasLemma) : StarSubdivisionNormalFan := by
  intro r Q ι _ φ w hFG hQ _ _ hfac hw hsupp _ hZ
  classical
  obtain ⟨W, hWdef⟩ : ∃ W, W = intWeightAddHom φ w hZ := ⟨_, rfl⟩
  have hWs : ∀ a, (W a : ℚ) = ∑ i, w i * (φ i a : ℚ) := fun a => by
    rw [hWdef]; exact intCast_intWeightAddHom_apply φ w hZ a
  have hW : ∀ a ∈ Q, 0 ≤ W a := by
    intro a ha
    have : (0 : ℚ) ≤ W a := by
      rw [hWs]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by exact_mod_cast (hQ a).1 ha i)
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < w i :=
    Set.nonempty_of_ncard_ne_zero (s := {i | 0 < w i}) (by omega)
  obtain ⟨x, hxQ, hx1⟩ := (hfac i₀).2.1
  have hWx : 0 < W x := by
    have h1 : w i₀ * (φ i₀ x : ℚ) ≤ ∑ i, w i * (φ i x : ℚ) :=
      Finset.single_le_sum (f := fun i => w i * (φ i x : ℚ))
        (fun i _ => mul_nonneg (hw i) (by exact_mod_cast (hQ x).1 hxQ i)) (Finset.mem_univ i₀)
    rw [hx1, ← hWs] at h1
    have : (0 : ℚ) < W x := by push_cast at h1; linarith
    exact_mod_cast this
  obtain ⟨c, hc, ψ₀, hψ, x₀, hx₀⟩ := exists_primitive_divisor_of_pos W x hWx
  obtain ⟨G, hG, -⟩ := hFG.exists_minimal_closure_eq
  refine ⟨∏ l ∈ G, max (W l).toNat 1, Finset.prod_pos fun l _ => by omega, c, hc, ψ₀,
    fun a => by rw [← hWs, ← hψ]; push_cast; ring, ?_⟩
  intro N hN hN₀
  have hdiv : ∀ l ∈ G, 0 < W l → W l ∣ (N : ℤ) := by
    intro l hl hpos
    have h1 : max (W l).toNat 1 ∣ N := (Finset.dvd_prod_of_mem _ hl).trans hN₀
    rw [max_eq_left (by omega)] at h1
    have h2 : ((W l).toNat : ℤ) ∣ (N : ℤ) := by exact_mod_cast h1
    rwa [Int.toNat_of_nonneg hpos.le] at h2
  refine ⟨truncationVertices Q G W N, truncationVertices_finite Q G W N, fun g hg => ?_, fun a ha haN => ?_, ?_⟩
  · have h := coneTruncationData_truncationVertices (φ := φ) hG hQ hW hN hdiv hg
    refine ⟨h.hΓQ hg, ?_⟩
    rw [← hWs]; exact_mod_cast h.hΓN g hg
  · refine exists_mem_truncationVertices_sub_mem hG hW ha ?_
    rw [← hWs] at haN; exact_mod_cast haN
  · intro j hj F hF hFQ
    have h := coneTruncationData_truncationVertices (φ := φ) hG hQ hW hN hdiv hj
    have hWj := h.weight_eq_of_isFace hF hFQ
    obtain ⟨b, hbQ, hb⟩ := h.exists_mem_functional_eq_zero_iff hF.1
    have hM : ∀ {a}, a ∈ Q → a ∈ saturationAdjoin Q (truncationVertices Q G W N) j := fun ha => mem_saturationAdjoin_of_mem_closureAddTranslates (mem_closureAddTranslates_of_mem ha)
    have hnot : ¬ {i | 0 < w i} ⊆ {i | φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0} := by
      intro hsub
      have h0 : (W j : ℚ) = 0 := by
        rw [hWs]; refine Finset.sum_eq_zero fun i _ => ?_
        rcases (hw i).lt_or_eq with hpos | h0
        · rw [(hsub hpos).1]; simp
        · rw [← h0, zero_mul]
      have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
      have : W j = 0 := by exact_mod_cast h0
      omega
    have hbpos : 0 < ψ₀ b := by
      obtain ⟨i, hi, hiS⟩ := Set.not_subset.mp hnot
      have hφb : 0 < φ i b :=
        lt_of_le_of_ne ((hQ b).1 hbQ i) (fun h0 => hiS ((hb i).1 h0.symm))
      have h1 : w i * (φ i b : ℚ) ≤ ∑ k, w k * (φ k b : ℚ) :=
        Finset.single_le_sum (f := fun k => w k * (φ k b : ℚ))
          (fun k _ => mul_nonneg (hw k) (by exact_mod_cast (hQ b).1 hbQ k)) (Finset.mem_univ i)
      rw [← hWs, ← hψ] at h1
      have h2 : (0 : ℚ) < w i * φ i b := mul_pos hi (by exact_mod_cast hφb)
      have h3 : (0 : ℤ) < c * ψ₀ b := by
        have : (0 : ℚ) < ((c * ψ₀ b : ℤ) : ℚ) := by linarith
        exact_mod_cast this
      by_contra hn; push Not at hn
      have : (c : ℤ) * ψ₀ b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
      omega
    have hfacS : ∀ i, (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0) →
        IsFacetFunctional (saturationAdjoin Q (truncationVertices Q G W N) j) (φ i) := by
      intro i hi
      obtain ⟨-, ⟨a, haQ, ha1⟩, hk⟩ := hfac i
      refine ⟨fun y hy => h.functional_nonneg_of_mem_saturationAdjoin hi.1 hy, ⟨a, hM haQ, ha1⟩, fun b' hb' => ?_⟩
      obtain ⟨a₁, h1, a₂, h2, e1, e2, e3⟩ := hk b' hb'
      exact ⟨a₁, hM h1, a₂, hM h2, e1, e2, e3⟩
    refine ⟨{i | φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0}, hnot, ⟨b, hbQ, hb⟩, fun i hi => hi.1,
      ⟨b, hM hbQ, fun i hi => (hb i).2 hi, hbpos⟩, h.isFacetFunctional_primitiveWeight hWj hfac hc hψ hx₀, fun a ha => ?_,
      fun i hi => ⟨hfacS i hi, hi.2⟩, fun ψ hψf hψF => ?_, fun ψ hψf hψS => ?_⟩
    · have := h.weight_eq_zero_of_mem_face hWj hF hFQ ha
      rw [← hψ] at this
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hc.ne')
    · rcases h.eq_or_eq_functional_of_isFacetFunctional hFk hWj hfac hc hψ hx₀ hψf with h1 | ⟨i, hij, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, ⟨hij, hψF⟩, rfl⟩
    · rcases h.eq_or_eq_functional_of_isFacetFunctional hFk hWj hfac hc hψ hx₀ hψf with rfl | ⟨i, hij, rfl⟩
      · exfalso
        have := hψS b (hM hbQ) (fun i hi => (hb i).2 hi)
        omega
      · exact ⟨i, ⟨hij, fun a ha => hψS a (hF.1 ha) (fun k hk => hk.2 a ha)⟩, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
