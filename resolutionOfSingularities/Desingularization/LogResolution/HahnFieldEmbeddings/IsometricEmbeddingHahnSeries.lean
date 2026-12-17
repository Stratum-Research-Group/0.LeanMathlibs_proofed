import Desingularization.LogResolution.HahnFieldEmbeddings.IsometricLiftChains
open Polynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.IsometricHahnEmbedding
universe u

section
variable {k κ S : Type u} [Field k] [Field κ] [Algebra k κ] [NormedField S] [IsUltrametricDist S]
  [CompleteSpace S] [IsAlgClosed S] [Algebra k S]

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_isometric_algHom_realHahnSeries_of_trdeg_lt [IsAlgClosed κ]
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hS : ∀ c : k, c ≠ 0 → ‖algebraMap k S c‖ = 1)
    (E₀ : IntermediateField k S) (hE₀ : Algebra.trdeg k E₀ < Cardinal.aleph0) :
    ∃ σ : E₀ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ z, ‖σ z‖ = ‖(z : S)‖ := by
  classical
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ)
  have hF : ∀ c : k, c ≠ 0 → ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = 1 := fun c hc => LargeResidueField.norm_algebraMap_realHahnSeries_eq_one c hc
  let A : IntermediateField E₀ S := algebraicClosure E₀ S
  let K₀ : IntermediateField k S := A.restrictScalars k
  have hK₀ : Algebra.trdeg k K₀ < Cardinal.aleph0 := by
    have h1 := trdeg_add_eq (R := k) (S := E₀) (A := A)
    have h2 : Algebra.trdeg E₀ A = 0 := trdeg_eq_zero
    rw [h2, add_zero] at h1
    change Algebra.trdeg k A < _
    rw [← h1]
    exact hE₀
  have hE₀K₀ : E₀ ≤ K₀ := fun z hz =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (R := E₀) (A := S) ⟨z, hz⟩)
  have hup : ∀ L : IntermediateField k S, L ≤ K₀ → ∀ y : S, IsAlgebraic L y → y ∈ K₀ := by
    intro L hL y hy
    obtain ⟨p, hp0, hpy⟩ := hy
    let φ : L →+* A := (inclusion hL : L →+* K₀)
    have hyA : IsAlgebraic A y := by
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
      rw [aeval_def, eval₂_map]
      exact hpy
    have hmem : y ∈ algebraicClosure A S := mem_algebraicClosure_iff.2 hyA
    rw [algebraicClosure.algebraicClosure_eq_bot, mem_bot] at hmem
    obtain ⟨a, rfl⟩ := hmem
    exact a.2
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (isometricLiftsLE (F := Desingularization.AbsorbingWords.RealHahnSeries κ) K₀)
    (fun c hcs hc y hy => exists_upperBound_mem_isometricLiftsLE_of_isChain K₀ c hcs hc y hy) ⊥ (bot_mem_isometricLiftsLE K₀ hS hF)
  obtain ⟨hmK, hmσ⟩ := hm.1
  have hext : ∀ y ∈ K₀, ∀ τ : (adjoin m.carrier {y}).restrictScalars k →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ,
      (∀ c : m.carrier, τ ⟨algebraMap m.carrier S c, IntermediateField.algebraMap_mem _ c⟩ = m.emb c) →
      (∀ z, ‖τ z‖ = ‖(z : S)‖) → y ∈ m.carrier := by
    intro y hy τ hτ hτn
    have hLN : m.carrier ≤ (adjoin m.carrier {y}).restrictScalars k := fun z hz =>
      IntermediateField.algebraMap_mem (adjoin m.carrier {y}) (⟨z, hz⟩ : m.carrier)
    have hN : (adjoin m.carrier {y}).restrictScalars k ≤ K₀ := by
      rw [restrictScalars_adjoin_eq_sup]
      exact sup_le hmK (adjoin_simple_le_iff.2 hy)
    let m' : Lifts k S (Desingularization.AbsorbingWords.RealHahnSeries κ) := ⟨_, τ⟩
    have hle : m ≤ m' := ⟨hLN, fun z => hτ z⟩
    obtain ⟨h', -⟩ := hm.2 (show m' ∈ isometricLiftsLE K₀ from ⟨hN, hτn⟩) hle
    exact h' (mem_adjoin_simple_self m.carrier y)
  have hcl : ∀ y : S, IsIntegral m.carrier y → y ∈ m.carrier := fun y hy => by
    obtain ⟨τ, h1, h2⟩ := exists_isometric_extension_adjoin_of_isIntegral m.carrier m.emb hmσ y hy
    exact hext y (hup m.carrier hmK y hy.isAlgebraic) τ h1 h2
  have hLac : IsAlgClosed m.carrier := IsAlgClosed.of_exists_root _ fun p hmon hirr => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero S p (degree_pos_of_irreducible hirr).ne'
    have hyL := hcl y ⟨p, hmon, by rwa [← aeval_def]⟩
    refine ⟨⟨y, hyL⟩, ?_⟩
    apply (algebraMap m.carrier S).injective
    rw [map_zero, ← coe_aeval_eq_eval, ← aeval_algebraMap_apply]
    exact hy
  have hall : K₀ ≤ m.carrier := fun y hy => by
    by_cases hi : IsIntegral m.carrier y
    · exact hcl y hi
    · have ht : Transcendental m.carrier y := fun ha => hi ha.isIntegral
      have hLt : Algebra.trdeg k m.carrier < Cardinal.aleph0 :=
        (trdeg_le_of_injective (inclusion hmK) (inclusion hmK).toRingHom.injective).trans_lt hK₀
      obtain ⟨τ, h1, h2⟩ := exists_isometric_extension_adjoin_of_transcendental hinf m.carrier hLt m.emb hmσ y ht
      exact hext y hy τ h1 h2
  exact ⟨m.emb.comp (inclusion (hE₀K₀.trans hall)), fun z => hmσ _⟩

end
end Desingularization.LogResolution.AdditiveWords.IsometricHahnEmbedding
