import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemCharacters
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem append_one {N M : ℕ} : (Fin.append (1 : Fin N → ℝ≥0) (1 : Fin M → ℝ≥0)) = 1 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem mem_henselizationOver_of_mem [CompleteSpace Ω] {F : IntermediateField k Ω} {x : Ω} (hx : x ∈ F) :
    x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) F :=
  Desingularization.LogResolution.PushedBall.RelativeHenselization.mem_henselizationOver_of_mem hx

theorem henselizationOver_mono [CompleteSpace Ω] {F L : IntermediateField k Ω} (hκ : ∀ c ∈ κg, c ∈ F) (h : F ≤ L) :
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) F ⊆ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L :=
  Desingularization.LogResolution.PushedBall.RelativeHenselization.henselizationOver_mono hκ h

theorem exists_isometric_algEquiv_extending (hB : IsLargeHahnField k Ω) {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
    (hfin : IsSmall (adjoinTuple K a)) (ha : IsGaussTuple (normValuation Ω) K.val a 1)
    (φ : K →ₐ[k] Ω) (hφ : ∀ x, ‖φ x‖ = ‖(x : Ω)‖) {b' : Fin N → Ω} (hb' : IsGaussTuple (normValuation Ω) φ b' 1) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f : K, j f = φ f) ∧ ∀ i, j (a i) = b' i := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_sup_adjoin_range K a) le_rfl
    (fun _ => one_pos) ha hφ hb'
  obtain ⟨j, hj, hjψ⟩ := hB.ext (adjoinTuple K a) hfin ψ h3
  refine ⟨j, hj, fun f => ?_, fun i => ?_⟩
  · rw [← h1 f]
    exact hjψ (IntermediateField.inclusion le_sup_left f)
  · rw [← h2 i]
    exact hjψ ⟨a i, apply_mem_sup_adjoin_range K a i⟩

theorem exists_groupLaw_data [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] (hB : IsLargeHahnField k Ω)
    {K : IntermediateField k Ω} (hK : IsSmallFiniteTypeOverGround κg K) {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple (normValuation Ω) K.val a 1) (Φ : AutomorphismFamily κg K a) (hΦ : Φ.HasGroupLaw) :
    ∃ (c : Fin N → K) (a' a'' : Fin N → Ω) (Q₁ Q₂ Q₃ : K →ₐ[k] Ω) (j' j'' jm : Ω ≃ₐ[k] Ω) (θ : ℝ),
      (∀ i, ‖(c i : Ω)‖ ≤ 1) ∧ IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1 ∧
      (∀ z, ‖j' z‖ = ‖z‖ ∧ ‖j'' z‖ = ‖z‖ ∧ ‖jm z‖ = ‖z‖) ∧ (∀ f ∈ K, j' f = f ∧ jm f = f) ∧
      (∀ f : K, j'' f = Q₁ f) ∧
      (∀ i, j' (a i) = a' i ∧ j'' (a i) = a'' i ∧ jm (a i) = a' i + a'' i + c i * a' i * a'' i) ∧
      (∀ f : K, Q₁ f = j' (Φ.g f) ∧ Q₂ f = j'' (Φ.g f) ∧ Q₃ f = jm (Φ.g f)) ∧
      θ < 1 ∧ (∀ f : K, ‖Q₃ f - Q₂ f‖ ≤ θ * ‖Q₂ f‖) ∧
      ∀ f : K, Q₂ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append a' a'')) ∧
        Q₃ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K (Fin.append a' a'')) := by
  classical
  have hfinK := hK.2
  have hfin := hK.2.adjoinTuple a
  have hKa := hK.adjoinTuple hB.triv a
  obtain ⟨c, hc, hgrp⟩ := hΦ
  obtain ⟨b, hb⟩ := hB.gauss K hfinK (N + N) (fun _ => 1) (fun _ => one_pos)
  set a' : Fin N → Ω := fun i => b (Fin.castAdd N i) with ha'
  set a'' : Fin N → Ω := fun i => b (Fin.natAdd N i) with ha''
  have hba : Fin.append a' a'' = b := Fin.append_castAdd_natAdd
  have hG : IsGaussTuple (normValuation Ω) K.val (Fin.append a' a'') 1 := by
    rw [hba]
    exact hb
  have hG' : IsGaussTuple (normValuation Ω) K.val a' 1 := isGaussTuple_comp_of_injective hb (Fin.castAdd_injective N N)
  have hG'' : IsGaussTuple (normValuation Ω) (adjoinTuple K a').val a'' 1 :=
    isGaussTuple_of_append (ρ := 1) (σ := 1) (by rw [append_one]; exact hG)
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField k Ω,
      (E : Set Ω) = Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a') :=
    ⟨RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a'), rfl⟩
  obtain ⟨j', hj', hj'K, hj'a⟩ := exists_isometric_algEquiv_extending hB hfin ha K.val (fun _ => rfl) hG'
  have hg_hens : ∀ f : K, Φ.g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    intro f
    have h0 : (f : Ω) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) :=
      mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) f.2)
    rw [← Φ.hens_eq]
    exact ⟨f, h0, rfl⟩
  let Q₁ : K →ₐ[k] Ω := (j' : Ω →ₐ[k] Ω).comp ((Φ.g : Ω →ₐ[k] Ω).comp K.val)
  have hQ₁ : ∀ f : K, Q₁ f = j' (Φ.g f) := fun _ => rfl
  have hQ₁h : ∀ f : K, Q₁ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a') := by
    intro f
    refine map_henselizationOver_subset j' hj' (isUniformlyNearId_of_forall_eq fun c hc => hj'K ⟨c, hK.mem_of_mem_ground c hc⟩) (adjoinTuple K a) (adjoinTuple K a') hKa
      (fun c hc => (le_sup_left : K ≤ adjoinTuple K a') (hK.mem_of_mem_ground c hc))
      (apply_mem_henselizationOver_of_mem_adjoinTuple j' K (adjoinTuple K a') a (fun y hy => ?_) (fun i => ?_)) (hg_hens f)
    · have := hj'K ⟨y, hy⟩
      simp only [IntermediateField.coe_val] at this
      rw [this]
      exact mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a') hy)
    · rw [hj'a i]
      exact mem_henselizationOver_of_mem (apply_mem_sup_adjoin_range K a' i)
  have hQ₁iso : ∀ f : K, ‖Q₁ f‖ = ‖(f : Ω)‖ := fun f => by rw [hQ₁, hj', Φ.iso]
  have hGE : IsGaussTuple (normValuation Ω) E.val a'' 1 := isGaussTuple_of_dense hG'' (fun z hz ε hε => by
    have hz' : z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a') := by
      rw [← hE]
      exact hz
    obtain ⟨c, hc, h⟩ := Metric.mem_closure_iff.1 (RelativeHenselization.mem_closure_of_mem_henselizationOver hz') ε hε
    exact ⟨c, hc, by rwa [dist_eq_norm] at h⟩)
  have hGQ₁ : IsGaussTuple (normValuation Ω) Q₁ a'' 1 := isGaussTuple_of_forall_mem (fun x => by
    show Q₁ x ∈ E
    rw [← SetLike.mem_coe, hE]
    exact hQ₁h x) hGE
  obtain ⟨j'', hj'', hj''K, hj''a⟩ := exists_isometric_algEquiv_extending hB hfin ha Q₁ hQ₁iso hGQ₁
  let Q₂ : K →ₐ[k] Ω := (j'' : Ω →ₐ[k] Ω).comp ((Φ.g : Ω →ₐ[k] Ω).comp K.val)
  have hGm := isGaussTuple_add_add_mul c hc hG
  obtain ⟨jm, hjm, hjmK, hjma⟩ := exists_isometric_algEquiv_extending hB hfin ha K.val (fun _ => rfl) hGm
  let Q₃ : K →ₐ[k] Ω := (jm : Ω →ₐ[k] Ω).comp ((Φ.g : Ω →ₐ[k] Ω).comp K.val)
  obtain ⟨θ, hθ, hθf⟩ := hgrp a' a'' hG Q₁ Q₂ Q₃ ⟨j', hj', hj'K, hj'a, fun f => rfl⟩
    ⟨j'', hj'', hj''K, hj''a, fun f => rfl⟩ ⟨jm, hjm, hjmK, hjma, fun f => rfl⟩
  set L := adjoinTuple K (Fin.append a' a'') with hL
  have hL1 : adjoinTuple K a' ≤ L := sup_le_sup_left (IntermediateField.adjoin.mono _ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castAdd N i, Fin.append_left _ _ _⟩)) _
  have hKL : K ≤ L := le_sup_left
  have ha'L : ∀ i, a' i ∈ L := fun i => hL1 (apply_mem_sup_adjoin_range K a' i)
  have ha''L : ∀ i, a'' i ∈ L := fun i => by
    have := apply_mem_sup_adjoin_range K (Fin.append a' a'') (Fin.natAdd N i)
    rwa [Fin.append_right] at this
  have hl'' : IsUniformlyNearId κg j'' :=
    (IsUniformlyNearId.comp (isUniformlyNearId_of_forall_eq (g := j') fun c hc => hj'K ⟨c, hK.mem_of_mem_ground c hc⟩) Φ.isUniformlyNearId_toAlgEquiv hj').congr
      fun c hc => hj''K ⟨c, hK.mem_of_mem_ground c hc⟩
  refine ⟨c, a', a'', Q₁, Q₂, Q₃, j', j'', jm, θ, hc, hG, fun z => ⟨hj' z, hj'' z, hjm z⟩,
    fun f hf => ⟨hj'K ⟨f, hf⟩, hjmK ⟨f, hf⟩⟩, hj''K, fun i => ⟨hj'a i, hj''a i, hjma i⟩,
    fun f => ⟨rfl, rfl, rfl⟩, hθ, hθf, fun f => ⟨?_, ?_⟩⟩
  · refine map_henselizationOver_subset j'' hj'' hl'' (adjoinTuple K a) L hKa (fun c hc => hKL (hK.mem_of_mem_ground c hc))
      (apply_mem_henselizationOver_of_mem_adjoinTuple j'' K L a (fun y hy => ?_) (fun i => ?_)) (hg_hens f)
    · rw [hj''K ⟨y, hy⟩]
      exact henselizationOver_mono (fun c hc => (le_sup_left : K ≤ adjoinTuple K a') (hK.mem_of_mem_ground c hc)) hL1 (hQ₁h ⟨y, hy⟩)
    · rw [hj''a i]
      exact mem_henselizationOver_of_mem (ha''L i)
  · refine map_henselizationOver_subset jm hjm (isUniformlyNearId_of_forall_eq fun c hc => hjmK ⟨c, hK.mem_of_mem_ground c hc⟩) (adjoinTuple K a) L hKa
      (fun c hc => hKL (hK.mem_of_mem_ground c hc))
      (apply_mem_henselizationOver_of_mem_adjoinTuple jm K L a (fun y hy => ?_) (fun i => ?_)) (hg_hens f)
    · rw [hjmK ⟨y, hy⟩]
      exact mem_henselizationOver_of_mem (hKL hy)
    · rw [hjma i]
      exact mem_henselizationOver_of_mem (L.add_mem (L.add_mem (ha'L i) (ha''L i))
        (L.mul_mem (L.mul_mem (hKL (c i).2) (ha'L i)) (ha''L i)))

end DominatingCharts
end Desingularization.LogResolution.PushedBall
