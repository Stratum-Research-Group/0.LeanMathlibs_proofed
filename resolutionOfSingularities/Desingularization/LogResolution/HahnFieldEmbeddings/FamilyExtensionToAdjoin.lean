import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation
universe u

variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {m : ℕ} {b : Fin m → Ω}
variable {κg : Subfield Ω}

theorem mem_sup_adjoin_range_of_mem (K : IntermediateField k Ω) {n : ℕ} (x : Fin n → Ω) {f : Ω} (hf : f ∈ K) :
    f ∈ K ⊔ adjoin k (range x) := (le_sup_left : K ≤ K ⊔ adjoin k (range x)) hf

theorem isResiduallyTrivial_of_extension {Φ : AutomorphismFamily κg K a} {Φ' : AutomorphismFamily κg (adjoinTuple K b) a} {r : Fin m → ℝ≥0}
    (hbK : IsGaussTuple (normValuation Ω) K.val b r) (h1 : ∀ f ∈ K, Φ'.g f = Φ.g f) (h2 : ∀ i, Φ'.g (b i) = b i)
    (hT : Φ.IsResiduallyTrivial) : Φ'.IsResiduallyTrivial := by
  have hM1 : K ≤ adjoinTuple K b := le_sup_left
  have hS := sameGraded_of_sameGraded_restrict_of_eq_on_tuple hM1 (apply_mem_sup_adjoin_range K b) le_rfl hbK (χ₁ := (adjoinTuple K b).val)
    (χ₂ := (Φ'.g : Ω →ₐ[k] Ω).comp (adjoinTuple K b).val) (fun _ => rfl)
    (fun f hf => by
      change ‖Φ'.g f - f‖ < ‖(f : Ω)‖
      rw [h1 f f.2]
      exact hT f f.2 (by simpa using hf))
    (fun i => (h2 i).symm)
  intro f hf hf0
  exact hS ⟨f, hf⟩ (fun h => hf0 (congrArg Subtype.val h))

theorem hasGroupLaw_of_extension {Φ : AutomorphismFamily κg K a} {Φ' : AutomorphismFamily κg (adjoinTuple K b) a} {r : Fin m → ℝ≥0}
    (hbK : IsGaussTuple (normValuation Ω) K.val b r) (h1 : ∀ f ∈ K, Φ'.g f = Φ.g f) (h2 : ∀ i, Φ'.g (b i) = b i)
    (hP : Φ.HasGroupLaw) : Φ'.HasGroupLaw := by
  obtain ⟨c, hc, hlaw⟩ := hP
  have hM1 : K ≤ adjoinTuple K b := le_sup_left
  let ι : K →ₐ[k] adjoinTuple K b := IntermediateField.inclusion hM1
  refine ⟨fun i => ι (c i), hc, fun a' a'' hG Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ => ?_⟩
  obtain ⟨j₁, hj₁, hj₁K, hj₁a, hQ₁'⟩ := hQ₁
  obtain ⟨j₂, hj₂, hj₂K, hj₂a, hQ₂'⟩ := hQ₂
  obtain ⟨j₃, hj₃, hj₃K, hj₃a, hQ₃'⟩ := hQ₃
  simp only [↓reduceIte] at hQ₁' hQ₂' hQ₃'
  have hN := hlaw a' a'' (isGaussTuple_mono hM1 hG) (Q₁.comp ι) (Q₂.comp ι) (Q₃.comp ι)
    ⟨j₁, hj₁, fun f => hj₁K (ι f), hj₁a, fun f => by
      simp only [↓reduceIte]; rw [AlgHom.comp_apply, hQ₁' (ι f)]; exact congrArg j₁ (h1 f f.2)⟩
    ⟨j₂, hj₂, fun f => hj₂K (ι f), hj₂a, fun f => by
      simp only [↓reduceIte]; rw [AlgHom.comp_apply, hQ₂' (ι f)]; exact congrArg j₂ (h1 f f.2)⟩
    ⟨j₃, hj₃, fun f => hj₃K (ι f), hj₃a, fun f => by
      simp only [↓reduceIte]; rw [AlgHom.comp_apply, hQ₃' (ι f)]; exact congrArg j₃ (h1 f f.2)⟩
  obtain ⟨θ, hθ, hθN⟩ := hN
  have hQ₂iso : ∀ x, ‖Q₂ x‖ = ‖(x : Ω)‖ := fun x => by rw [hQ₂', hj₂, Φ'.iso]
  have hbQ : ∀ i, Q₂ ⟨b i, apply_mem_sup_adjoin_range K b i⟩ = Q₃ ⟨b i, apply_mem_sup_adjoin_range K b i⟩ := by
    intro i
    rw [hQ₂', hQ₃']
    change j₂ (Φ'.g (b i)) = j₃ (Φ'.g (b i))
    rw [h2 i]
    have e2 : j₂ (b i) = Q₁ ⟨b i, apply_mem_sup_adjoin_range K b i⟩ := hj₂K ⟨b i, apply_mem_sup_adjoin_range K b i⟩
    have e3 : j₃ (b i) = b i := hj₃K ⟨b i, apply_mem_sup_adjoin_range K b i⟩
    rw [e2, e3, hQ₁']
    change j₁ (Φ'.g (b i)) = b i
    rw [h2 i]
    exact hj₁K ⟨b i, apply_mem_sup_adjoin_range K b i⟩
  exact ⟨θ, hθ, norm_sub_le_mul_norm_of_isGaussTuple hM1 (apply_mem_sup_adjoin_range K b) le_rfl hbK hQ₂iso hθ (fun f => hθN f) hbQ⟩

theorem exists_extension_to_adjoinTuple [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) {r : Fin m → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val b r) (Φ : AutomorphismFamily κg K a) :
    ∃ Φ' : AutomorphismFamily κg (adjoinTuple K b) a, (∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a), Φ'.g f = Φ.g f) ∧
      (∀ i, Φ'.g (b i) = b i) ∧ (Φ.HasGroupLaw → Φ'.HasGroupLaw) ∧ (Φ.IsResiduallyTrivial → Φ'.IsResiduallyTrivial) := by
  have hκa : ∀ c ∈ κg, c ∈ adjoinTuple K a := fun c hc => mem_sup_adjoin_range_of_mem K a (hK.mem_of_mem_ground c hc)
  have hbE : IsGaussTuple (normValuation Ω) (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)).val b r := isGaussTuple_of_dense hb (fun z hz ε hε => by
    obtain ⟨c, hc, hzc⟩ := Metric.mem_closure_iff.1 (RelativeHenselization.mem_closure_of_mem_henselizationOver hz) ε hε
    exact ⟨c, hc, by rwa [dist_eq_norm] at hzc⟩)
  have hgE : ∀ z ∈ adjoinTuple K a, Φ.g z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun z hz => by
    rw [← Φ.hens_eq]; exact ⟨z, RelativeHenselization.mem_henselizationOver_of_mem hz, rfl⟩
  let φ : adjoinTuple K a →ₐ[k] Ω := (Φ.g : Ω →ₐ[k] Ω).comp (adjoinTuple K a).val
  have hφ : ∀ x, ‖φ x‖ = ‖(x : Ω)‖ := fun x => Φ.iso x
  have hbφ : IsGaussTuple (normValuation Ω) φ b r := isGaussTuple_of_forall_mem (M := RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) (fun x => hgE x x.2) hbE
  have hY1 : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K a) b := le_sup_left
  obtain ⟨ψ, hψE, hψb, hψ⟩ := exists_isometric_extension_of_isGaussTuple hY1 (apply_mem_sup_adjoin_range _ b) le_rfl hr hb hφ hbφ
  obtain ⟨j, hj, hjψ⟩ := hB.ext _ ((hK.2.adjoinTuple a).adjoinTuple b) ψ hψ
  have hjK : ∀ z ∈ adjoinTuple K a, j z = Φ.g z := fun z hz => (hjψ ⟨z, hY1 hz⟩).trans (hψE ⟨z, hz⟩)
  have hjE : ∀ z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a), j z = Φ.g z :=
    RelativeHenselization.eq_on_henselizationOver_of_eq_on (RelativeHenselization.continuous_of_norm_map_eq (j : Ω →+* Ω) hj) (RelativeHenselization.continuous_of_norm_map_eq (Φ.g : Ω →+* Ω) Φ.iso) hjK
  have hjb : ∀ i, j (b i) = b i := fun i => (hjψ ⟨b i, apply_mem_sup_adjoin_range _ b i⟩).trans (hψb i)
  have hja : ∀ i, j (a i) = a i := fun i => by rw [hjK _ (apply_mem_sup_adjoin_range K a i), Φ.apply_param_eq i]
  have hX : adjoinTuple (adjoinTuple K b) a = adjoinTuple (adjoinTuple K a) b := sup_right_comm _ _ _
  have hsub := RelativeHenselization.henselizationOver_mono (L' := adjoinTuple (adjoinTuple K a) b) hκa hY1
  have hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κg, ‖j c - c‖ ≤ ρ :=
    Φ.linked.imp fun ρ h => ⟨h.1, fun c hc => by rw [hjK c (hκa c hc)]; exact h.2 c hc⟩
  refine ⟨⟨j, hj, hja, ?_, hl⟩, hjE, hjb, ?_, ?_⟩
  · rw [hX]
    refine RelativeHenselization.image_henselizationOver_eq hK.isFFiniteSubfield (fun c hc => hY1 (hκa c hc)) (RelativeHenselization.norm_eq_one_of_isAffineModel_of_ne_zero hK.1.choose_spec) j hj hl
      (RelativeHenselization.apply_mem_henselizationOver_of_generators j _ (fun x hx => by rw [hjK x hx]; exact hsub (hgE x hx)) ?_) (RelativeHenselization.apply_mem_henselizationOver_of_generators j.symm _ (fun x hx => ?_) ?_)
    · rintro _ ⟨i, rfl⟩; rw [hjb]; exact RelativeHenselization.mem_henselizationOver_of_mem (apply_mem_sup_adjoin_range _ b i)
    · have : x ∈ Φ.g '' Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by rw [Φ.hens_eq]; exact RelativeHenselization.mem_henselizationOver_of_mem hx
      obtain ⟨z, hz, rfl⟩ := this
      rw [← hjE z hz, AlgEquiv.symm_apply_apply]; exact hsub hz
    · rintro _ ⟨i, rfl⟩
      rw [show j.symm (b i) = b i from j.symm_apply_eq.2 (hjb i).symm]; exact RelativeHenselization.mem_henselizationOver_of_mem (apply_mem_sup_adjoin_range _ b i)
  · exact hasGroupLaw_of_extension (isGaussTuple_mono le_sup_left hb) (fun f hf => hjK f (mem_sup_adjoin_range_of_mem K a hf)) hjb
  · exact isResiduallyTrivial_of_extension (isGaussTuple_mono le_sup_left hb) (fun f hf => hjK f (mem_sup_adjoin_range_of_mem K a hf)) hjb
