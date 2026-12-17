import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.AffineReductionProperties
open scoped NNReal Cardinal
open Set

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  (η : K →ₐ[k] P) (K' : Subfield P)

def fractionField : IntermediateField K' P := IntermediateField.adjoin K' (Set.range η)

variable {η K'}

lemma root_mem_residueExtension (g : K) : η g ∈ fractionField η K' := IntermediateField.subset_adjoin _ _ ⟨g, rfl⟩

lemma generator_mem_residueExtension {c : P} (hc : c ∈ K') : c ∈ fractionField η K' := by
  have : algebraMap K' P ⟨c, hc⟩ ∈ fractionField η K' := (fractionField η K').algebraMap_mem _
  exact this

lemma residueExtension_isAlgebraic (B₀ : IntermediateField k K) (hB : ∀ b ∈ B₀, η b ∈ K') {m : ℕ} (y : Fin m → K)
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g) :
    ∀ a ∈ fractionField η K', IsAlgebraic (IntermediateField.adjoin K' (range (fun i => η (y i)))) a := by
  set L0 := IntermediateField.adjoin K' (range (fun i => η (y i)))
  have hmap : ∀ x ∈ IntermediateField.adjoin B₀ (range y), η x ∈ L0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | algebraMap b =>
      have : η (algebraMap B₀ K b) ∈ K' := hB _ b.2
      exact L0.algebraMap_mem ⟨_, this⟩
    | add x y _ _ hx hy => rw [map_add]; exact L0.add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact L0.inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact L0.mul_mem hx hy
  set B := IntermediateField.adjoin B₀ (range y)
  let f : B →+* L0 := ((η : K →+* P).comp B.val.toRingHom).codRestrict L0.toSubalgebra.toSubsemiring
    (fun x => hmap x.1 x.2)
  have hf : Function.Injective f := f.injective
  have hcomp : (algebraMap L0 P).comp f = (η : K →+* P).comp (algebraMap B K) := by
    ext x; rfl
  let AC : IntermediateField K' P := (algebraicClosure L0 P).restrictScalars K'
  have hle : fractionField η K' ≤ AC := by
    rw [fractionField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    have hg : IsAlgebraic B g := ((hy g).isIntegral).isAlgebraic
    have := hg.ringHom_of_comp_eq f (η : K →+* P) hf hcomp
    exact (mem_algebraicClosure_iff).2 this
  intro a ha
  exact (mem_algebraicClosure_iff).1 (hle ha)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  {η : K →ₐ[k] P} {K' : Subfield P}

lemma adjoin_map_residueExtension (S : Set (fractionField η K')) :
    (IntermediateField.adjoin K' S).map (fractionField η K').val =
      IntermediateField.adjoin K' ((fractionField η K').val '' S) :=
  IntermediateField.adjoin_map _ _ _

noncomputable def adjoinRestriction (S : Set (fractionField η K')) :
    IntermediateField.adjoin K' S →+* IntermediateField.adjoin K' ((fractionField η K').val '' S) :=
  ((fractionField η K').val.toRingHom.comp (IntermediateField.adjoin K' S).val.toRingHom).codRestrict
    (IntermediateField.adjoin K' ((fractionField η K').val '' S)).toSubalgebra.toSubsemiring
    (fun x => by
      rw [← adjoin_map_residueExtension]
      exact ⟨x.1, x.2, rfl⟩)

lemma adjoinResidue_surjective (S : Set (fractionField η K')) : Function.Surjective (adjoinRestriction S) := by
  rintro ⟨z, hz⟩
  rw [← adjoin_map_residueExtension] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨⟨x, hx⟩, rfl⟩

lemma adjoinResidue_comp (S : Set (fractionField η K')) :
    (algebraMap (IntermediateField.adjoin K' ((fractionField η K').val '' S)) P).comp (adjoinRestriction S) =
      ((fractionField η K').val : fractionField η K' →+* P).comp (algebraMap (IntermediateField.adjoin K' S) (fractionField η K')) := by
  ext x; rfl

lemma trdeg_residueExtension_le (B₀ : IntermediateField k K) (hB : ∀ b ∈ B₀, η b ∈ K') {m : ℕ} (y : Fin m → K)
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g) :
    Algebra.trdeg K' (fractionField η K') ≤ m := by
  let yF : Fin m → fractionField η K' := fun i => ⟨η (y i), root_mem_residueExtension _⟩
  have himg : (fractionField η K').val '' range yF = range (fun i => η (y i)) := by
    rw [← Set.range_comp]; rfl
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K' (range yF)) (fractionField η K') := by
    refine ⟨fun a => ?_⟩
    have h1 := residueExtension_isAlgebraic B₀ hB y hy a.1 a.2
    rw [← himg] at h1
    exact h1.of_ringHom_of_comp_eq (adjoinRestriction (range yF)) ((fractionField η K').val : fractionField η K' →+* P)
      (adjoinResidue_surjective _) (fractionField η K').val.injective (adjoinResidue_comp _)
  have halg' : Algebra.IsAlgebraic (Algebra.adjoin K' (range yF)) (fractionField η K') :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  calc Algebra.trdeg K' (fractionField η K') ≤ Cardinal.mk (range yF) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk K' (range yF)
    _ ≤ m := by
      have := Cardinal.mk_range_le_lift (f := yF)
      simpa using this

lemma card_le_of_algebraicIndependent (B₀ : IntermediateField k K) (hB : ∀ b ∈ B₀, η b ∈ K') {m : ℕ} (y : Fin m → K)
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g) {r : ℕ} (z : Fin r → P)
    (hz : ∀ i, z i ∈ fractionField η K') (hind : AlgebraicIndependent K' z) : r ≤ m := by
  let zF : Fin r → fractionField η K' := fun i => ⟨z i, hz i⟩
  have hF : AlgebraicIndependent K' zF := AlgebraicIndependent.of_comp (fractionField η K').val hind
  have h1 := hF.lift_cardinalMk_le_trdeg
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h1
  exact_mod_cast h1.trans (trdeg_residueExtension_le B₀ hB y hy)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  {η : K →ₐ[k] P} {K' : Subfield P}

lemma root_mem_of_mem_adjoin (s : Set K) (S0 : Subfield P) (hs : η '' s ⊆ S0)
    (hk : ∀ c : k, algebraMap k P c ∈ S0) : ∀ x ∈ IntermediateField.adjoin k s, η x ∈ S0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hs ⟨x, hx, rfl⟩
  | algebraMap c => rw [AlgHom.commutes]; exact hk c
  | add x y _ _ hx hy => rw [map_add]; exact S0.add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact S0.inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact S0.mul_mem hx hy

lemma adjoin_le_fractionField {m : ℕ} (w : Fin m → P) {S : Set P} (hS : S = range w) :
    ∀ x ∈ IntermediateField.adjoin K' S, x ∈ Rationality K' w := by
  intro x hx
  have : (IntermediateField.adjoin K' S).toSubfield ≤ Rationality K' w := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | hc)
    · exact (le_sup_left : K' ≤ Rationality K' w) c.2
    · rw [hS] at hc
      exact (le_sup_right : Subfield.closure (Set.range w) ≤ Rationality K' w) (Subfield.subset_closure hc)
  exact this hx

lemma span_residueExtension [Algebra.EssFiniteType k K] (B₀ : IntermediateField k K) (hB : ∀ b ∈ B₀, η b ∈ K')
    {m : ℕ} (y : Fin m → K) (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g)
    (w : Fin m → P) (hw : ∀ i, w i ∈ fractionField η K') (hind : AlgebraicIndependent K' w) :
    ∃ (D : ℕ) (θ : Fin D → P), ∀ z ∈ fractionField η K', z ∈ Submodule.span (Rationality K' w) (range θ) := by
  classical
  let wF : Fin m → fractionField η K' := fun i => ⟨w i, hw i⟩
  have hF : AlgebraicIndependent K' wF := AlgebraicIndependent.of_comp (fractionField η K').val hind
  have hT : IsTranscendenceBasis K' wF := by
    refine hF.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    have := trdeg_residueExtension_le B₀ hB y hy
    simpa using this
  have halg := hT.isAlgebraic_field
  have himg : (fractionField η K').val '' range wF = range w := by rw [← Set.range_comp]; rfl
  set L := IntermediateField.adjoin K' ((fractionField η K').val '' range wF) with hL
  have hLR : ∀ x ∈ L, x ∈ Rationality K' w := adjoin_le_fractionField w himg
  obtain ⟨s, hs⟩ := IntermediateField.fg_top (F := k) (E := K)
  have hint : ∀ x ∈ (η '' (s : Set K)), IsIntegral L x := by
    rintro _ ⟨g, -, rfl⟩
    have h1 : IsAlgebraic (IntermediateField.adjoin K' (range wF)) (⟨η g, root_mem_residueExtension g⟩ : fractionField η K') :=
      halg.isAlgebraic _
    exact (h1.ringHom_of_comp_eq (adjoinRestriction (range wF)) ((fractionField η K').val : fractionField η K' →+* P)
      (adjoinRestriction (range wF)).injective (adjoinResidue_comp _)).isIntegral
  have : Finite (η '' (s : Set K)) := (s.finite_toSet.image _).to_subtype
  set F' := IntermediateField.adjoin L (η '' (s : Set K)) with hF'
  have : FiniteDimensional L F' := IntermediateField.finiteDimensional_adjoin hint
  have : Module.Free L F' := Module.Free.of_divisionRing L F'
  let b := Module.finBasis L F'
  refine ⟨Module.finrank L F', fun i => (b i : P), fun z hz => ?_⟩
  have hK'F' : ∀ c ∈ K', c ∈ F' := by
    intro c hc
    exact F'.algebraMap_mem (algebraMap K' L ⟨c, hc⟩)
  have hzF' : z ∈ F' := by
    have hle : fractionField η K' ≤ F'.restrictScalars K' := by
      rw [fractionField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨g, rfl⟩
      have hg : g ∈ IntermediateField.adjoin k (s : Set K) := by rw [hs]; trivial
      exact root_mem_of_mem_adjoin (s : Set K) F'.toSubfield (IntermediateField.subset_adjoin _ _)
        (fun c => by
          have h1 : algebraMap k P c = η (algebraMap k K c) := (η.commutes c).symm
          rw [h1]
          exact hK'F' _ (hB _ (B₀.algebraMap_mem c))) g hg
    exact hle hz
  set zz : F' := ⟨z, hzF'⟩
  have hz' : (zz : P) = ∑ i, ((b.repr zz i : L) : P) * (b i : P) := by
    conv_lhs => rw [← b.sum_repr zz]
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.coe_mul]
    rfl
  change (zz : P) ∈ _
  rw [hz']
  refine Submodule.sum_mem _ fun i _ => ?_
  have hc := hLR _ (b.repr zz i).2
  have : ((b.repr zz i : L) : P) * (b i : P) =
      (⟨_, hc⟩ : Rationality K' w) • (b i : P) := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

section
variable {P : Type u} [Field P]

lemma not_linearIndependent_of_span (L : Subfield P) {D : ℕ} (θ : Fin D → P) (v : Fin (D + 1) → P)
    (hv : ∀ i, v i ∈ Submodule.span L (range θ)) : ¬ LinearIndependent L v := by
  intro hli
  set W := Submodule.span L (range θ)
  let v' : Fin (D + 1) → W := fun i => ⟨v i, hv i⟩
  have h' : LinearIndependent L v' := LinearIndependent.of_comp W.subtype hli
  have : Module.Finite L W := FiniteDimensional.span_of_finite L (Set.finite_range θ)
  have h1 := h'.fintype_card_le_finrank
  have h2 : Module.finrank L W ≤ D := by
    have := finrank_range_le_card (R := L) (b := θ)
    simpa [Set.finrank] using this
  simp at h1
  omega

lemma isAlgebraic_of_mem_span (L : Subfield P) {D : ℕ} (θ : Fin D → P) (s : P)
    (hs : ∀ n : ℕ, s ^ n ∈ Submodule.span L (range θ)) : IsAlgebraic L s := by
  classical
  have h := not_linearIndependent_of_span L θ (fun i => s ^ (i : ℕ)) fun i => hs i
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨g, hg, i0, hi0⟩ := h
  refine ⟨∑ i : Fin (D + 1), Polynomial.monomial (i : ℕ) (g i), ?_, ?_⟩
  · intro h0
    have := congrArg (Polynomial.coeff · (i0 : ℕ)) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i0 (fun j _ hj => if_neg (fun h => hj (Fin.ext h)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at this
    exact hi0 this
  · rw [map_sum]
    simp only [Polynomial.aeval_monomial]
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
