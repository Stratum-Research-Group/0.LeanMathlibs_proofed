import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
open scoped NNReal Cardinal
open Set

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  (η : K →ₐ[k] P) (K' : Subfield P)

def compositum : IntermediateField K' P := IntermediateField.adjoin K' (Set.range η)

variable {η K'}

lemma map_mem_compositum (g : K) : η g ∈ compositum η K' := IntermediateField.subset_adjoin _ _ ⟨g, rfl⟩

lemma mem_compositum_of_mem_subfield {c : P} (hc : c ∈ K') : c ∈ compositum η K' := by
  have h : algebraMap K' P ⟨c, hc⟩ ∈ compositum η K' := (compositum η K').algebraMap_mem _
  exact h

lemma isAlgebraic_adjoin_of_mem_compositum (B₀ : IntermediateField k K) (hB : ∀ b ∈ B₀, η b ∈ K') {m : ℕ} (y : Fin m → K)
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g) :
    ∀ a ∈ compositum η K', IsAlgebraic (IntermediateField.adjoin K' (range (fun i => η (y i)))) a := by
  set L0 := IntermediateField.adjoin K' (range (fun i => η (y i)))
  have hmap : ∀ x ∈ IntermediateField.adjoin B₀ (range y), η x ∈ L0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | algebraMap b =>
      have h : η (algebraMap B₀ K b) ∈ K' := hB _ b.2
      exact L0.algebraMap_mem ⟨_, h⟩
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
  have hle : compositum η K' ≤ AC := by
    rw [compositum, IntermediateField.adjoin_le_iff]
    rintro _ ⟨g, rfl⟩
    have hg : IsAlgebraic B g := ((hy g).isIntegral).isAlgebraic
    have h2 := hg.ringHom_of_comp_eq f (η : K →+* P) hf hcomp
    exact (mem_algebraicClosure_iff).2 h2
  intro a ha
  exact (mem_algebraicClosure_iff).1 (hle ha)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  {η : K →ₐ[k] P} {K' : Subfield P}

lemma map_adjoin_compositum_val (S : Set (compositum η K')) :
    (IntermediateField.adjoin K' S).map (compositum η K').val =
      IntermediateField.adjoin K' ((compositum η K').val '' S) :=
  IntermediateField.adjoin_map _ _ _

noncomputable def adjoinValRestrict (S : Set (compositum η K')) :
    IntermediateField.adjoin K' S →+* IntermediateField.adjoin K' ((compositum η K').val '' S) :=
  ((compositum η K').val.toRingHom.comp (IntermediateField.adjoin K' S).val.toRingHom).codRestrict
    (IntermediateField.adjoin K' ((compositum η K').val '' S)).toSubalgebra.toSubsemiring
    (fun x => by
      rw [← map_adjoin_compositum_val]
      exact ⟨x.1, x.2, rfl⟩)

lemma adjoinValRestrict_surjective (S : Set (compositum η K')) : Function.Surjective (adjoinValRestrict S) := by
  rintro ⟨z, hz⟩
  rw [← map_adjoin_compositum_val] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨⟨x, hx⟩, rfl⟩

lemma adjoinValRestrict_comp (S : Set (compositum η K')) :
    (algebraMap (IntermediateField.adjoin K' ((compositum η K').val '' S)) P).comp (adjoinValRestrict S) =
      ((compositum η K').val : compositum η K' →+* P).comp (algebraMap (IntermediateField.adjoin K' S) (compositum η K')) := by
  ext x; rfl

lemma trdeg_compositum_le (B₀ : IntermediateField k K) (hB : ∀ b ∈ B₀, η b ∈ K') {m : ℕ} (y : Fin m → K)
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g) :
    Algebra.trdeg K' (compositum η K') ≤ m := by
  let yF : Fin m → compositum η K' := fun i => ⟨η (y i), map_mem_compositum _⟩
  have himg : (compositum η K').val '' range yF = range (fun i => η (y i)) := by
    rw [← Set.range_comp]; rfl
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K' (range yF)) (compositum η K') := by
    refine ⟨fun a => ?_⟩
    have h1 := isAlgebraic_adjoin_of_mem_compositum B₀ hB y hy a.1 a.2
    rw [← himg] at h1
    exact h1.of_ringHom_of_comp_eq (adjoinValRestrict (range yF)) ((compositum η K').val : compositum η K' →+* P)
      (adjoinValRestrict_surjective _) (compositum η K').val.injective (adjoinValRestrict_comp _)
  have halg' : Algebra.IsAlgebraic (Algebra.adjoin K' (range yF)) (compositum η K') :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  calc Algebra.trdeg K' (compositum η K') ≤ Cardinal.mk (range yF) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk K' (range yF)
    _ ≤ m := by
      have h := Cardinal.mk_range_le_lift (f := yF)
      simpa using h

lemma card_le_of_algebraicIndependent_compositum (B₀ : IntermediateField k K) (hB : ∀ b ∈ B₀, η b ∈ K') {m : ℕ} (y : Fin m → K)
    (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g) {r : ℕ} (z : Fin r → P)
    (hz : ∀ i, z i ∈ compositum η K') (hind : AlgebraicIndependent K' z) : r ≤ m := by
  let zF : Fin r → compositum η K' := fun i => ⟨z i, hz i⟩
  have hF : AlgebraicIndependent K' zF := AlgebraicIndependent.of_comp (compositum η K').val hind
  have h1 := hF.lift_cardinalMk_le_trdeg
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h1
  exact_mod_cast h1.trans (trdeg_compositum_le B₀ hB y hy)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [Field P] [Algebra k P]
  {η : K →ₐ[k] P} {K' : Subfield P}

lemma map_mem_of_mem_adjoin (s : Set K) (S0 : Subfield P) (hs : η '' s ⊆ S0)
    (hk : ∀ c : k, algebraMap k P c ∈ S0) : ∀ x ∈ IntermediateField.adjoin k s, η x ∈ S0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hs ⟨x, hx, rfl⟩
  | algebraMap c => rw [AlgHom.commutes]; exact hk c
  | add x y _ _ hx hy => rw [map_add]; exact S0.add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact S0.inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact S0.mul_mem hx hy

lemma mem_adjoinSubfield_of_mem_adjoin {m : ℕ} (w : Fin m → P) {S : Set P} (hS : S = range w) :
    ∀ x ∈ IntermediateField.adjoin K' S, x ∈ adjoinSubfield K' w := by
  intro x hx
  have hle : (IntermediateField.adjoin K' S).toSubfield ≤ adjoinSubfield K' w := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | hc)
    · exact (le_sup_left : K' ≤ adjoinSubfield K' w) c.2
    · rw [hS] at hc
      exact (le_sup_right : Subfield.closure (Set.range w) ≤ adjoinSubfield K' w) (Subfield.subset_closure hc)
  exact hle hx

lemma exists_finite_span_compositum [Algebra.EssFiniteType k K] (B₀ : IntermediateField k K) (hB : ∀ b ∈ B₀, η b ∈ K')
    {m : ℕ} (y : Fin m → K) (hy : ∀ g : K, IsSeparable (IntermediateField.adjoin B₀ (range y)) g)
    (w : Fin m → P) (hw : ∀ i, w i ∈ compositum η K') (hind : AlgebraicIndependent K' w) :
    ∃ (D : ℕ) (θ : Fin D → P), ∀ z ∈ compositum η K', z ∈ Submodule.span (adjoinSubfield K' w) (range θ) := by
  classical
  let wF : Fin m → compositum η K' := fun i => ⟨w i, hw i⟩
  have hF : AlgebraicIndependent K' wF := AlgebraicIndependent.of_comp (compositum η K').val hind
  have hT : IsTranscendenceBasis K' wF := by
    refine hF.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    have h := trdeg_compositum_le B₀ hB y hy
    simpa using h
  have halg := hT.isAlgebraic_field
  have himg : (compositum η K').val '' range wF = range w := by rw [← Set.range_comp]; rfl
  set L := IntermediateField.adjoin K' ((compositum η K').val '' range wF) with hL
  have hLR : ∀ x ∈ L, x ∈ adjoinSubfield K' w := mem_adjoinSubfield_of_mem_adjoin w himg
  obtain ⟨s, hs⟩ := IntermediateField.fg_top (F := k) (E := K)
  have hint : ∀ x ∈ (η '' (s : Set K)), IsIntegral L x := by
    rintro _ ⟨g, -, rfl⟩
    have h1 : IsAlgebraic (IntermediateField.adjoin K' (range wF)) (⟨η g, map_mem_compositum g⟩ : compositum η K') :=
      halg.isAlgebraic _
    exact (h1.ringHom_of_comp_eq (adjoinValRestrict (range wF)) ((compositum η K').val : compositum η K' →+* P)
      (adjoinValRestrict (range wF)).injective (adjoinValRestrict_comp _)).isIntegral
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
    have hle : compositum η K' ≤ F'.restrictScalars K' := by
      rw [compositum, IntermediateField.adjoin_le_iff]
      rintro _ ⟨g, rfl⟩
      have hg : g ∈ IntermediateField.adjoin k (s : Set K) := by rw [hs]; trivial
      exact map_mem_of_mem_adjoin (s : Set K) F'.toSubfield (IntermediateField.subset_adjoin _ _)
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
  have hsm : ((b.repr zz i : L) : P) * (b i : P) =
      (⟨_, hc⟩ : adjoinSubfield K' w) • (b i : P) := rfl
  rw [hsm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

section
variable {P : Type u} [Field P]

lemma not_linearIndependent_of_mem_span (L : Subfield P) {D : ℕ} (θ : Fin D → P) (v : Fin (D + 1) → P)
    (hv : ∀ i, v i ∈ Submodule.span L (range θ)) : ¬ LinearIndependent L v := by
  intro hli
  set W := Submodule.span L (range θ)
  let v' : Fin (D + 1) → W := fun i => ⟨v i, hv i⟩
  have h' : LinearIndependent L v' := LinearIndependent.of_comp W.subtype hli
  have : Module.Finite L W := FiniteDimensional.span_of_finite L (Set.finite_range θ)
  have h1 := h'.fintype_card_le_finrank
  have h2 : Module.finrank L W ≤ D := by
    have h := finrank_range_le_card (R := L) (b := θ)
    simpa [Set.finrank] using h
  simp at h1
  omega

lemma isAlgebraic_of_pow_mem_span (L : Subfield P) {D : ℕ} (θ : Fin D → P) (s : P)
    (hs : ∀ n : ℕ, s ^ n ∈ Submodule.span L (range θ)) : IsAlgebraic L s := by
  classical
  have h := not_linearIndependent_of_mem_span L θ (fun i => s ^ (i : ℕ)) fun i => hs i
  rw [Fintype.not_linearIndependent_iff] at h
  obtain ⟨g, hg, i0, hi0⟩ := h
  refine ⟨∑ i : Fin (D + 1), Polynomial.monomial (i : ℕ) (g i), ?_, ?_⟩
  · intro h0
    have hc := congrArg (Polynomial.coeff · (i0 : ℕ)) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i0 (fun j _ hj => if_neg (fun h => hj (Fin.ext h)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at hc
    exact hi0 hc
  · rw [map_sum]
    simp only [Polynomial.aeval_monomial]
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]

end

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
