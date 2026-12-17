import Desingularization.LogResolution.OrthonormalFrames.BoundedSeriesMap
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

def finSumVerticalEquiv {n j : ℕ} (hj : j ≤ n) : Fin n ≃ Fin j ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n j where
  toFun i := if h : (i : ℕ) < j then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, by omega⟩
  invFun := Sum.elim (Fin.castLE hj) Subtype.val
  left_inv i := by
    by_cases h : (i : ℕ) < j
    · simp only [dif_pos h, Sum.elim_inl]; exact Fin.ext rfl
    · simp only [dif_neg h, Sum.elim_inr]
  right_inv s := by
    rcases s with m | v
    · dsimp only [Sum.elim_inl]
      split_ifs with h
      · rfl
      · exact absurd (by simp [m.2]) h
    · dsimp only [Sum.elim_inr]
      split_ifs with h
      · exact absurd h (by have := v.2; omega)
      · rfl

lemma finSumVerticalEquiv_of_lt {n j : ℕ} (hj : j ≤ n) (i : Fin n) (h : (i : ℕ) < j) : finSumVerticalEquiv hj i = Sum.inl ⟨i, h⟩ := by
  simp [finSumVerticalEquiv, h]

lemma finSumVerticalEquiv_of_not_lt {n j : ℕ} (hj : j ≤ n) (i : Fin n) (h : ¬ (i : ℕ) < j) : finSumVerticalEquiv hj i = Sum.inr ⟨i, by omega⟩ := by
  simp [finSumVerticalEquiv, h]

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)
  {H H2 Q : Type u} [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q) (hχ : ∀ x, ‖χ x‖ = ‖x‖)

include hχ in
lemma isOrthonormalPBasis_coordinate_image (z : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → O2) (hz : ∀ m, (z m : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H) = X m)
    (hopb2 : ∀ c : Fin j → O2, (∀ i, (c i : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H) = C (f' (G.ψ (G.u i)))) →
      Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun i => ζ (c i)) fun m => ζ (z m))) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i : Fin n =>
      (⟨χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ (Gn.u i)), ⟨_, rfl⟩⟩ : χ.fieldRange)) := by
  have h1 := hopb2 (fun i => constBounded O2 hO2 (f' (G.ψ (G.u i)))) (fun i => rfl)
  have h2 := isOrthonormalPBasis_map_ringEquiv χ.rangeRestrictFieldEquiv (norm_rangeRestrictFieldEquiv χ hχ) h1
  have h3 := isOrthonormalPBasis_comp_equiv (finSumVerticalEquiv hj) h2
  have key : (fun i : Fin n => (⟨χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ (Gn.u i)), ⟨_, rfl⟩⟩ : χ.fieldRange)) =
      (fun s => χ.rangeRestrictFieldEquiv
        (Sum.elim (fun i => ζ (constBounded O2 hO2 (f' (G.ψ (G.u i))))) (fun m => ζ (z m)) s)) ∘ finSumVerticalEquiv hj := by
    funext i
    apply Subtype.ext
    rw [Function.comp_apply, coe_rangeRestrictFieldEquiv_apply]
    by_cases h : (i : ℕ) < j
    · rw [finSumVerticalEquiv_of_lt hj i h, Sum.elim_inl]
      have hu : ((Gn.u i : Gn.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj ((G.u ⟨i, h⟩ : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        rw [Gn.u_eq, G.u_eq, baseToAll_X]; rfl
      rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ _ _ hu]; rfl
    · rw [finSumVerticalEquiv_of_not_lt hj i h, Sum.elim_inr]
      simp only [seriesEmbeddingCompletion, RingHom.comp_apply]
      congr 2
      apply Subtype.ext
      rw [coe_verticalExpansionHom, hz, verticalExpansion_eq_X_of_eq_X hj G Gn f' (Gn.u i) ⟨i, by omega⟩ (Gn.u_eq i)]
  rw [key]; exact h3

include hχ in
lemma isClosed_fieldRange [CompleteSpace H2] : IsClosed (χ.fieldRange : Set Q) := by
  rw [RingHom.coe_fieldRange]
  exact (AddMonoidHomClass.isometry_of_norm χ hχ).isClosedEmbedding.isClosed_range

end

lemma cardLtResidueField_fieldRange_sup {k K Q H2 : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [Algebra k Q] [NormedField H2] (χ : H2 →+* Q) (η : K →ₐ[k] Q)
    (hc : max (Cardinal.mk H2 + Cardinal.mk K) Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)) :
    DeckTransformations.CardLtResidueField ((χ.fieldRange ⊔ η.fieldRange.toSubfield : Subfield Q) : Set Q) := by
  have hle : (χ.fieldRange ⊔ η.fieldRange.toSubfield : Subfield Q) ≤
      Subfield.closure (Set.range χ ∪ Set.range η) := by
    refine sup_le ?_ ?_
    · rintro x ⟨y, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
    · rintro x ⟨y, rfl⟩; exact Subfield.subset_closure (Or.inr ⟨y, rfl⟩)
  refine ⟨lt_of_le_of_lt ?_ hc, lt_of_le_of_lt (le_max_right _ _) hc⟩
  calc Cardinal.mk ((χ.fieldRange ⊔ η.fieldRange.toSubfield : Subfield Q) : Set Q)
      ≤ Cardinal.mk (Subfield.closure (Set.range χ ∪ Set.range η) : Set Q) :=
        Cardinal.mk_le_mk_of_subset hle
    _ ≤ max (Cardinal.mk (Set.range χ ∪ Set.range η : Set Q)) Cardinal.aleph0 :=
        Subfield.cardinalMk_closure_le_max _
    _ ≤ max (Cardinal.mk H2 + Cardinal.mk K) Cardinal.aleph0 := by
        refine max_le_max ((Cardinal.mk_union_le _ _).trans (add_le_add ?_ ?_)) le_rfl
        · exact Cardinal.mk_range_le
        · exact Cardinal.mk_range_le

lemma exists_algHom_extension_of_radicial {k K Q : Type*} [Field k] [Field K] [Field Q] [Algebra k K] [Algebra k Q] {p : ℕ}
    [Fact p.Prime] [CharP K p] [CharP Q p] [PerfectRing Q p] (M : IntermediateField k K) (a : ℕ)
    (hM : ∀ g : K, g ^ p ^ a ∈ M) (φ : M →+* Q) (hk : ∀ c : k, φ (algebraMap k M c) = algebraMap k Q c) :
    ∃ η : K →ₐ[k] Q, ∀ h : M, η h = φ h := by
  let F := iterateFrobeniusEquiv Q p a
  have hF : ∀ x : Q, F.symm (x ^ p ^ a) = x := fun x => by
    rw [← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply]; exact F.symm_apply_apply x
  let η : K →+* Q :=
    { toFun := fun g => F.symm (φ ⟨g ^ p ^ a, hM g⟩)
      map_one' := by
        have : (⟨(1 : K) ^ p ^ a, hM 1⟩ : M) = 1 := Subtype.ext (by simp)
        simp only [this, map_one]
      map_mul' := fun x y => by
        have : (⟨(x * y) ^ p ^ a, hM _⟩ : M) = ⟨x ^ p ^ a, hM x⟩ * ⟨y ^ p ^ a, hM y⟩ :=
          Subtype.ext (by simp [mul_pow])
        simp only [this, map_mul]
      map_zero' := by
        have : (⟨(0 : K) ^ p ^ a, hM 0⟩ : M) = 0 :=
          Subtype.ext (by simp [zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero)])
        simp only [this, map_zero]
      map_add' := fun x y => by
        have : (⟨(x + y) ^ p ^ a, hM _⟩ : M) = ⟨x ^ p ^ a, hM x⟩ + ⟨y ^ p ^ a, hM y⟩ :=
          Subtype.ext (by simp [add_pow_char_pow])
        simp only [this, map_add] }
  have hext : ∀ h : M, η h = φ h := by
    intro h
    have : (⟨(h : K) ^ p ^ a, hM _⟩ : M) = h ^ p ^ a := Subtype.ext (by simp)
    show F.symm (φ ⟨(h : K) ^ p ^ a, hM _⟩) = φ h
    rw [this, map_pow, hF]
  refine ⟨{ η with commutes' := fun c => ?_ }, hext⟩
  show η (algebraMap k K c) = algebraMap k Q c
  have := hext (algebraMap k M c)
  rw [hk] at this
  exact this

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion
