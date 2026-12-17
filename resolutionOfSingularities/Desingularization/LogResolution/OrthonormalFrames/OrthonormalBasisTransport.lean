import Desingularization.LogResolution.OrthonormalFrames.ResidueClassesConstant
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalBasisOverAdjoin
import Desingularization.LogResolution.OrthonormalFrames.CompletedSeriesConstantSubfield
open scoped NNReal Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.ReductionRelations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis Desingularization.LogResolution.DeckTransformations.CompletedCompositum

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

private lemma isOrthonormalPBasis_map_ringEquiv {E E' : Type u} [NormedField E] [NormedField E'] {σ : Type} [Fintype σ]
    [DecidableEq σ] (f : E ≃+* E') (hf : ∀ x, ‖f x‖ = ‖x‖) {u : σ → E} (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => f (u i)) := by
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := h.1 (f.symm x)
    refine ⟨fun I => f (a I), ?_⟩
    have h1 := congrArg f ha
    rw [RingEquiv.apply_symm_apply] at h1
    rw [h1, map_sum]
    simp only [map_mul, map_prod, map_pow]
  · have hs : ∀ y, ‖f.symm y‖ = ‖y‖ := fun y => by rw [← hf, RingEquiv.apply_symm_apply]
    obtain ⟨h1, h2⟩ := h.2 (fun I => f.symm (a I)) J
    refine ⟨?_, fun i => by rw [hf]; exact h2 i⟩
    have e : f (∑ I, (∏ m, u m ^ (I m : ℕ)) * (f.symm (a I)) ^ p) =
        ∑ I, (∏ m, f (u m) ^ (I m : ℕ)) * a I ^ p := by
      simp only [map_sum, map_mul, map_prod, map_pow, RingEquiv.apply_symm_apply]
    rw [hs] at h1
    rw [← e, hf]; exact h1

private def coeffFieldEquivComap (T : SettingWithHull p η n n' j m) : T.K' ≃+* (T.K'.comap T.KK.subtype) where
  toFun c := ⟨⟨c, T.le₂ c.2⟩, c.2⟩
  invFun c := ⟨c.1.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem exists_orthonormalBasis_of_existsOrthonormalBasisOverAdjoin [Fact p.Prime] [CharP P p] (hSW : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsOrthonormalBasisOverAdjoin.{u} p) (T : SettingWithHull p η n n' j m)
    (wK : Fin m → T.KK) (hwF : ∀ i, (wK i : P) ∈ closure (Subfield.closure ((T.K' : Set P) ∪ Set.range η) : Set P))
    (hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1) (hG : IsGaussVariables T.K' (fun i => (wK i : P))) (Kc : Subfield P)
    (hKc : (Kc : Set P) = closure (adjoinVariables T.K' (fun i => (wK i : P)) : Set P)) :
    ∃ (d : ℕ) (b : Fin d → P),
      (∀ i, b i ∈ closure (Subfield.closure ((T.K' : Set P) ∪ Set.range η) : Set P) ∧ ‖b i‖ = 1) ∧
      (∀ c : Fin d → P, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖) ∧
      ∀ a ∈ closure (Subfield.closure ((T.K' : Set P) ∪ Set.range η) : Set P),
        ∃ c : Fin d → P, (∀ i, c i ∈ Kc) ∧ a = ∑ i, c i * b i := by
  classical
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  haveI : CompleteSpace T.KK := by exact T.closed.completeSpace_coe
  haveI : CharP T.KK p := (RingHom.charP_iff_charP T.KK.subtype p).2 inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (η : K →+* P) p).2 inferInstance
  have hK'c : IsClosed ((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) := by
    haveI : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
    exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed.preimage continuous_subtype_val
  have hsph : Desingularization.AbsorbingWords.SphericallyComplete (T.K'.comap T.KK.subtype) :=
    AdjoinRangeClosure.sphericallyComplete_of_isometry_of_surjective (coeffFieldEquivComap T) (Isometry.of_dist_eq fun _ _ => rfl) (coeffFieldEquivComap T).surjective T.sph
  have hval : ∀ r : ℝ, 0 ≤ r → ∃ a ∈ T.K'.comap T.KK.subtype, ‖a‖ = r := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr
    exact ⟨⟨x, T.le₂ (T.le₁ hx)⟩, T.le₁ hx, hxr⟩
  have hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => coeffFieldEquivComap T (T.u i)) := isOrthonormalPBasis_map_ringEquiv (coeffFieldEquivComap T) (fun _ => rfl) T.opb
  obtain ⟨y, hy⟩ := T.ysep
  have himg : ∀ z ∈ Subfield.closure ((T.K' : Set P) ∪ Set.range η),
      z ∈ (Subtype.val : T.KK → P) '' (Subfield.closure
        (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range (pBasisDatum T y hy).x) : Set T.KK) := by
    intro z hz
    have hle : Subfield.closure ((T.K' : Set P) ∪ Set.range η) ≤ (Subfield.closure
        (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range (pBasisDatum T y hy).x)).map T.KK.subtype := by
      refine Subfield.closure_le.2 (Set.union_subset (fun a ha => ?_) ?_)
      · exact ⟨⟨a, T.le₂ ha⟩, Subfield.subset_closure (Or.inl ha), rfl⟩
      · rintro _ ⟨h, rfl⟩
        exact ⟨⟨η h, T.L_le h⟩, Subfield.subset_closure (Or.inr ⟨h, rfl⟩), rfl⟩
    obtain ⟨x, hx, hxz⟩ := hle hz
    exact ⟨x, hx, hxz⟩
  have hSP : ∀ x ∈ (Subfield.closure
        (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range (pBasisDatum T y hy).x) : Set T.KK),
      (x : P) ∈ Subfield.closure ((T.K' : Set P) ∪ Set.range η) := by
    intro x hx
    have hle : Subfield.closure
        (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range (pBasisDatum T y hy).x) ≤
        (Subfield.closure ((T.K' : Set P) ∪ Set.range η)).comap T.KK.subtype := by
      refine Subfield.closure_le.2 (Set.union_subset (fun c hc => Subfield.subset_closure (Or.inl hc)) ?_)
      rintro _ ⟨h, rfl⟩
      exact Subfield.subset_closure (Or.inr ⟨h, rfl⟩)
    exact hle hx
  have hSKK : ∀ z ∈ closure (Subfield.closure ((T.K' : Set P) ∪ Set.range η) : Set P), z ∈ T.KK := by
    refine fun z hz => closure_minimal (fun x hx => ?_) T.closed hz
    have hle : Subfield.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK :=
      Subfield.closure_le.2 (Set.union_subset (fun c hc => T.le₂ hc) (by rintro _ ⟨h, rfl⟩; exact T.L_le h))
    exact hle hx
  have hF : ∀ (z : T.KK), (z : P) ∈ closure (Subfield.closure ((T.K' : Set P) ∪ Set.range η) : Set P) →
      z ∈ (pBasisDatum T y hy).completedCompositum := by
    intro z hz
    show z ∈ closure (_ : Set T.KK)
    rw [closure_subtype]
    exact closure_mono himg hz
  have hwD : ∀ i, wK i ∈ (pBasisDatum T y hy).completedCompositum ∧ ‖wK i‖ ≤ 1 := fun i => ⟨hF _ (hwF i), hw1 i⟩
  have hGE : IsGaussVariables (T.K'.comap T.KK.subtype) wK := by
    refine ⟨fun i => hw1 i, fun G hGc I => ?_⟩
    have h1 := hG.2 (G.map T.KK.subtype) (fun I => by rw [MvPolynomial.coeff_map]; exact hGc I) I
    rw [MvPolynomial.coeff_map, MvPolynomial.eval_map] at h1
    have e : MvPolynomial.eval₂ T.KK.subtype (fun i => (wK i : P)) G = ((MvPolynomial.eval wK G : T.KK) : P) := by
      have h2 := MvPolynomial.eval₂_comp_left T.KK.subtype (RingHom.id T.KK) wK G
      rw [RingHom.comp_id] at h2
      exact h2.symm
    rw [e] at h1
    exact h1
  have hsw : ∃ (d : ℕ) (b : Fin d → T.KK), (∀ i, b i ∈ (pBasisDatum T y hy).completedCompositum ∧ ‖b i‖ = 1) ∧
      (∀ c : Fin d → T.KK, (∀ i, c i ∈ closure (Subfield.closure
          (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range wK) : Set T.KK)) →
        ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖) ∧
      ∀ a ∈ (pBasisDatum T y hy).completedCompositum, ∃ c : Fin d → T.KK, (∀ i, c i ∈ closure (Subfield.closure
          (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range wK) : Set T.KK)) ∧
        a = ∑ i, c i * b i :=
    hSW T.KK (T.K'.comap T.KK.subtype) hK'c hsph hval (fun i => coeffFieldEquivComap T (T.u i)) hopb K (pBasisDatum T y hy) wK hwD hGE
  obtain ⟨d, b, hb, horth, hspan⟩ := hsw
  have hRat : ∀ z ∈ (adjoinVariables T.K' (fun i => (wK i : P)) : Set P), z ∈ (Subtype.val : T.KK → P) '' (Subfield.closure
      (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range wK) : Set T.KK) := by
    intro z hz
    have hle : adjoinVariables T.K' (fun i => (wK i : P)) ≤ (Subfield.closure
        (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range wK)).map T.KK.subtype := by
      refine sup_le (fun a ha => ⟨⟨a, T.le₂ ha⟩, Subfield.subset_closure (Or.inl ha), rfl⟩) ?_
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨wK i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩), rfl⟩
    obtain ⟨x, hx, hxz⟩ := hle hz
    exact ⟨x, hx, hxz⟩
  have hRat' : ∀ x ∈ (Subfield.closure
      (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range wK) : Set T.KK),
      (x : P) ∈ adjoinVariables T.K' (fun i => (wK i : P)) := by
    intro x hx
    have hle : Subfield.closure (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range wK) ≤
        (adjoinVariables T.K' (fun i => (wK i : P))).comap T.KK.subtype := by
      refine Subfield.closure_le.2 (Set.union_subset (fun c hc => ?_) ?_)
      · exact (le_sup_left : T.K' ≤ adjoinVariables T.K' (fun i => (wK i : P))) hc
      · rintro _ ⟨i, rfl⟩
        exact (le_sup_right : Subfield.closure (Set.range fun i => (wK i : P)) ≤ adjoinVariables T.K' _)
          (Subfield.subset_closure ⟨i, rfl⟩)
    exact hle hx
  have hKcKK : ∀ c ∈ Kc, c ∈ T.KK := by
    intro c hc
    rw [← SetLike.mem_coe, hKc] at hc
    refine closure_minimal (fun x hx => ?_) T.closed hc
    have hle : adjoinVariables T.K' (fun i => (wK i : P)) ≤ T.KK :=
      sup_le T.le₂ (Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact (wK i).2))
    exact hle hx
  have hcoe : ∀ c : Fin d → T.KK, ((∑ i', c i' * b i' : T.KK) : P) = ∑ i', (c i' : P) * (b i' : P) := by
    intro c; push_cast; rfl
  refine ⟨d, fun i => (b i : P), fun i => ⟨?_, (hb i).2⟩, fun c hc i => ?_, fun a ha => ?_⟩
  · have h1 := (hb i).1
    change b i ∈ closure (_ : Set T.KK) at h1
    rw [closure_subtype] at h1
    refine closure_mono (fun z hz => ?_) h1
    obtain ⟨x, hx, rfl⟩ := hz
    exact hSP x hx
  · set c' : Fin d → T.KK := fun i => ⟨c i, hKcKK _ (hc i)⟩ with hc'
    have hc'm : ∀ i, c' i ∈ closure (Subfield.closure
        (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range wK) : Set T.KK) := by
      intro i
      rw [closure_subtype]
      have := hc i
      rw [← SetLike.mem_coe, hKc] at this
      exact closure_mono hRat this
    have h1 := horth c' hc'm i
    have h2 := hcoe c'
    change ‖((c' i : T.KK) : P)‖ ≤ ‖((∑ i', c' i' * b i' : T.KK) : P)‖ at h1
    rw [h2] at h1
    exact h1
  · set a' : T.KK := ⟨a, hSKK a ha⟩ with ha'
    obtain ⟨c, hcm, hac⟩ := hspan a' (hF a' ha)
    refine ⟨fun i => (c i : P), fun i => ?_, ?_⟩
    · have h1 := hcm i
      rw [closure_subtype] at h1
      rw [← SetLike.mem_coe, hKc]
      refine closure_mono (fun z hz => ?_) h1
      obtain ⟨x, hx, rfl⟩ := hz
      exact hRat' x hx
    · have := congrArg (fun t : T.KK => (t : P)) hac
      simp only [ha'] at this
      rw [this, hcoe]

end

end Desingularization.LogResolution.DeckTransformations.ReductionRelations
