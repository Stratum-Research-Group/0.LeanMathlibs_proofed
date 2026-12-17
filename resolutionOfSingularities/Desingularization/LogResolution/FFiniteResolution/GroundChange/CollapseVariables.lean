import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorFlowCoefficient
import Desingularization.LogResolution.PolydiscSubstitutions.CenteredLift
import Desingularization.LogResolution.ContractionFlows.CompositumSubfield
import Desingularization.LogResolution.IsometricExtensions.VirtualCoordinatesFiberSystem
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.CollapseVariables
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ArtinSchreierFlows Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

section
variable {R : Type*} [CommRing R] {r : ℕ}

noncomputable def collapseVars (r : ℕ) (R : Type*) [CommRing R] : Fin r ⊕ Fin 1 → MvPowerSeries Unit R :=
  Sum.elim (fun _ => 0) (fun _ => X ())

lemma constantCoeff_collapseVars : ∀ a, constantCoeff (collapseVars r R a) = 0 := by
  rintro (a | a) <;> simp [collapseVars]

lemma hasSubst_collapseVars : HasSubst (collapseVars r R) := hasSubst_of_constantCoeff_zero constantCoeff_collapseVars

lemma exists_inl_ne_zero_or_eq_single_inr (d : Fin r ⊕ Fin 1 →₀ ℕ) :
    (∃ i, d (Sum.inl i) ≠ 0) ∨ d = Finsupp.single (Sum.inr 0) (d (Sum.inr 0)) := by
  by_cases h : ∃ i, d (Sum.inl i) ≠ 0
  · exact Or.inl h
  · refine Or.inr (Finsupp.ext fun a => ?_)
    push Not at h
    rcases a with a | a
    · rw [h a, Finsupp.single_apply, if_neg (by simp)]
    · have : a = 0 := Subsingleton.elim _ _
      subst this; simp

lemma coeff_single_subst_collapseVars (f : MvPowerSeries (Fin r ⊕ Fin 1) R) (m : ℕ) :
    coeff (Finsupp.single () m) (subst (collapseVars r R) f) = coeff (Finsupp.single (Sum.inr 0) m) f := by
  classical
  rw [coeff_subst hasSubst_collapseVars]
  rw [finsum_eq_single _ (Finsupp.single (Sum.inr 0) m)]
  · rw [Finsupp.prod_single_index (by simp)]
    simp [collapseVars, coeff_X_pow]
  · intro d hd
    rcases exists_inl_ne_zero_or_eq_single_inr d with ⟨i, hi⟩ | hd'
    · have : (d.prod fun s e => (collapseVars r R s) ^ e) = 0 :=
        Finset.prod_eq_zero (i := Sum.inl i) (Finsupp.mem_support_iff.2 hi) (by simp [collapseVars, zero_pow hi])
      rw [this, map_zero, smul_zero]
    · rw [hd', Finsupp.prod_single_index (by simp)]
      have hne : d (Sum.inr 0) ≠ m := fun e => hd (by rw [hd', e])
      have h0 : coeff (Finsupp.single () m) ((X () : MvPowerSeries Unit R) ^ d (Sum.inr 0)) = 0 := by
        rw [coeff_X_pow, if_neg]
        intro h
        exact hne (Finsupp.single_injective () h).symm
      simp only [collapseVars, Sum.elim_inr]
      rw [h0, smul_zero]

end

lemma norm_eq_of_norm_sub_lt {F : Type*} [NormedField F] [IsUltrametricDist F] {a b : F}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    have := IsUltrametricDist.norm_add_le_max (a - b) b
    rwa [sub_add_cancel] at this
  have h2 : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    have := IsUltrametricDist.norm_add_le_max (b - a) a
    rwa [sub_add_cancel] at this
  rw [norm_sub_rev] at h2
  rcases le_total ‖a - b‖ ‖b‖ with h3 | h3
  · rw [max_eq_right h3] at h1
    refine le_antisymm h1 ?_
    rcases le_total ‖a - b‖ ‖a‖ with h4 | h4
    · rwa [max_eq_right h4] at h2
    · rw [max_eq_left h4] at h2; linarith
  · linarith

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.CollapseVariables

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ArtinSchreierFlows Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.CollapseVariables

theorem existsIsometricTaylorShift_of_tangentSystem {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hTay : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) : ExistsIsometricTaylorShift k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y hsF heF hkap W Z Om _ _ _ ξ hξ
  classical
  have hsepK : IsSeparatingBasis k t := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF
  have hQp : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  have hKbp : CharP Z.Kb p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff Z.E.Q p x, ← Subtype.coe_inj]; simp⟩
  obtain ⟨T, hT, -⟩ := hTay Z.Kb (Fin (j + 1) ⊕ Fin 1) Z.us Z.opb_s
  let φ : Z.Kb →+* Om := ξ.comp Z.Kb.subtype
  have hφ : ∀ x : Z.Kb, ‖φ x‖ = ‖x‖ := fun x => hξ x
  have hU := (hUU Z.Kb (Fin (j + 1) ⊕ Fin 1) Z.us Z.opb_s Om φ fun x => (hφ x).le).2 inferInstance T hT
  let zz : {δ : Om // ‖δ‖ < 1} → Fin (j + 1) ⊕ Fin 1 → Om := fun δ => Sum.elim (fun _ => 0) (fun _ => δ.1)
  have hz : ∀ δ m, ‖zz δ m‖ ≤ ‖δ.1‖ := by
    intro δ m; rcases m with m | m
    · simp [zz]
    · simp [zz]
  have ex := fun δ : {δ : Om // ‖δ‖ < 1} => hU (zz δ) ‖δ.1‖ (norm_nonneg _) δ.2 (hz δ)
  let xd : {δ : Om // ‖δ‖ < 1} → (Z.Kb →+* Om) := fun δ => Classical.choose (ex δ)
  have hxd := fun δ : {δ : Om // ‖δ‖ < 1} => Classical.choose_spec (ex δ)
  let Rb : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.Kb →+* MvPowerSeries Unit Z.Kb :=
    (substAlgHom (hasSubst_collapseVars (r := j + 1) (R := Z.Kb))).toRingHom
  have hRb : ∀ f, Rb f = subst (collapseVars (j + 1) Z.Kb) f := fun f => by
    simp only [Rb, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  have hRbC : ∀ c, Rb (C c) = C c := fun c => by rw [hRb, subst_C]
  have hRbX : ∀ a, Rb (X a) = collapseVars (j + 1) Z.Kb a := fun a => by rw [hRb, subst_X hasSubst_collapseVars]
  have hRbcc : ∀ f, constantCoeff (Rb f) = constantCoeff f := fun f => by
    rw [hRb]; exact Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation.constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_collapseVars f
  have hsum : ∀ (δ : {δ : Om // ‖δ‖ < 1}) (x : Z.Kb),
      HasSum (fun m : ℕ => φ (coeff (Finsupp.single () m) (Rb (T x))) * δ.1 ^ m) (xd δ x) := by
    intro δ x
    have h := (hxd δ).2.2 x
    have hinj : Function.Injective fun m : ℕ => Finsupp.single (Sum.inr (0 : Fin 1) : Fin (j + 1) ⊕ Fin 1) m :=
      Finsupp.single_injective _
    rw [← hinj.hasSum_iff] at h
    · convert h using 1
      funext m
      simp only [Function.comp_apply]
      rw [hRb, coeff_single_subst_collapseVars, Finsupp.prod_single_index (by simp)]
      rfl
    · intro d hd
      rcases exists_inl_ne_zero_or_eq_single_inr d with ⟨i, hi⟩ | hd'
      · have : (d.prod fun m e => zz δ m ^ e) = 0 :=
          Finset.prod_eq_zero (i := Sum.inl i) (Finsupp.mem_support_iff.2 hi) (by simp [zz, zero_pow hi])
        rw [this, mul_zero]
      · exact absurd ⟨_, hd'.symm⟩ hd
  have hTk : ∀ g, Rb (T (kappaHom Z g)) = C (kappaHom Z g) := by
    intro g
    have key := ringHom_eq_of_det_ne_zero p (kappaHom Z) Y.T.u Y.T.opb.1 Y.T.u (1 : Matrix (Fin (j + 1)) (Fin (j + 1)) Y.T.K')
      (by simp) (fun D _ a => by simp [Matrix.one_apply])
      (Rb.comp (T.comp (kappaHom Z))) ((C : Z.Kb →+* MvPowerSeries Unit Z.Kb).comp (kappaHom Z))
      (fun x => by simp only [RingHom.comp_apply]; rw [hRbcc, hT.const])
      (fun x => by simp)
      (fun a => by
        have e : kappaHom Z (Y.T.u a) = Z.us (Sum.inl a) := Subtype.ext (Z.us_eq.1 a).symm
        simp only [RingHom.comp_apply]
        rw [e, hT.gen, map_add, hRbC, hRbX]
        simp [collapseVars])
    exact congrArg (fun F : Y.T.K' →+* MvPowerSeries Unit Z.Kb => F g) key
  have hlam : embeddingHom Z W.lam = kappaHom Z W.lam :=
    Subtype.ext (by simp [Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation.coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z W.lam (W.apply_eq_C_of_mem_perfectSubfield W.lam W.lam_mem.1)])
  have hTi : ∀ g, Rb (T (embeddingHom Z g)) = MvPowerSeries.map (embeddingHom Z) (W.ψ g) := by
    intro g
    have key := ringHom_eq_of_det_ne_zero p (embeddingHom Z) Y.T.u Y.T.opb.1 (imageGenerators Y) (derivMatrix Y) (det_derivMatrix_ne_zero hVC hsepK Y)
      (fun D hD a => apply_imageGenerators_eq_sum_derivMatrix Y (embeddingHom Z) D hD a)
      (Rb.comp (T.comp (embeddingHom Z))) ((MvPowerSeries.map (embeddingHom Z)).comp W.ψ)
      (fun x => by simp only [RingHom.comp_apply]; rw [hRbcc, hT.const])
      (fun x => by
        simp only [RingHom.comp_apply]
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
        congr 1
        have := W.const x
        rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this)
      (fun a => by
        simp only [RingHom.comp_apply]
        by_cases ha : (a : ℕ) < j
        · have hB : t (Fin.castLE hj a) ∈ baseSubfield k t j :=
            IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj a, by simpa using ha, rfl⟩
          have hψ := W.apply_eq_C_of_base (imageGenerators Y a) _ hB rfl
          have hk := Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation.coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z (imageGenerators Y a) hψ
          have e : embeddingHom Z (imageGenerators Y a) = kappaHom Z (imageGenerators Y a) := Subtype.ext (by simp [hk])
          rw [e, hTk, hψ]
          show C (kappaHom Z (imageGenerators Y a)) = MvPowerSeries.map (embeddingHom Z) (MvPowerSeries.C (imageGenerators Y a))
          rw [map_C, e]
        · have hal : a = Fin.last j := Fin.ext (by simp; omega)
          subst hal
          have hmv := W.mv (imageGenerators Y (Fin.last j)) rfl
          have hk := coeffFieldEmbedding_eq_sub_slope_mul_of_eq_lastCoord Z (imageGenerators Y (Fin.last j)) rfl
          have e : embeddingHom Z (imageGenerators Y (Fin.last j)) = kappaHom Z (imageGenerators Y (Fin.last j)) + kappaHom Z W.lam * startCoordinate Z := by
            apply Subtype.ext
            simp only [coe_embeddingHom, coe_kappaHom, Subfield.coe_add, Subfield.coe_mul, coe_startCoordinate, hk,
              Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation.coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z W.lam (W.apply_eq_C_of_mem_perfectSubfield W.lam W.lam_mem.1)]
            ring
          have hb : T (startCoordinate Z) = C (startCoordinate Z) + X (Sum.inr 0) := hT.gen (Sum.inr 0)
          rw [e, map_add, map_mul, map_add, map_mul, hTk, hTk, hb, map_add, hRbC, hRbX, hmv]
          show _ = MvPowerSeries.map (embeddingHom Z) (MvPowerSeries.C (imageGenerators Y (Fin.last j)) +
            MvPowerSeries.C W.lam * MvPowerSeries.X ())
          rw [map_add, map_mul, map_C, map_C, map_X, ← hlam, e]
          simp only [collapseVars, Sum.elim_inr, map_add, map_mul]
          rw [hlam]
          ring)
    exact congrArg (fun F : Y.T.K' →+* MvPowerSeries Unit Z.Kb => F g) key
  refine ⟨xd, fun δ x => ?_, fun δ x => (hxd δ).2.1 x, fun δ x g hx => ?_, fun δ x hx => ?_, fun δ g x hx => ?_⟩
  · by_cases h0 : x = 0
    · subst h0; simp
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 h0
    have h1 := (hxd δ).2.1 x
    have h2 : ‖xd δ x - φ x‖ < ‖φ x‖ := by
      rw [hφ]
      calc ‖xd δ x - φ x‖ ≤ ‖δ.1‖ * ‖x‖ := h1
        _ < 1 * ‖x‖ := mul_lt_mul_of_pos_right δ.2 hx0
        _ = ‖x‖ := one_mul _
    rw [norm_eq_of_norm_sub_lt h2, hφ]; rfl
  · have ex' : x = kappaHom Z g := Subtype.ext hx
    have h := hsum δ x
    rw [ex', hTk] at h
    have h' : HasSum (fun m : ℕ => φ (coeff (Finsupp.single () m) (C (kappaHom Z g) : MvPowerSeries Unit Z.Kb)) *
        δ.1 ^ m) (φ (kappaHom Z g)) := by
      convert hasSum_single (f := fun m : ℕ => φ (coeff (Finsupp.single () m)
        (C (kappaHom Z g) : MvPowerSeries Unit Z.Kb)) * δ.1 ^ m) 0 (fun m hm => by
          simp [coeff_C, hm]) using 1
      simp [coeff_C]
    rw [ex']
    exact h.unique h'
  · have ex' : x = Z.us (Sum.inr 0) := Subtype.ext (by rw [hx, Z.us_eq.2 0])
    rw [ex', (hxd δ).1 (Sum.inr 0)]
    simp [φ, zz, ← ex', hx]
  · have ex' : x = embeddingHom Z g := Subtype.ext hx
    have h := hsum δ x
    rw [ex', hTi] at h
    rw [ex']
    convert h using 1
    funext m
    rw [coeff_map]
    rfl

theorem existsIsometricTaylorShift {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] : ExistsIsometricTaylorShift k p :=
  existsIsometricTaylorShift_of_tangentSystem FiberSystems.virtualCoordinatesIsFiberSystem FiberSystems.existsUniqueTaylorMap FiberSystems.ringHomUniqueAndDisplaced

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
