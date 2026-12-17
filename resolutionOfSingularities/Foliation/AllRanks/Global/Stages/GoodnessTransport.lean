import Foliation.AllRanks.Global.Stages.AdmissibleOnZ
import Foliation.AllRanks.Global.FieldCriterion.RootChartBookkeepingGeneric
import Foliation.AllRanks.Global.InvariantIdeals.FreenessAutomorphismTransport
import Foliation.AllRanks.Global.InvariantIdeals.AutomorphismTransportFixingBase

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Transport

variable (K : IntermediateField k E)

theorem apply_mem_autImage (σ : E ≃ₐ[K] E) {C : Subalgebra k E} {x : E} (hx : x ∈ C) : σ x ∈ autImage K σ C :=
  Subalgebra.mem_map.2 ⟨x, hx, rfl⟩

theorem symm_apply_mem_of_mem_autImage (σ : E ≃ₐ[K] E) {C : Subalgebra k E} {y : E} (hy : y ∈ autImage K σ C) : σ.symm y ∈ C := by
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
  have e : σ.symm ((σ.toAlgHom.restrictScalars k) x) = x := σ.symm_apply_apply x
  rw [e]; exact hx

theorem autImage_symm_autImage' (σ : E ≃ₐ[K] E) (C : Subalgebra k E) : autImage K σ.symm (autImage K σ C) = C := by
  ext x
  constructor
  · intro hx
    have h1 := symm_apply_mem_of_mem_autImage K σ.symm hx
    rw [AlgEquiv.symm_symm] at h1
    have h2 := symm_apply_mem_of_mem_autImage K σ h1
    rwa [σ.symm_apply_apply] at h2
  · intro hx
    have h1 : σ x ∈ autImage K σ C := apply_mem_autImage K σ hx
    have h2 := apply_mem_autImage K σ.symm h1
    rwa [σ.symm_apply_apply] at h2

def smapRingHom (σ : E ≃ₐ[K] E) (C : Subalgebra k E) : C →+* autImage K σ C where
  toFun c := ⟨σ c, apply_mem_autImage K σ c.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem coe_smapRingHom_apply (σ : E ≃ₐ[K] E) (C : Subalgebra k E) (c : C) : ((smapRingHom K σ C c : autImage K σ C) : E) = σ c := rfl

theorem smapRingHom_symm_apply (σ : E ≃ₐ[K] E) (C : Subalgebra k E) (y : autImage K σ C) :
    smapRingHom K σ C ⟨σ.symm y, symm_apply_mem_of_mem_autImage K σ y.2⟩ = y :=
  Subtype.ext (by rw [coe_smapRingHom_apply]; exact σ.apply_symm_apply _)

theorem idealSet_eq_image_comap_smapRingHom (σ : E ≃ₐ[K] E) (C : Subalgebra k E) (Q' : Ideal (autImage K σ C)) :
    idealSet Q' = σ '' idealSet (Q'.comap (smapRingHom K σ C)) := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨σ.symm q, ⟨⟨σ.symm q, symm_apply_mem_of_mem_autImage K σ q.2⟩, ?_, rfl⟩, σ.apply_symm_apply _⟩
    show smapRingHom K σ C ⟨σ.symm q, symm_apply_mem_of_mem_autImage K σ q.2⟩ ∈ Q'
    rw [smapRingHom_symm_apply]; exact hq
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨smapRingHom K σ C c, hc, rfl⟩

theorem liesOver_comap_smapRingHom_iff (σ : E ≃ₐ[K] E) (C : Subalgebra k E) (Q' : Ideal (autImage K σ C)) (hQ' : Q'.IsPrime)
    (R : Subalgebra k K) :
    LiesOverPoint K C (Q'.comap (smapRingHom K σ C)) R ↔ LiesOverPoint K (autImage K σ C) Q' R := by
  have hQ : (Q'.comap (smapRingHom K σ C)).IsPrime := Ideal.comap_isPrime _ _
  constructor
  · intro hl
    exact FieldCriterion.liesOver_of_autImage K σ (fun c : C => apply_mem_autImage K σ c.2) hQ' hQ (fun c => Iff.rfl) hl
  · intro hl
    refine FieldCriterion.liesOver_of_autImage K σ.symm (C := autImage K σ C) (B'' := C)
      (fun c => symm_apply_mem_of_mem_autImage K σ c.2) hQ hQ' (fun c => ?_) hl
    show smapRingHom K σ C ⟨σ.symm c, symm_apply_mem_of_mem_autImage K σ c.2⟩ ∈ Q' ↔ c ∈ Q'
    rw [smapRingHom_symm_apply]

theorem apply_mem_locE_autImage (σ : E ≃ₐ[K] E) (C : Subalgebra k E) (Q' : Ideal (autImage K σ C)) (hQ' : Q'.IsPrime)
    {x : E} (hx : x ∈ locE C (Q'.comap (smapRingHom K σ C))) : σ x ∈ locE (autImage K σ C) Q' := by
  have hQ : (Q'.comap (smapRingHom K σ C)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ).1 hx
  refine (InvariantIdeals.mem_localizationAt_iff_div hQ').2 ⟨smapRingHom K σ C a, smapRingHom K σ C b, hb, ?_⟩
  rw [map_div₀, coe_smapRingHom_apply, coe_smapRingHom_apply]

theorem apply_mem_spanIn_locE_autImage (σ : E ≃ₐ[K] E) (C : Subalgebra k E) (Q' : Ideal (autImage K σ C)) (hQ' : Q'.IsPrime)
    (S : Set K) {x : E} (hx : x ∈ spanIn (locE C (Q'.comap (smapRingHom K σ C))) ((fun f : K => (f : E)) '' S)) :
    σ x ∈ spanIn (locE (autImage K σ C) Q') ((fun f : K => (f : E)) '' S) := by
  show σ x ∈ (Submodule.span (locE (autImage K σ C) Q') ((fun f : K => (f : E)) '' S) : Set E)
  have hx' : x ∈ Submodule.span (locE C (Q'.comap (smapRingHom K σ C))) ((fun f : K => (f : E)) '' S) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hf, rfl⟩ := hy
    have : σ (f : E) = (f : E) := σ.commutes f
    rw [this]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have ha : σ (a : E) ∈ locE (autImage K σ C) Q' := apply_mem_locE_autImage K σ C Q' hQ' a.2
    have e : σ (a • y) = (⟨σ (a : E), ha⟩ : locE (autImage K σ C) Q') • σ y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem apply_mem_idealOnChart_autImage (W : Model k K) (J : IdealSheaf k K) (σ : E ≃ₐ[K] E) (C : Subalgebra k E) {b : E}
    (hb : b ∈ idealOnChart K W J C) : σ b ∈ idealOnChart K W J (autImage K σ C) := by
  obtain ⟨hbC, hbQ⟩ := hb
  refine ⟨apply_mem_autImage K σ hbC, fun Q' hQ' => ?_⟩
  have h1 := hbQ (Q'.comap (smapRingHom K σ C)) (Ideal.comap_isPrime _ _)
  have hS : {f | ∃ R ∈ W, LiesOverPoint K (autImage K σ C) Q' R ∧ f ∈ J R} =
      {f | ∃ R ∈ W, LiesOverPoint K C (Q'.comap (smapRingHom K σ C)) R ∧ f ∈ J R} := by
    ext f
    simp only [Set.mem_setOf_eq, liesOver_comap_smapRingHom_iff K σ C Q' hQ']
  rw [hS]
  exact apply_mem_spanIn_locE_autImage K σ C Q' hQ' _ h1

theorem idealOnChart_autImage (W : Model k K) (J : IdealSheaf k K) (σ : E ≃ₐ[K] E) (C : Subalgebra k E) :
    idealOnChart K W J (autImage K σ C) = σ '' idealOnChart K W J C := by
  ext y
  constructor
  · intro hy
    have h1 := apply_mem_idealOnChart_autImage K W J σ.symm (autImage K σ C) hy
    rw [autImage_symm_autImage'] at h1
    exact ⟨σ.symm y, h1, σ.apply_symm_apply y⟩
  · rintro ⟨b, hb, rfl⟩
    exact apply_mem_idealOnChart_autImage K W J σ C hb

theorem autImage_eq_map (σ : E ≃ₐ[K] E) (C : Subalgebra k E) :
    autImage K σ C = C.map (σ.restrictScalars k).toAlgHom :=
  Subalgebra.ext fun _ => Iff.rfl

theorem goodPP1_autImage (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (σ : E ≃ₐ[K] E)
    (C : Subalgebra k E) (hG : goodFnOfIsGood K F X π C) : goodFnOfIsGood K F X π (autImage K σ C) := by
  have hσK : ∀ a ∈ K, (σ.restrictScalars k) a = a := fun a ha => σ.commutes ⟨a, ha⟩
  have hPC : idealOnChart K X π C ⊆ C := fun x hx => hx.1
  obtain ⟨h1, h2⟩ := hG
  have g1 := InvariantIdeals.logDerivationsFreeOfRank_map K F (σ.restrictScalars k) hσK C _ h1
  have g2 := InvariantIdeals.derivations_le_valuationRingIn_map_of_fixes K F (σ.restrictScalars k) hσK C _ hPC h2
  show InvariantIdeals.IsFoliationGood K F (autImage K σ C) (idealOnChart K X π (autImage K σ C))
  rw [idealOnChart_autImage K X π σ C, autImage_eq_map K σ C]
  exact ⟨g1, g2⟩

theorem autImage_awayE_eq_awayE_apply (σ : E ≃ₐ[K] E) (C : Subalgebra k E) (g : E) :
    autImage K σ (awayE C g) = awayE (autImage K σ C) (σ g) := by
  rw [autImage_eq_map, autImage_eq_map]
  exact InvariantIdeals.awayIn_map (σ.restrictScalars k) C g

end Transport

end Foliation.AllRanks.Global.Stages
