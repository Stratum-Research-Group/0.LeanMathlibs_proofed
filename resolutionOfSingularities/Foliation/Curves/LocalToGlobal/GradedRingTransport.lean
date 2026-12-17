import Mathlib

namespace Foliation.Curves.LocalToGlobal

open DirectSum

variable {ι A B : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing A] [CommRing B]

def ringEquivMapGrading (e : A ≃+* B) (𝒜 : ι → AddSubgroup A) (χ : ι) : AddSubgroup B :=
  (𝒜 χ).map e.toAddMonoidHom

theorem mem_ringEquivMapGrading (e : A ≃+* B) (𝒜 : ι → AddSubgroup A) (χ : ι) (y : B) :
    y ∈ ringEquivMapGrading e 𝒜 χ ↔ e.symm y ∈ 𝒜 χ := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨e.symm y, h, by simp⟩

def ringEquivMapGradingPieceEquiv (e : A ≃+* B) (𝒜 : ι → AddSubgroup A) (χ : ι) : 𝒜 χ ≃+ ringEquivMapGrading e 𝒜 χ where
  toFun x := ⟨e x, ⟨x, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y, (mem_ringEquivMapGrading e 𝒜 χ y).mp y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp

theorem isInternal_ringEquivMapGrading (e : A ≃+* B) (𝒜 : ι → AddSubgroup A) (h : DirectSum.IsInternal 𝒜) :
    DirectSum.IsInternal (ringEquivMapGrading e 𝒜) := by
  classical
  let φ : (⨁ χ, 𝒜 χ) →+ (⨁ χ, ringEquivMapGrading e 𝒜 χ) :=
    DirectSum.toAddMonoid fun χ => (DirectSum.of (fun χ => ringEquivMapGrading e 𝒜 χ) χ).comp (ringEquivMapGradingPieceEquiv e 𝒜 χ).toAddMonoidHom
  let φ' : (⨁ χ, ringEquivMapGrading e 𝒜 χ) →+ (⨁ χ, 𝒜 χ) :=
    DirectSum.toAddMonoid fun χ => (DirectSum.of (fun χ => 𝒜 χ) χ).comp (ringEquivMapGradingPieceEquiv e 𝒜 χ).symm.toAddMonoidHom
  have h1 : φ'.comp φ = AddMonoidHom.id _ := DirectSum.addHom_ext fun χ x => by simp [φ, φ']
  have h2 : φ.comp φ' = AddMonoidHom.id _ := DirectSum.addHom_ext fun χ x => by simp [φ, φ']
  have h3 : (DirectSum.coeAddMonoidHom (ringEquivMapGrading e 𝒜)).comp φ =
      (e.toAddMonoidHom).comp (DirectSum.coeAddMonoidHom 𝒜) :=
    DirectSum.addHom_ext fun χ x => by simp [φ, ringEquivMapGradingPieceEquiv]
  have key : ∀ y, DirectSum.coeAddMonoidHom (ringEquivMapGrading e 𝒜) y = e (DirectSum.coeAddMonoidHom 𝒜 (φ' y)) := by
    intro y
    have e1 : φ (φ' y) = y := by
      have := congrArg (fun f => f y) h2; simpa using this
    conv_lhs => rw [← e1]
    have := congrArg (fun f => f (φ' y)) h3
    simpa using this
  have hφ' : Function.Bijective φ' := by
    refine ⟨fun a b hab => ?_, fun z => ⟨φ z, ?_⟩⟩
    · have := congrArg φ hab
      have ha := congrArg (fun f => f a) h2
      have hb := congrArg (fun f => f b) h2
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at ha hb
      rw [← ha, ← hb, this]
    · have := congrArg (fun f => f z) h1; simpa using this
  unfold DirectSum.IsInternal
  have hk : (DirectSum.coeAddMonoidHom (ringEquivMapGrading e 𝒜) : _ → B) =
      e ∘ (DirectSum.coeAddMonoidHom 𝒜 : _ → A) ∘ φ' := funext key
  rw [hk]
  exact e.bijective.comp (h.comp hφ')

theorem gradedMonoid_ringEquivMapGrading (e : A ≃+* B) (𝒜 : ι → AddSubgroup A) [SetLike.GradedMonoid 𝒜] :
    SetLike.GradedMonoid (ringEquivMapGrading e 𝒜) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, by simp⟩
  mul_mem := by
    rintro χ ψ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, SetLike.GradedMul.mul_mem hx hy, by simp⟩

@[reducible] noncomputable def ringEquivGradedRing (e : A ≃+* B) (𝒜 : ι → AddSubgroup A) [GradedRing 𝒜] :
    GradedRing (ringEquivMapGrading e 𝒜) :=
  { gradedMonoid_ringEquivMapGrading e 𝒜, (isInternal_ringEquivMapGrading e 𝒜 (DirectSum.Decomposition.isInternal 𝒜)).chooseDecomposition with }

end Foliation.Curves.LocalToGlobal
