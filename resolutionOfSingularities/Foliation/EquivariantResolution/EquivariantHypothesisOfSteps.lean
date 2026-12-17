import Foliation.EquivariantResolution.LiftInductionStatements

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

variable {k : Type u} [Field k]

def derivationIdComp {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p) :
    SchemeDerivation k X (𝟙 X ≫ p) where
  der := θ.der
  isDerivation := by
    rw [Category.id_comp]
    exact θ.isDerivation
  map_restrict := θ.map_restrict

theorem isLift_derivationIdComp_id {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p) :
    (derivationIdComp p θ).IsLift (𝟙 X) θ := by
  intro U V h a
  have hVU : V.1 ≤ U.1 := h
  have e : (𝟙 X : X ⟶ X).appLE U.1 V.1 h = X.presheaf.map (homOfLE hVU).op := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    rfl
  rw [e]
  exact θ.map_restrict U V hVU a

theorem liftsAlong_congr_structureMap {X : Scheme.{u}} (s : BlowupSeq X) (f q : X ⟶ Spec (CommRingCat.of k))
    (hq : q = f) (θ : SchemeDerivation k X f) (θ' : SchemeDerivation k X q) (hθ : θ'.der = θ.der) :
    LiftsAlongBlowupSeq s f θ → LiftsAlongBlowupSeq s q θ' := by
  subst hq
  have : θ' = θ := by
    cases θ; cases θ'; cases hθ; rfl
  subst this
  exact id

theorem equivariantResolutionExists_of_affineRuleLiftsDerivations_existsResolutionRuleFromAffineRule_liftsAlongStrictPullbackSeqIff (hA : AffineRuleLiftsDerivations.{u}) (hR : ExistsResolutionRuleFromAffineRule.{u}) (hT : LiftsAlongStrictPullbackSeqIff.{u}) :
    EquivariantResolutionExists.{u} := by
  obtain ⟨R, h1, h2, h3, hc⟩ := hR
  refine ⟨R, h1, h2, h3, ?_⟩
  intro k _ _ X f _ _ _ _ _ θ
  have hs : IsStrictPullbackSeq (𝟙 X) (kollarAffineRule k X f) (R k X f) :=
    hc k X f X f (𝟙 X) (Category.id_comp f) (fun y => ⟨y, rfl⟩)
  have hsurj : Function.Surjective (𝟙 X : X ⟶ X).base := by
    intro y; exact ⟨y, rfl⟩
  have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ IsOpenImmersion (V.ι ≫ 𝟙 X) := by
    intro x
    refine ⟨⊤, trivial, ?_⟩
    rw [Category.comp_id]
    infer_instance
  have key := hT k X X f (𝟙 X) hsurj hloc (R k X f) (kollarAffineRule k X f) hs θ (derivationIdComp f θ)
    (isLift_derivationIdComp_id f θ)
  have hAff : LiftsAlongBlowupSeq (kollarAffineRule k X f) (𝟙 X ≫ f) (derivationIdComp f θ) :=
    liftsAlong_congr_structureMap _ f _ (Category.id_comp f) θ (derivationIdComp f θ) rfl (hA k X f θ)
  exact key.2 hAff

theorem maxOrderReductionLiftsEveryStage_of_divisorReductionLiftsOfLowerMaxOrder_orderReductionLiftsOfDivisorReduction_maxOrderReductionLiftsOfOrderReduction (hD : DivisorReductionLiftsOfLowerMaxOrder.{u}) (hO : OrderReductionLiftsOfDivisorReduction.{u}) (hM : MaxOrderReductionLiftsOfOrderReduction.{u}) :
    MaxOrderReductionLiftsEveryStage.{u} := by
  intro hres n
  induction n with
  | zero =>
    refine hM hres 0 (hO hres 0 (fun j => hD hres 0 ?_ j))
    intro T _ h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    refine hM hres (n + 1) (hO hres (n + 1) (fun j => hD hres (n + 1) ?_ j))
    intro T hV hd
    exact ih T hV (Nat.lt_succ_iff.mp hd)

end Foliation.EquivariantResolution
