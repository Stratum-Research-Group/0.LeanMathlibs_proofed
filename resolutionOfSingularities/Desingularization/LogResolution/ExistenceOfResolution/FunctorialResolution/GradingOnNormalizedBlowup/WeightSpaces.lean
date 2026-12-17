import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GenerationUnderPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
open AlgebraicGeometry CategoryTheory

universe u

section

@[reducible] noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal {S : Type u} [CommRing S] (𝒜 : ℤ → AddSubgroup S)
    (hi : DirectSum.IsInternal 𝒜) (hm : SetLike.GradedMonoid 𝒜) : GradedRing 𝒜 :=
  { hm, hi.chooseDecomposition with }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inv_mem_of_mem_of_mul_eq_one {S : Type u} [CommRing S] (𝒜 : ℤ → AddSubgroup S)
    (hi : DirectSum.IsInternal 𝒜) (hm : SetLike.GradedMonoid 𝒜) {u v : S} {d : ℤ} (hu : u ∈ 𝒜 d)
    (huv : u * v = 1) : v ∈ 𝒜 (-d) := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal 𝒜 hi hm
  have h1 : (DirectSum.decompose 𝒜 (u * v) (d + -d) : S) = u * DirectSum.decompose 𝒜 v (-d) :=
    DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hu
  rw [huv, add_neg_cancel, DirectSum.decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem] at h1
  have key : v = (DirectSum.decompose 𝒜 v (-d) : S) := by
    calc v = v * (u * DirectSum.decompose 𝒜 v (-d)) := by rw [← h1, mul_one]
      _ = (u * v) * DirectSum.decompose 𝒜 v (-d) := by ring
      _ = _ := by rw [huv, one_mul]
  rw [key]
  exact (DirectSum.decompose 𝒜 v (-d)).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.isInternal_of_iSupIndep {G : Type u} [AddCommGroup G] (A : ℤ → AddSubgroup G) (hind : iSupIndep A)
    (hspan : ∀ x : G, x ∈ ⨆ m, A m) : DirectSum.IsInternal A := by
  refine ⟨hind.dfinsuppSumAddHom_injective, fun x => ?_⟩
  refine AddSubgroup.iSup_induction A (C := fun x => x ∈ Set.range (DirectSum.coeAddMonoidHom A)) (hspan x)
    (fun i y hy => ⟨DirectSum.of (fun i => A i) i ⟨y, hy⟩, DirectSum.coeAddMonoidHom_of _ _ _⟩)
    ⟨0, map_zero _⟩ ?_
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, map_add _ _ _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict {Y : Scheme.{u}} {A B C : Y.Opens} (h1 : B ≤ A) (h2 : C ≤ B) (x : Γ(Y, A)) :
    Y.presheaf.map (homOfLE h2).op (Y.presheaf.map (homOfLE h1).op x) =
      Y.presheaf.map (homOfLE (h2.trans h1)).op x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict {X Y : Scheme.{u}} (F : Y ⟶ X) {A B : X.Opens} (hAB : A ≤ B) (x : Γ(X, B)) :
    F.app A (X.presheaf.map (homOfLE hAB).op x) =
      Y.presheaf.map (homOfLE (F.preimage_mono hAB)).op (F.app B x) := by
  have h := congrArg (fun φ => φ.hom x) (F.naturality (homOfLE hAB).op)
  simpa using h

section
variable {X W : Scheme.{u}} (π : W ⟶ X) (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (O : X.Opens)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace (V : W.Opens) (m : ℤ) : AddSubgroup Γ(W, V) where
  carrier := {c | ∀ U ∈ g.St, ∀ (_ : U.1 ≤ O) (h2 : π ⁻¹ᵁ U.1 ≤ V), ∃ s ∈ g.wt U m,
    π.app U.1 s = W.presheaf.map (homOfLE h2).op c}
  zero_mem' := fun U _ _ _ => ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    intro a b ha hb U hU h1 h2
    obtain ⟨s, hs, e⟩ := ha U hU h1 h2
    obtain ⟨t, ht, f⟩ := hb U hU h1 h2
    exact ⟨s + t, add_mem hs ht, by rw [map_add, map_add, e, f]⟩
  neg_mem' := by
    intro a ha U hU h1 h2
    obtain ⟨s, hs, e⟩ := ha U hU h1 h2
    exact ⟨-s, neg_mem hs, by rw [map_neg, map_neg, e]⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsCoveredByPreimages (V : W.Opens) : Prop :=
  ∀ x ∈ V, x ∈ π ⁻¹ᵁ O → ∃ U ∈ g.St, U.1 ≤ O ∧ π ⁻¹ᵁ U.1 ≤ V ∧ x ∈ π ⁻¹ᵁ U.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens : Set W.affineOpens :=
  {V | (∃ U ∈ g.St, V.1 ≤ π ⁻¹ᵁ U.1) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsCoveredByPreimages π g O V.1 ∧ ∀ c : Γ(W, V.1), c ∈ ⨆ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V.1 m}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pulledGrading : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading W := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens π g O, fun V m => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V.1 m⟩

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver : Prop where
  grading_ok : g.IsGradedCover
  isIso_restrict : ∀ U : X.Opens, U ≤ O → IsIso (π ∣_ U)
  eq_zero_of_restrict_eq_zero : ∀ (V : W.Opens) (c : Γ(W, V)), W.presheaf.map (homOfLE (inf_le_left : V ⊓ π ⁻¹ᵁ O ≤ V)).op c = 0 → c = 0
  isSeparated : IsSeparated π

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GradedOpensCover : Prop := ∀ U ∈ g.St, ∀ x : W, x ∈ π ⁻¹ᵁ U.1 → ∃ V ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens π g O, x ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ U.1

variable {π g O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_bijective (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) {U : X.Opens} (hU : U ≤ O) : Function.Bijective (π.app U).hom := by
  have : IsIso (π ∣_ U) := H.isIso_restrict U hU
  have h1 : IsIso ((π ∣_ U).app ⊤) := Scheme.Hom.isIso_app _ _ (by
    intro x _
    refine ⟨(inv (π ∣_ U)).base x, ?_⟩
    show ((inv (π ∣_ U)) ≫ (π ∣_ U)) x = x
    rw [IsIso.inv_hom_id]
    rfl)
  change IsIso ((π ∣_ U).appTop) at h1
  rw [morphismRestrict_appTop] at h1
  have h2 : IsIso (π.app (U.ι ''ᵁ ⊤)) := @IsIso.of_isIso_comp_right _ _ _ _ _ (π.app (U.ι ''ᵁ ⊤)) _
    (by rw [eqToHom_op, eqToHom_map]; exact CategoryTheory.instIsIsoEqToHom _) h1
  rw [Scheme.Opens.ι_image_top] at h2
  exact ConcreteCategory.bijective_of_isIso _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.le_of_preimage_le (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) {U1 U2 : X.Opens} (h1 : U1 ≤ O) (h : π ⁻¹ᵁ U1 ≤ π ⁻¹ᵁ U2) :
    U1 ≤ U2 := by
  intro x hx
  have : IsIso (π ∣_ U1) := H.isIso_restrict U1 h1
  set y := (inv (π ∣_ U1)).base ⟨x, hx⟩
  have hy : (π ∣_ U1).base y = ⟨x, hx⟩ := by
    show ((inv (π ∣_ U1)) ≫ (π ∣_ U1)) _ = _
    rw [IsIso.inv_hom_id]; rfl
  have e := congrArg (fun f => f.base y) (morphismRestrict_ι π U1)
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e
  rw [hy] at e
  have hw : π ((π ⁻¹ᵁ U1).ι y) ∈ U2 := h y.2
  rw [← e] at hw
  exact hw

end

section
variable {X W : Scheme.{u}} {π : W ⟶ X} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {O : X.Opens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace_gradedMonoid (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) (V : W.Opens) : SetLike.GradedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V) where
  one_mem := by
    intro U hU h1 h2
    have h := ((H.grading_ok.2.2.1 U hU).2).one_mem
    exact ⟨1, h, by rw [map_one, map_one]⟩
  mul_mem := by
    intro i j a b ha hb U hU h1 h2
    obtain ⟨s, hs, e⟩ := ha U hU h1 h2
    obtain ⟨t, ht, f⟩ := hb U hU h1 h2
    have h := ((H.grading_ok.2.2.1 U hU).2).mul_mem hs ht
    exact ⟨s * t, h, by rw [map_mul, map_mul, e, f]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpace {V1 V2 : W.Opens} (h : V2 ≤ V1) {m : ℤ} {c : Γ(W, V1)} (hc : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V1 m) :
    W.presheaf.map (homOfLE h).op c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V2 m := by
  intro U hU h1 h2
  obtain ⟨s, hs, e⟩ := hc U hU h1 (h2.trans h)
  exact ⟨s, hs, by rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pullback_mem_weightSpace (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) {U : X.affineOpens} (hU : U ∈ g.St) {V : W.Opens} (hV : V ≤ π ⁻¹ᵁ U.1)
    {l : ℤ} {s : Γ(X, U.1)} (hs : s ∈ g.wt U l) :
    W.presheaf.map (homOfLE hV).op (π.app U.1 s) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V l := by
  intro U' hU' h1 h2
  have hle : U'.1 ≤ U.1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.le_of_preimage_le H h1 (h2.trans hV)
  refine ⟨X.presheaf.map (homOfLE hle).op s, H.grading_ok.2.2.2.1 U hU U' hU' hle l s hs, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.eq_zero_of_restrictions_eq_zero (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) {V : W.Opens} (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsCoveredByPreimages π g O V) (c : Γ(W, V))
    (hc : ∀ U ∈ g.St, ∀ (_ : U.1 ≤ O) (h2 : π ⁻¹ᵁ U.1 ≤ V), W.presheaf.map (homOfLE h2).op c = 0) : c = 0 := by
  apply H.eq_zero_of_restrict_eq_zero
  apply TopCat.Presheaf.section_ext W.sheaf
  intro x hx
  obtain ⟨U, hU, h1, h2, hxU⟩ := hV x hx.1 hx.2
  have e1 := TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE (inf_le_left : V ⊓ π ⁻¹ᵁ O ≤ V)) x hx c
  have e2 := TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE h2) x hxU c
  rw [hc U hU h1 h2, map_zero] at e2
  change W.presheaf.germ _ x hx _ = W.presheaf.germ _ x hx 0
  rw [map_zero, e1, ← e2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace_iSupIndep (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) {V : W.Opens} (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsCoveredByPreimages π g O V) : iSupIndep (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V) := by
  intro i
  rw [AddSubgroup.disjoint_def]
  intro x hx hx'
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.eq_zero_of_restrictions_eq_zero H hV
  intro U hU h1 h2
  let e := RingEquiv.ofBijective (π.app U.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_bijective H h1)
  let T : Γ(W, V) →+ Γ(X, U.1) := e.symm.toAddMonoidHom.comp (W.presheaf.map (homOfLE h2).op).hom.toAddMonoidHom
  have hT : ∀ j, ∀ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V j, T y ∈ g.wt U j := by
    intro j y hy
    obtain ⟨s, hs, es⟩ := hy U hU h1 h2
    have hTy : T y = s := by
      show e.symm ((W.presheaf.map (homOfLE h2).op).hom y) = s
      rw [← RingEquiv.symm_apply_apply e s]
      congr 1
      exact es.symm
    rw [hTy]; exact hs
  have hTx : T x ∈ ⨆ (j) (_ : j ≠ i), g.wt U j := by
    have hle : (⨆ (j) (_ : j ≠ i), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V j) ≤ (⨆ (j) (_ : j ≠ i), g.wt U j).comap T :=
      iSup₂_le fun j hj y hy => le_iSup₂ (f := fun j (_ : j ≠ i) => g.wt U j) j hj (hT j y hy)
    exact hle hx'
  have h0 : T x = 0 := by
    have hd := ((H.grading_ok.2.2.1 U hU).1.addSubgroup_iSupIndep) i
    rw [AddSubgroup.disjoint_def] at hd
    exact hd (hT i x hx) hTx
  have hx2 : W.presheaf.map (homOfLE h2).op x = e (T x) := (e.apply_symm_apply _).symm
  rw [hx2, h0, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace_isInternal (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver π g O) {V : W.affineOpens} (hV : V ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens π g O) :
    DirectSum.IsInternal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace π g O V.1) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.isInternal_of_iSupIndep _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.weightSpace_iSupIndep H hV.2.1) hV.2.2

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
