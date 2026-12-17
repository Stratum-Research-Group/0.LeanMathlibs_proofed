import Foliation.AllRanks.Local.Assembly.DescentIndEtale

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts CodimOne.PowerSeries

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}

theorem algEquiv_map_smul_of_base (τ : E ≃ₐ[K] E) (c : k) (a : E) : τ (c • a) = c • τ a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply k K E, τ.commutes]

def algEquivConjDerivation (τ : E ≃ₐ[K] E) (θ : Derivation k E E) : Derivation k E E :=
  Derivation.mk'
    { toFun := fun z => τ (θ (τ.symm z))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [algEquiv_map_smul_of_base τ.symm, θ.map_smul, algEquiv_map_smul_of_base] }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        AlgEquiv.apply_symm_apply])

theorem algEquivConjDerivation_apply (τ : E ≃ₐ[K] E) (θ : Derivation k E E) (z : E) : algEquivConjDerivation τ θ z = τ (θ (τ.symm z)) := rfl

theorem algEquivConjDerivation_mem_extendedFoliation (τ : E ≃ₐ[K] E) (F : Submodule K (Derivation k K K)) {θ : Derivation k E E}
    (hθ : θ ∈ extendedFoliation K F) : algEquivConjDerivation τ θ ∈ extendedFoliation K F := by
  refine Submodule.span_induction (p := fun θ _ => algEquivConjDerivation τ θ ∈ extendedFoliation K F) (fun η hη => ?_) ?_ (fun a b _ _ ha hb => ?_)
    (fun c a _ ha => ?_) hθ
  · obtain ⟨D, hD, hη⟩ := hη
    refine Submodule.subset_span ⟨D, hD, fun a => ?_⟩
    rw [algEquivConjDerivation_apply]
    have h1 : τ.symm (a : E) = a := τ.symm.commutes a
    rw [h1, hη a]
    exact τ.commutes (D a)
  · have : algEquivConjDerivation τ 0 = 0 := Derivation.ext fun z => by simp [algEquivConjDerivation_apply]
    rw [this]; exact Submodule.zero_mem _
  · have : algEquivConjDerivation τ (a + b) = algEquivConjDerivation τ a + algEquivConjDerivation τ b := Derivation.ext fun z => by simp [algEquivConjDerivation_apply]
    rw [this]; exact Submodule.add_mem _ ha hb
  · have : algEquivConjDerivation τ (c • a) = τ c • algEquivConjDerivation τ a := Derivation.ext fun z => by
      simp [algEquivConjDerivation_apply, Derivation.smul_apply, smul_eq_mul, map_mul]
    rw [this]; exact Submodule.smul_mem _ _ ha

section Sub

variable (τ : E ≃ₐ[K] E) {O O' : Subalgebra k E} (h1 : ∀ a ∈ O, τ a ∈ O') (h2 : ∀ a ∈ O', τ.symm a ∈ O)

def subalgebraHomOfAlgEquiv : O →+* O' where
  toFun a := ⟨τ a, h1 a a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

def subalgebraEquivOfAlgEquiv : O ≃+* O' :=
  { subalgebraHomOfAlgEquiv τ h1 with
    invFun := fun a => ⟨τ.symm a, h2 a a.2⟩
    left_inv := fun a => Subtype.ext (τ.symm_apply_apply a)
    right_inv := fun a => Subtype.ext (τ.apply_symm_apply a) }

theorem subalgebraEquivOfAlgEquiv_apply (a : O) : ((subalgebraEquivOfAlgEquiv τ h1 h2 a : O') : E) = τ a := rfl
theorem subalgebraEquivOfAlgEquiv_symm_apply (a : O') : (((subalgebraEquivOfAlgEquiv τ h1 h2).symm a : O) : E) = τ.symm a := rfl

def subalgebraDerivationConj (V : Derivation k O O) : Derivation k O' O' :=
  Derivation.mk'
    { toFun := fun z => subalgebraEquivOfAlgEquiv τ h1 h2 (V ((subalgebraEquivOfAlgEquiv τ h1 h2).symm z))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by
        apply Subtype.ext
        simp only [RingHom.id_apply, subalgebraEquivOfAlgEquiv_apply, subalgebraEquivOfAlgEquiv_symm_apply, SetLike.val_smul]
        have e1 : ((subalgebraEquivOfAlgEquiv τ h1 h2).symm (c • a)) = c • (subalgebraEquivOfAlgEquiv τ h1 h2).symm a := Subtype.ext (by
          rw [subalgebraEquivOfAlgEquiv_symm_apply, SetLike.val_smul, SetLike.val_smul, subalgebraEquivOfAlgEquiv_symm_apply]
          exact algEquiv_map_smul_of_base τ.symm c (a : E))
        rw [e1, V.map_smul, SetLike.val_smul]
        exact algEquiv_map_smul_of_base τ c _ }
    (fun a b => by
      apply Subtype.ext
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        Subalgebra.coe_add, Subalgebra.coe_mul, subalgebraEquivOfAlgEquiv_apply, subalgebraEquivOfAlgEquiv_symm_apply, AlgEquiv.apply_symm_apply])

theorem subalgebraDerivationConj_apply (V : Derivation k O O) (z : O') :
    ((subalgebraDerivationConj τ h1 h2 V z : O') : E) = τ (V ((subalgebraEquivOfAlgEquiv τ h1 h2).symm z)) := rfl

theorem subalgebraDerivationConj_mem_logFoliationOn (F : Submodule K (Derivation k K K)) {r : ℕ} (x : Fin r → O) (x' : Fin r → O')
    (hx : ∀ i, (x' i : E) = τ (x i)) {V : Derivation k O O} (hV : V ∈ logFoliationOn K F O x) :
    subalgebraDerivationConj τ h1 h2 V ∈ logFoliationOn K F O' x' := by
  obtain ⟨hlog, θ, hθ, hθV⟩ := hV
  have hxx : ∀ i, (subalgebraEquivOfAlgEquiv τ h1 h2).symm (x' i) = x i := fun i => Subtype.ext (by
    rw [subalgebraEquivOfAlgEquiv_symm_apply, hx, AlgEquiv.symm_apply_apply])
  refine ⟨fun i => ?_, algEquivConjDerivation τ θ, algEquivConjDerivation_mem_extendedFoliation τ F hθ, fun s => ?_⟩
  · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hlog i)
    rw [Ideal.mem_span_singleton']
    refine ⟨subalgebraEquivOfAlgEquiv τ h1 h2 w, Subtype.ext ?_⟩
    rw [subalgebraDerivationConj_apply, hxx, ← hw]
    simp only [Subalgebra.coe_mul, subalgebraEquivOfAlgEquiv_apply, map_mul, hx]
  · rw [algEquivConjDerivation_apply, subalgebraDerivationConj_apply]
    congr 1
    exact hθV ((subalgebraEquivOfAlgEquiv τ h1 h2).symm s)

end Sub

set_option maxHeartbeats 1000000 in

theorem isFreeStronglyGoodAt_of_algEquiv (F : Submodule K (Derivation k K K)) (τ : E ≃ₐ[K] E) (O O' : Subalgebra k E)
    (hOO' : ∀ z, z ∈ O' ↔ τ.symm z ∈ O) [IsRegularLocalRing O] {r : ℕ} (x : Fin r → O) (x' : Fin r → O')
    (hx : ∀ i, (x' i : E) = τ (x i)) (hGG : IsFreeStronglyGoodAt K F O x) : IsFreeStronglyGoodAt K F O' x' := by
  classical
  have h1 : ∀ a ∈ O, τ a ∈ O' := fun a ha => (hOO' _).2 (by rwa [AlgEquiv.symm_apply_apply])
  have h2 : ∀ a ∈ O', τ.symm a ∈ O := fun a ha => (hOO' a).1 ha
  have h1' : ∀ a ∈ O, τ.symm.symm a ∈ O' := by simpa using h1
  set φ := subalgebraEquivOfAlgEquiv τ h1 h2 with hφ
  letI : Algebra O O' := (φ : O →+* O').toAlgebra
  haveI : IsScalarTower k O O' := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    show algebraMap k E c = τ (algebraMap k E c)
    exact ((τ.restrictScalars k).commutes c).symm)
  haveI : IsLocalRing O' := IsLocalRing.of_surjective' (φ : O →+* O') φ.surjective
  haveI : IsLocalHom (algebraMap O O') := ⟨fun a ha => by
    have : IsUnit (φ.symm (algebraMap O O' a)) := ha.map φ.symm
    have e : φ.symm (algebraMap O O' a) = a := φ.symm_apply_apply a
    rw [e] at this; exact this⟩
  let e : O' ≃ₗ[O] O :=
    { toFun := fun z => φ.symm z
      map_add' := fun a b => by simp
      map_smul' := fun a z => by
        show φ.symm (φ a * z) = a * φ.symm z
        rw [map_mul, RingEquiv.symm_apply_apply]
      invFun := fun z => φ z
      left_inv := fun z => φ.apply_symm_apply z
      right_inv := fun z => φ.symm_apply_apply z }
  haveI : Module.Flat O O' := Module.Flat.of_linearEquiv e
  have hm : (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' := by
    haveI : ((maximalIdeal O).map (φ : O →+* O')).IsMaximal := Ideal.map_isMaximal_of_equiv φ
    exact IsLocalRing.eq_maximalIdeal this
  set TT := logFoliationOn K F O x with hTT
  have hext : GoodLocus.IsDerivationExtension TT (subalgebraDerivationConj τ h1 h2) := by
    refine ⟨fun X _ Y _ => ?_, fun a X _ => ?_, fun X _ f => ?_, fun X _ Y _ => ?_⟩
    · exact Derivation.ext fun z => Subtype.ext (by simp [subalgebraDerivationConj_apply])
    · refine Derivation.ext fun z => Subtype.ext ?_
      rw [subalgebraDerivationConj_apply, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul,
        Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, subalgebraDerivationConj_apply]
      rfl
    · refine Subtype.ext ?_
      rw [subalgebraDerivationConj_apply]
      show τ (X (φ.symm (φ f))) = _
      rw [RingEquiv.symm_apply_apply]; rfl
    · have key : ∀ W : Derivation k O O, ∀ z, (subalgebraEquivOfAlgEquiv τ h1 h2).symm (subalgebraDerivationConj τ h1 h2 W z) =
          W ((subalgebraEquivOfAlgEquiv τ h1 h2).symm z) := fun W z => Subtype.ext (by
        rw [subalgebraEquivOfAlgEquiv_symm_apply, subalgebraDerivationConj_apply, AlgEquiv.symm_apply_apply])
      refine Derivation.ext fun z => Subtype.ext ?_
      rw [subalgebraDerivationConj_apply, Derivation.commutator_apply, Derivation.commutator_apply, Subalgebra.coe_sub,
        Subalgebra.coe_sub, map_sub, subalgebraDerivationConj_apply, subalgebraDerivationConj_apply, key, key]
  have hH : GoodLocus.ExtensionMapsIntoMaximalIdeal TT (subalgebraDerivationConj τ h1 h2) := by
    intro X _ hX g
    have : subalgebraDerivationConj τ h1 h2 X g = φ (X (φ.symm g)) := rfl
    rw [this]
    exact Ideal.mem_map_of_mem _ (hX _)
  have hxx : ∀ i, (x i : E) = τ.symm (x' i) := fun i => by rw [hx, AlgEquiv.symm_apply_apply]
  have hEq : logFoliationOn K F O' x' = GoodLocus.extendedDerivations TT (subalgebraDerivationConj τ h1 h2) := by
    apply le_antisymm
    · intro W hW
      have hV := subalgebraDerivationConj_mem_logFoliationOn τ.symm h2 h1' F x' x hxx hW
      have : subalgebraDerivationConj τ h1 h2 (subalgebraDerivationConj τ.symm h2 h1' W) = W := Derivation.ext fun z => Subtype.ext (by
        rw [subalgebraDerivationConj_apply, subalgebraDerivationConj_apply]
        have e1 : ((subalgebraEquivOfAlgEquiv τ.symm h2 h1').symm ((subalgebraEquivOfAlgEquiv τ h1 h2).symm z) : O') = z := Subtype.ext (by
          rw [subalgebraEquivOfAlgEquiv_symm_apply, subalgebraEquivOfAlgEquiv_symm_apply]; exact τ.apply_symm_apply z)
        rw [e1]; exact τ.apply_symm_apply _)
      rw [← this]
      exact Submodule.subset_span ⟨_, hV, rfl⟩
    · rw [GoodLocus.extendedDerivations, Submodule.span_le]
      rintro _ ⟨V, hV, rfl⟩
      exact subalgebraDerivationConj_mem_logFoliationOn τ h1 h2 F x x' hx hV
  haveI : IsRegularLocalRing O' := IsRegularLocalRing.of_ringEquiv φ
  obtain ⟨_, hfree, hfin, hSG⟩ := hGG
  let Z := Module.finBasis O TT
  have hli := GoodLocus.isDerivationExtension_basis_linearIndependent TT Z hext
  have hspan := GoodLocus.extendedDerivations_eq_span hext Z
  have hfree' : Module.Free O' (GoodLocus.extendedDerivations TT (subalgebraDerivationConj τ h1 h2)) := by
    rw [← hspan]; exact Module.Free.of_basis (Module.Basis.span hli)
  have hfin' : Module.Finite O' (GoodLocus.extendedDerivations TT (subalgebraDerivationConj τ h1 h2)) := by
    rw [← hspan]; exact Module.Finite.span_of_finite O' (Set.finite_range _)
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [hEq]; exact hfree'
  · rw [hEq]; exact hfin'
  · rw [hEq]; exact (Slicing.isStronglyGood_extendedDerivations_iff hm TT hext hH).2 hSG

end Foliation.AllRanks.Local.Assembly
