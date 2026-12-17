import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.JacobianExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.JacobianChartChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.DerivativeIdealSheafOrderDecrease
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace StrictNormalCrossingPosition

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem exists_isRegularParameterSystem_of_isSncIdealFamily {O : Type u} [CommRing O] [IsLocalRing O] {J : Type} (H : J → Ideal O) (hs : IsSncIdealFamily O ⊤ H) :
    ∃ (n : ℕ) (z : Fin n → O), IsRegularParameterSystem O n z ∧ ∃ κ : J → Option (Fin n),
      (∀ j, κ j = none → H j = ⊤) ∧ (∀ j k, κ j = some k → H j = Ideal.span {z k}) ∧
      ∀ j j' k, κ j = some k → κ j' = some k → j = j' := by
  classical
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := hs
  have hzm : ∀ k, z k ∈ maximalIdeal O := fun k => by
    rw [← hz.1]; exact Ideal.subset_span ⟨k, rfl⟩
  have hb : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hu : IsUnit (∏ k, z k ^ b k) := Ideal.span_singleton_eq_top.mp hP.symm
    have h4 : IsUnit (z k ^ b k) :=
      isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k => z k ^ b k) (Finset.mem_univ k)) hu
    exact (mem_maximalIdeal _).mp (hzm k) ((isUnit_pow_iff hk).mp h4)
  have hκ : ∀ j k, (if h : ∃ k, a j k ≠ 0 then some h.choose else none) = some k → a j k ≠ 0 := by
    intro j k hjk
    by_cases h : ∃ k, a j k ≠ 0
    · rw [dif_pos h] at hjk
      exact (Option.some.inj hjk) ▸ h.choose_spec
    · rw [dif_neg h] at hjk
      exact absurd hjk (by simp)
  refine ⟨n, z, hz, fun j => if h : ∃ k, a j k ≠ 0 then some h.choose else none, ?_, ?_, ?_⟩
  · intro j hj
    by_cases h : ∃ k, a j k ≠ 0
    · simp only [dif_pos h] at hj
      exact absurd hj (by simp)
    · push Not at h
      rw [hH j]
      simp [h]
  · intro j k hjk
    have hk := hκ j k hjk
    rw [hH j, Finset.prod_eq_single k]
    · have : a j k = 1 := le_antisymm (h1 _ _ (hb _)) (Nat.one_le_iff_ne_zero.mpr hk)
      rw [this, pow_one]
    · intro k' _ hk'
      have : a j k' = 0 := by
        by_contra hne
        exact hk' (h2 _ _ _ (hb _) (hb _) hne hk)
      rw [this, pow_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j j' k hj hj'
    exact h3 _ _ k (hb _) (hκ j k hj) (hκ j' k hj')

theorem inStrictNormalCrossingPositionAt_of_fin_labels {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (L : List X.IdealSheafData) (x : X)
    (U : X.Opens) (hxU : x ∈ U) (m : ℕ) (c : EtaleChart p U m) (opt : Fin L.length → Option (Fin m))
    (h1 : ∀ i j t, opt i = some t → opt j = some t → i = j)
    (h2 : ∀ i, opt i = none → restrictIdeal (L.get i) U = ⊤)
    (h3 : ∀ i t, opt i = some t → restrictIdeal (L.get i) U = c.coordIdeal {t}) : InStrictNormalCrossingPositionAt p L x := by
  refine ⟨U, hxU, m, c, fun i => if hi : i < L.length then opt ⟨i, hi⟩ else none, ?_, ?_, ?_⟩
  · intro i hi j hj t hit hjt
    simp only [dif_pos hi] at hit
    simp only [dif_pos hj] at hjt
    exact congrArg Fin.val (h1 _ _ t hit hjt)
  · intro i hi hin
    simp only [dif_pos hi] at hin
    exact h2 ⟨i, hi⟩ hin
  · intro i hi t hit
    simp only [dif_pos hi] at hit
    exact h3 ⟨i, hi⟩ t hit

theorem mem_finset_inf {X : Scheme.{u}} {ι : Type} (s : Finset ι) (W : ι → X.Opens) (x : X) (h : ∀ i ∈ s, x ∈ W i) :
    x ∈ s.inf W := by
  classical
  induction s using Finset.induction_on with
  | empty => exact TopologicalSpace.Opens.mem_top x
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    exact ⟨h a (Finset.mem_insert_self a s), ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

theorem exists_etaleChart_of_sections {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k] (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : EtaleChart p V m) {x : X} (hx : x ∈ V) (n : ℕ)
    (z : Fin n → X.presheaf.stalk x) (hz : IsRegularParameterSystem (X.presheaf.stalk x) n z) (h : ℕ)
    (s : Fin h → Γ(X, V)) (κ : Fin h → Fin n) (hκ : Function.Injective κ) (u : Fin h → X.presheaf.stalk x)
    (hu : ∀ l, IsUnit (u l)) (hs : ∀ l, (X.presheaf.germ V x hx).hom (s l) = u l * z (κ l)) :
    ∃ (V' : X.Opens) (_ : IsAffineOpen V') (hV'V : V' ≤ V) (_ : x ∈ V') (c' : EtaleChart p V' m) (σ : Fin h → Fin m),
      Function.Injective σ ∧ ∀ l, c'.coord (σ l) = (X.presheaf.map (homOfLE hV'V).op).hom (s l) := by
  classical
  let _instSections : Algebra k Γ(X, V) := sectionsAlgebra k p V
  let _instChart : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := c.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) := c.isScalarTower
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, V) :=
    c.algebra_formallyEtale hV
  let _instStalk : Algebra k ↑(X.presheaf.stalk x) := stalkAlgebra k p x
  let _instGerm : Algebra Γ(X, V) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsScalarTower k Γ(X, V) ↑(X.presheaf.stalk x) :=
    isScalarTower_stalk k p V x hx (algebraMap_sectionsAlgebra k p V)
      (algebraMap_stalkAlgebra k p x) rfl
  have : IsNoetherianRing ↑(X.presheaf.stalk x) := isNoetherianRing_stalk k p x
  have : Algebra.FormallySmooth k ↑(X.presheaf.stalk x) := formallySmooth_stalk k p x
  let _instResidue : Algebra k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    ((IsLocalRing.residue ↑(X.presheaf.stalk x)).comp (stalkAlgebraMap k p x)).toAlgebra
  have : IsScalarTower k ↑(X.presheaf.stalk x)
      (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    formallySmooth_residueField k p x rfl
  have instLoc : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hV.isLocalization_stalk ⟨x, hx⟩
  have hzm : ∀ i, z i ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := fun i => by
    rw [← hz.1]; exact Ideal.subset_span ⟨i, rfl⟩
  have hgm : ∀ l, (X.presheaf.germ V x hx).hom (s l) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    fun l => by
      rw [hs l]; exact Ideal.mul_mem_left _ _ (hzm _)
  have hli0 := linearIndependent_tmul_of_unit_mul_isRegularParameterSystem (X.presheaf.stalk x) n z hz h κ hκ
    (fun l => ⟨(X.presheaf.germ V x hx).hom (s l), hgm l⟩) u hu hs
  have hli := linearIndependent_tensor_D_of_maximalIdeal k ↑(X.presheaf.stalk x) _ hli0
  obtain ⟨w, σ, hσ, hwσ, hdet⟩ := exists_jacobian_extension k (ULift.{u} (Fin m)) Γ(X, V)
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal (X.presheaf.stalk x) h s hli
  obtain ⟨V', hV', hle, hxV', c', hc'⟩ :=
    exists_etaleChart_restrict_coord_eq_of_jacobianDet_notMem hV c hx w hdet
  refine ⟨V', hV', hle, hxV', c', fun l => (σ l).down, ?_, ?_⟩
  · intro l l' hll
    exact hσ (ULift.ext hll)
  · intro l
    rw [hc' (σ l).down, ← hwσ l]

theorem inStrictNormalCrossingPositionAt_of_boundary {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (L : List X.IdealSheafData) (hC : ∀ D ∈ L, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) (x : X)
    (hx : IsSimpleNormalCrossingsBoundaryAt (fun j : Fin L.length => L.get j) [] x) : InStrictNormalCrossingPositionAt p L x := by
  classical
  have htop : stalkIdeal (⊤ : X.IdealSheafData) x = ⊤ := by
    by_contra h
    have h0 := (memSupportIffStalkIdealNeTop X ⊤ x).mpr h
    rw [Scheme.IdealSheafData.support_top] at h0
    exact h0
  have hx' : IsSncIdealFamily (X.presheaf.stalk x) ⊤ (fun j => stalkIdeal
      ((Sum.elim (fun j : Fin L.length => L.get j)
        (fun j : Fin ([] : List X.IdealSheafData).length => ([] : List X.IdealSheafData).get j)) j) x) := by
    have h := hx
    unfold IsSimpleNormalCrossingsBoundaryAt IsSncAt at h
    rwa [htop] at h
  obtain ⟨n, z, hz, κ0, hnone0, hsome0, hinj0⟩ := exists_isRegularParameterSystem_of_isSncIdealFamily _ hx'
  obtain ⟨κ, hκdef⟩ : ∃ κ : Fin L.length → Option (Fin n), ∀ j, κ j = κ0 (Sum.inl j) :=
    ⟨_, fun _ => rfl⟩
  have hnone : ∀ j, κ j = none → stalkIdeal (L.get j) x = ⊤ :=
    fun j hj => hnone0 (Sum.inl j) ((hκdef j) ▸ hj)
  have hsome : ∀ j t, κ j = some t → stalkIdeal (L.get j) x = Ideal.span {z t} :=
    fun j t hj => hsome0 (Sum.inl j) t ((hκdef j) ▸ hj)
  have hinj : ∀ j j' t, κ j = some t → κ j' = some t → j = j' := fun j j' t hj hj' =>
    Sum.inl_injective (hinj0 _ _ t ((hκdef j) ▸ hj) ((hκdef j') ▸ hj'))
  have hdom : IsDomain (X.presheaf.stalk x) := isDomain_stalk_of_smooth p x
  choose U f hxU _hf hUf using fun j : Fin L.length => hC (L.get j) (List.get_mem L j) x
  obtain ⟨W, hW⟩ : ∃ W : Fin L.length → X.Opens, ∀ j,
      W j = (U j).1 ⊓ (if (κ j).isSome then ⊤ else (L.get j).support.compl) := ⟨_, fun _ => rfl⟩
  have hxW : ∀ j, x ∈ W j := by
    intro j
    rw [hW j]
    refine ⟨hxU j, ?_⟩
    by_cases hj : (κ j).isSome
    · rw [if_pos hj]; exact TopologicalSpace.Opens.mem_top x
    · rw [if_neg hj]
      have h0 : κ j = none := by simpa using hj
      intro hmem
      exact (memSupportIffStalkIdealNeTop X (L.get j) x).mp hmem (hnone j h0)
  obtain ⟨V, m, hxV, hVW, hV, ⟨c⟩⟩ := exists_etaleChart_le p x (Finset.univ.inf W)
    (mem_finset_inf _ W x fun j _ => hxW j)
  have hVWj : ∀ j, V ≤ W j := fun j => hVW.trans (Finset.inf_le (Finset.mem_univ j))
  have hVU : ∀ j, V ≤ (U j).1 := fun j => (hVWj j).trans (by rw [hW j]; exact inf_le_left)
  obtain ⟨g, hg⟩ : ∃ g : Fin L.length → Γ(X, V), ∀ j,
      g j = (X.presheaf.map (homOfLE (hVU j)).op).hom (f j) :=
    ⟨_, fun _ => rfl⟩
  have hgI : ∀ j, (L.get j).ideal ⟨V, hV⟩ = Ideal.span {g j} := by
    intro j
    rw [ideal_eq_span_image_map_of_le (L.get j) (U j).2 hV (hVU j) {f j} (hUf j), Set.image_singleton, hg j]
  have hgS : ∀ j, stalkIdeal (L.get j) x = Ideal.span {(X.presheaf.germ V x hxV).hom (g j)} := by
    intro j
    rw [StalkIdealGerm.stalkIdeal_eq_map_germ (L.get j) ⟨V, hV⟩ x hxV, hgI j, Ideal.map_span, Set.image_singleton]
  let e : {j : Fin L.length // (κ j).isSome} ≃ Fin (Fintype.card {j : Fin L.length // (κ j).isSome}) :=
    Fintype.equivFin _
  have hunit : ∀ l, ∃ v : X.presheaf.stalk x, IsUnit v ∧
      (X.presheaf.germ V x hxV).hom (g (e.symm l).1) = v * z ((κ (e.symm l).1).get (e.symm l).2) := by
    intro l
    have h1 := hsome (e.symm l).1 ((κ (e.symm l).1).get (e.symm l).2) (Option.some_get _).symm
    rw [hgS] at h1
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp h1.symm
    exact ⟨v, v.isUnit, by rw [← hv, mul_comm]⟩
  choose v hvu hv using hunit
  obtain ⟨V', hV', hle, hxV', c', σ, hσ, hc'⟩ := exists_etaleChart_of_sections p hV c hxV n z hz _
    (fun l => g (e.symm l).1) (fun l => (κ (e.symm l).1).get (e.symm l).2)
    (by
      intro l l' hll
      replace hll : (κ (e.symm l).1).get (e.symm l).2 = (κ (e.symm l').1).get (e.symm l').2 := hll
      have h2 := hinj (e.symm l).1 (e.symm l').1 _ (Option.some_get (e.symm l).2).symm
        (by rw [hll]; exact (Option.some_get (e.symm l').2).symm)
      exact e.symm.injective (Subtype.ext h2))
    v hvu hv
  refine inStrictNormalCrossingPositionAt_of_fin_labels p L x V' hxV' m c'
    (fun j => if hj : (κ j).isSome then some (σ (e ⟨j, hj⟩)) else none) ?_ ?_ ?_
  · intro i j t hi hj
    by_cases hi' : (κ i).isSome
    · by_cases hj' : (κ j).isSome
      · simp only [dif_pos hi'] at hi
        simp only [dif_pos hj'] at hj
        have h3 : σ (e ⟨i, hi'⟩) = σ (e ⟨j, hj'⟩) := (Option.some.inj hi).trans (Option.some.inj hj).symm
        exact congrArg Subtype.val (e.injective (hσ h3))
      · simp only [dif_neg hj'] at hj
        exact absurd hj (by simp)
    · simp only [dif_neg hi'] at hi
      exact absurd hi (by simp)
  · intro i hi
    have hi' : ¬ (κ i).isSome := by
      intro h
      simp only [dif_pos h] at hi
      exact absurd hi (by simp)
    refine (restrictIdeal_eq_top_iff_forall_notMem_support ..).mpr ?_
    intro y hy
    have h4 : y ∈ W i := hVWj i (hle hy)
    rw [hW i, if_neg hi'] at h4
    exact h4.2
  · intro i t hi
    by_cases hi' : (κ i).isSome
    · simp only [dif_pos hi'] at hi
      have ht : σ (e ⟨i, hi'⟩) = t := Option.some.inj hi
      refine restrictIdeal_eq_coordIdeal_of_ideal_eq_span hV' c' (L.get i) {t} ?_
      rw [ideal_eq_span_image_map_of_le (L.get i) hV hV' hle {g i} (hgI i), Set.image_singleton,
        Finset.coe_singleton, Set.image_singleton, ← ht, hc' (e ⟨i, hi'⟩), Equiv.symm_apply_apply]
    · simp only [dif_neg hi'] at hi
      exact absurd hi (by simp)

end StrictNormalCrossingPosition

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup in
theorem isSimpleNormalCrossingsPositionOfSnc : IsSimpleNormalCrossingsPositionOfSnc.{u} := by
  intro k _ _ X p _ _ _ L hC hx
  have hat : ∀ x, InStrictNormalCrossingPositionAt p L x := fun x => StrictNormalCrossingPosition.inStrictNormalCrossingPositionAt_of_boundary p L hC x (hx x)
  refine ⟨fun D hD => ?_, hat⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hD
  refine isSmoothDivisor_of_locally_coordIdeal (p := p) _ fun x => ?_
  obtain ⟨U, hxU, m, c, a, -, h2, h3⟩ := hat x
  refine ⟨U, hxU, m, c, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (h2 i hi hai)
  · exact Or.inr ⟨t, h3 i hi t hai⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
