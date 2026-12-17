import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodFlatBaseChange
import Foliation.Algebra.EssentiallyEtaleBasic

universe w u v

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

theorem derivation_eq_zero_of_localIndEtale {P : Type u} {R : Type v} [CommRing P] [CommRing R] [Algebra P R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower P R M]
    (h : Algebra.LocalIndEtale P R) (D : Derivation P R M) : D = 0 := by
  obtain ⟨-, ι, Rα, -, hcov, hα⟩ := h
  ext r
  obtain ⟨i, hi⟩ := hcov r
  have := Curves.Local.Uniformization.formallyEtale_of_essentiallyEtale (hα i).2
  have hsub : Subsingleton (Ω[Rα i⁄P]) := Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  let D' : Derivation P (Rα i) M := D.compAlgebraMap (Rα i)
  have h1 : D' ⟨r, hi⟩ = 0 := by
    rw [← Derivation.liftKaehlerDifferential_comp_D D' ⟨r, hi⟩,
      Subsingleton.elim (KaehlerDifferential.D P (Rα i) ⟨r, hi⟩) 0, map_zero]
  simpa [D'] using h1

theorem map_maximalIdeal_eq_of_localIndEtale {P : Type u} {R : Type v} [CommRing P] [CommRing R] [Algebra P R] [IsLocalRing P]
    [IsLocalRing R] (hR : Algebra.LocalIndEtale P R) :
    (maximalIdeal P).map (algebraMap P R) = maximalIdeal R := by
  obtain ⟨hPR, ι, Rα, hdir, hcov, hα⟩ := hR
  refine le_antisymm ((Ideal.map_le_iff_le_comap).2 ?_) ?_
  · intro x hx
    exact (IsLocalRing.mem_maximalIdeal _).2 fun hu => (IsLocalRing.mem_maximalIdeal _).1 hx
      (isUnit_of_map_unit (algebraMap P R) x hu)
  · intro r hr
    obtain ⟨i, hi⟩ := hcov r
    obtain ⟨hloc, hess⟩ := hα i
    have := Curves.Local.Uniformization.isLocalRing_of_essentiallyEtale hess
    have := Curves.Local.Uniformization.formallyEtale_of_essentiallyEtale hess
    have := Curves.Local.Uniformization.essFiniteType_of_essentiallyEtale hess
    have : IsLocalHom (algebraMap P (Rα i)) := ⟨fun x hx => by
      have : IsUnit ((Rα i).val (algebraMap P (Rα i) x)) := hx.map _
      exact isUnit_of_map_unit (algebraMap P R) x (by simpa using this)⟩
    have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := P) (S := Rα i)
    have hr' : (⟨r, hi⟩ : Rα i) ∈ maximalIdeal (Rα i) :=
      (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
        (IsLocalRing.mem_maximalIdeal _).1 hr (by simpa using hu.map (Rα i).val)
    rw [← hm] at hr'
    have h2 : Ideal.map (algebraMap P R) (maximalIdeal P) = Ideal.map ((Rα i).val : Rα i →+* R)
        (Ideal.map (algebraMap P (Rα i)) (maximalIdeal P)) := by
      rw [Ideal.map_map]; congr 1
    rw [h2]
    exact Ideal.mem_map_of_mem _ hr'

section H

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [Algebra O O'] [IsLocalRing O] [IsLocalRing O'] [IsLocalHom (algebraMap O O')]

noncomputable def residueDerivation {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'} (hext : IsDerivationExtension TT ext)
    {X : Derivation k O O} (hX : X ∈ TT) (hXm : ∀ f, X f ∈ maximalIdeal O) : Derivation O O' (ResidueField O') where
  toFun g := residue O' (ext X g)
  map_add' a b := by simp
  map_smul' c g := by
    have h0 : residue O' (algebraMap O O' (X c)) = 0 :=
      (residue_eq_zero_iff _).2 (map_nonunit (algebraMap O O') _ (hXm c))
    simp only [Algebra.smul_def, RingHom.id_apply, Derivation.leibniz, hext.apply_algebraMap X hX, map_add,
      map_mul, h0, mul_zero, add_zero]
    rw [IsScalarTower.algebraMap_apply O O' (ResidueField O')]; rfl
  map_one_eq_zero' := by simp
  leibniz' a b := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      Algebra.smul_def]
    rfl

theorem extensionMapsIntoMaximalIdeal_of_localIndEtale {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'}
    (hext : IsDerivationExtension TT ext) (h : Algebra.LocalIndEtale O O') : ExtensionMapsIntoMaximalIdeal TT ext := by
  intro X hX hXm g
  rw [map_maximalIdeal_eq_of_localIndEtale h]
  have h0 : residueDerivation hext hX hXm g = 0 := by rw [derivation_eq_zero_of_localIndEtale h (residueDerivation hext hX hXm)]; rfl
  exact (residue_eq_zero_iff _).1 h0

end H

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

theorem isStronglyGood_extendedDerivations_iff_of_localIndEtale : IndEtaleExtensionStronglyGoodIff.{w,u,v} := by
  intro k _ O O' _ _ _ _ _ _ _ _ h TT hfree hfin hinv ext hext
  have hloc : IsLocalHom (algebraMap O O') := h.1
  have hflat : Module.Flat O O' := Algebra.flat_of_localIndEtale h
  have hH := extensionMapsIntoMaximalIdeal_of_localIndEtale hext h
  refine ⟨hH, ?_⟩
  have hF : IsRegularLocalRing (O' ⧸ (maximalIdeal O).map (algebraMap O O')) := by
    rw [map_maximalIdeal_eq_of_localIndEtale h]
    exact (inferInstance : IsRegularLocalRing (ResidueField O'))
  exact isStronglyGood_extendedDerivations_iff_of_regularFibre_free hF TT hinv hext hH

theorem localIndEtale_of_essentiallyEtale {O : Type u} {O' : Type v} [CommRing O] [CommRing O'] [Algebra O O']
    [IsLocalHom (algebraMap O O')] (h : Algebra.EssentiallyEtale O O') : Algebra.LocalIndEtale O O' := by
  refine ⟨inferInstance, PUnit, fun _ => ⊤, fun _ _ => ⟨PUnit.unit, le_rfl, le_rfl⟩,
    fun r => ⟨PUnit.unit, trivial⟩, fun _ => ⟨?_, ?_⟩⟩
  · exact ⟨fun a ha => by
      obtain ⟨u, hu⟩ := ha
      exact ⟨⟨⟨u, trivial⟩, ⟨(u⁻¹ : O'ˣ), trivial⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩,
        Subtype.ext hu⟩⟩
  · obtain ⟨E, _, _, hE, q, hq, ⟨e⟩⟩ := h
    exact ⟨E, inferInstance, inferInstance, hE, q, hq, ⟨e.trans (Subalgebra.topEquiv).symm⟩⟩

theorem isStronglyGood_extendedDerivations_iff_of_essentiallyEtale : EssEtaleExtensionStronglyGoodIff.{w,u,v} := by
  intro k _ O O' _ _ _ _ _ _ _ _ _ h
  exact isStronglyGood_extendedDerivations_iff_of_localIndEtale k O O' (localIndEtale_of_essentiallyEtale h)

end Foliation.AllRanks.Local.GoodLocus
