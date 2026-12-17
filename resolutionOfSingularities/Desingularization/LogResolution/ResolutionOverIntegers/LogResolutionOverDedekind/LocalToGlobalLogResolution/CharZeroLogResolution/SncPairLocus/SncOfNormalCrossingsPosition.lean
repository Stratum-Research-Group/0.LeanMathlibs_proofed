import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SncAtIsoStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.GermRegularParameters
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.CoordinateDivisorSmoothness
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothRegular
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace CoordinateSncFamily

theorem isSncIdealFamily_of_isRegularParameterSystem {O : Type u} [CommRing O] [IsLocalRing O] (hreg : IsRegularLocalRing O) {n : ℕ} (z : Fin n → O)
    (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n z) {ι : Type} (H : ι → Ideal O) (e : ι → Option (Fin n))
    (h0 : ∀ j, e j = none → H j = ⊤) (h1 : ∀ j k, e j = some k → H j = Ideal.span {z k})
    (hinj : ∀ j j' k, e j = some k → e j' = some k → j = j') : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O ⊤ H := by
  classical
  have key : ∀ j k, (if e j = some k then 1 else 0 : ℕ) ≠ 0 → e j = some k := by
    intro j k h
    by_contra hn
    simp [hn] at h
  refine ⟨hreg, n, z, fun _ => 0, fun j k => if e j = some k then 1 else 0, hz, by simp, fun j => ?_, ?_, ?_, ?_⟩
  · cases hj : e j with
    | none => rw [h0 j hj]; simp [hj]
    | some k0 =>
      rw [h1 j k0 hj, Finset.prod_eq_single k0]
      · simp [hj]
      · intro k _ hk
        have : ¬ (some k0 = some k) := fun h => hk (Option.some.inj h).symm
        simp [hj, this]
      · intro hn; exact absurd (Finset.mem_univ _) hn
  · intro j k _
    show (if e j = some k then 1 else 0 : ℕ) ≤ 1
    split_ifs <;> simp
  · intro j k k' _ _ hk hk'
    exact Option.some.inj ((key j k hk).symm.trans (key j k' hk'))
  · intro j j' k _ hk hk'
    exact hinj j j' k (key j k hk) (key j' k hk')

theorem coord_injective {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (hU : IsAffineOpen U) (c : Desingularization.LogResolution.CharZeroEmbeddedResolution.EtaleChart p U m) (x : X) (hx : x ∈ U) {t t' : Fin m}
    (h : c.coord t = c.coord t') : t = t' := by
  by_contra hne
  let instAlg : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have instEt : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra_etale hU
  have hfl : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := inferInstance
  have hnt : Nontrivial Γ(X, U) := (X.presheaf.germ U x hx).hom.domain_nontrivial
  set d : MvPolynomial (ULift.{u} (Fin m)) k :=
    MvPolynomial.X (ULift.up t) - MvPolynomial.X (ULift.up t') with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have h1 : (MvPolynomial.X (ULift.up t) : MvPolynomial (ULift.{u} (Fin m)) k) = MvPolynomial.X (ULift.up t') :=
      sub_eq_zero.mp h0
    exact hne (ULift.up_injective (MvPolynomial.X_injective h1))
  have hreg : IsSMulRegular Γ(X, U) d :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd0)
  have hmap : algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) d = 0 := by
    show c.coordRingHom d = 0
    rw [hd, map_sub, c.coordRingHom_X, c.coordRingHom_X, h, sub_self]
  have h10 : (1 : Γ(X, U)) = 0 := by
    apply hreg
    show d • (1 : Γ(X, U)) = d • (0 : Γ(X, U))
    rw [Algebra.smul_def, hmap, zero_mul, smul_zero]
  exact one_ne_zero h10

theorem stalkIdeal_eq_top_of_restrictIdeal_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.Opens) (x : X) (hx : x ∈ V)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal I V = ⊤) : stalkIdeal I x = ⊤ := by
  by_contra hn
  exact (Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal_eq_top_iff_forall_notMem_support I V).mp h x hx
    ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X I x).mpr hn)

theorem stalkIdeal_eq_span_germ_of_restrictIdeal_eq_coordIdeal {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} {m : ℕ}
    (hV : IsAffineOpen V) (c : Desingularization.LogResolution.CharZeroEmbeddedResolution.EtaleChart p V m) (I : X.IdealSheafData) (x : X) (hx : x ∈ V) (t : Fin m)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal I V = c.coordIdeal {t}) :
    stalkIdeal I x = Ideal.span {X.presheaf.germ V x hx (c.coord t)} := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ I x ⟨V, hV⟩ hx, c.ideal_eq_span_coord hV I {t} h, Finset.coe_singleton,
    Set.image_singleton, Ideal.map_span, Set.image_singleton]

end CoordinateSncFamily

theorem snc_of_isSimpleNormalCrossingsPosition : SncOfIsSimpleNormalCrossingsPosition.{u} := by
  classical
  intro k _ _ X p _ _ _ L hL x
  obtain ⟨U, hxU, m, c0, a, hinj, hnone, hsome⟩ := hL.2 x
  obtain ⟨V, hV, hxV, hVU'⟩ := exists_isAffineOpen_mem_and_subset hxU
  have hVU : V ≤ U := hVU'
  set c := c0.restrict hVU with hc
  have hnoneV : ∀ i, ∀ h : i < L.length, a i = none → Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal (L[i]'h) V = ⊤ :=
    fun i h hi => Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal_eq_top_of_le _ hVU (hnone i h hi)
  have hsomeV : ∀ i, ∀ h : i < L.length, ∀ t : Fin m, a i = some t →
      Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal (L[i]'h) V = c.coordIdeal {t} :=
    fun i h t hi => Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal_eq_restrict_coordIdeal_of_le hVU c0 _ {t} (hsome i h t hi)
  let J₀ : Finset (Fin m) := Finset.univ.filter
    (fun t => X.presheaf.germ V x hxV (c.coord t) ∈ maximalIdeal (X.presheaf.stalk x))
  have hJ₀ : ∀ t, t ∈ J₀ ↔ X.presheaf.germ V x hxV (c.coord t) ∈ maximalIdeal (X.presheaf.stalk x) := by
    intro t; simp [J₀]
  obtain ⟨n, f, hf, hrs⟩ := Desingularization.LogResolution.CharZeroEmbeddedResolution.exists_isRegularParameterSystem_with_coords_of_germ_mem hV c x hxV J₀
    (fun t ht => (hJ₀ t).mp ht)
  let idx : Fin m → Option (Fin n) := fun t => if h : t ∈ J₀ then some (Classical.choose (hf t h)) else none
  have hidx0 : ∀ t, idx t = none → t ∉ J₀ := by
    intro t ht h
    simp [idx, h] at ht
  have hidx1 : ∀ t q, idx t = some q → f q = c.coord t := by
    intro t q ht
    by_cases h : t ∈ J₀
    · have h2 : Classical.choose (hf t h) = q := by simpa [idx, h] using ht
      rw [← h2]
      exact Classical.choose_spec (hf t h)
    · simp [idx, h] at ht
  let e : Fin L.length ⊕ Fin ([] : List X.IdealSheafData).length → Option (Fin n) :=
    Sum.elim (fun i => (a i.1).bind idx) (fun _ => none)
  have he1 : ∀ (i : Fin L.length) q, e (Sum.inl i) = some q → ∃ t, a i.1 = some t ∧ idx t = some q := by
    intro i q h
    exact Option.bind_eq_some_iff.mp h
  have htop : stalkIdeal (⊤ : X.IdealSheafData) x = ⊤ := by
    by_contra hn
    have h2 := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X ⊤ x).mpr hn
    rw [Scheme.IdealSheafData.support_top] at h2
    exact h2
  show Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily _ (stalkIdeal ⊤ x) _
  rw [htop]
  refine CoordinateSncFamily.isSncIdealFamily_of_isRegularParameterSystem (Desingularization.LogResolution.CharZeroEmbeddedResolution.isRegularLocalRing_stalk_of_smooth p x)
    (fun i => X.presheaf.germ V x hxV (f i)) hrs _ e ?_ ?_ ?_
  · rintro (i | j) hj
    · show stalkIdeal (L.get i) x = ⊤
      cases hi : a i.1 with
      | none => exact CoordinateSncFamily.stalkIdeal_eq_top_of_restrictIdeal_eq_top _ V x hxV (hnoneV i.1 i.2 hi)
      | some t =>
        have h2 : idx t = none := by
          have : e (Sum.inl i) = idx t := by simp [e, hi]
          rw [← this]; exact hj
        have h3 := CoordinateSncFamily.stalkIdeal_eq_span_germ_of_restrictIdeal_eq_coordIdeal hV c (L.get i) x hxV t (hsomeV i.1 i.2 t hi)
        rw [h3, Ideal.span_singleton_eq_top]
        by_contra hu
        exact hidx0 t h2 ((hJ₀ t).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hu))
    · exact j.elim0
  · rintro (i | j) q hj
    · show stalkIdeal (L.get i) x = _
      obtain ⟨t, hi, ht⟩ := he1 i q hj
      rw [CoordinateSncFamily.stalkIdeal_eq_span_germ_of_restrictIdeal_eq_coordIdeal hV c (L.get i) x hxV t (hsomeV i.1 i.2 t hi), hidx1 t q ht]
    · exact j.elim0
  · rintro (i | j) (i' | j') q h h'
    · obtain ⟨t, hi, ht⟩ := he1 i q h
      obtain ⟨t', hi', ht'⟩ := he1 i' q h'
      have htt : t = t' := CoordinateSncFamily.coord_injective hV c x hxV ((hidx1 t q ht).symm.trans (hidx1 t' q ht'))
      subst htt
      exact congrArg Sum.inl (Fin.ext (hinj i.1 i.2 i'.1 i'.2 t hi hi'))
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
