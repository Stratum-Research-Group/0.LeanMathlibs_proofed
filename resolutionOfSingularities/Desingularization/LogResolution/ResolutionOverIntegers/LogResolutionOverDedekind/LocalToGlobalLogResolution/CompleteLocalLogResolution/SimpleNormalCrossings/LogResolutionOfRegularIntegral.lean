import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.FiniteTypeLogResolutionDefs
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.LogResolutionFiniteFrobenius
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace InvertibleStalkIdeal

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem stalkIdeal_eq_hironakaStalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  unfold stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
  exact iSup_subtype'

theorem stalkIdeal_comap {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    stalkIdeal (I.comap h) y = Ideal.map (h.stalkMap y).hom (stalkIdeal I (h.base y)) := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap]

theorem stalkIdeal_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    stalkIdeal (I * J) x = stalkIdeal I x * stalkIdeal J x := by
  rw [stalkIdeal_eq_hironakaStalkIdeal, stalkIdeal_eq_hironakaStalkIdeal, stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_mul]

theorem not_mem_support_of_stalkIdeal_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (h : stalkIdeal I x = ⊤) : x ∉ (I.support : Set X) := by
  intro hx
  obtain ⟨U, hxU⟩ := X.exists_affineOpens_mem x
  rw [stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ I x U hxU] at h
  have hz : x ∈ X.zeroLocus (U := U.1) (I.ideal U : Set Γ(X, U.1)) :=
    (Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hxU).1 hx
  rw [Scheme.mem_zeroLocus_iff] at hz
  have hle : Ideal.map (X.presheaf.germ U.1 x hxU).hom (I.ideal U) ≤ maximalIdeal _ := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => hz s hs ((X.mem_basicOpen s x hxU).2 hu)
  rw [h] at hle
  exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hle)

theorem map_mem_nonZeroDivisors {O O' : Type u} [CommRing O] [CommRing O'] (e : O ≃+* O') {f : O}
    (hf : f ∈ nonZeroDivisors O) : e f ∈ nonZeroDivisors O' := by
  rw [mem_nonZeroDivisors_iff_right] at hf ⊢
  intro y hy
  have h1 : e.symm y * f = 0 := by
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, hy, map_zero]
  have h2 := hf _ h1
  simpa using congrArg e h2

theorem eq_of_map_stalkMap_eq {V X : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j] (v : V)
    {I J : Ideal (X.presheaf.stalk (j.base v))}
    (h : I.map (j.stalkMap v).hom = J.map (j.stalkMap v).hom) : I = J := by
  let e := (asIso (j.stalkMap v)).commRingCatIsoToRingEquiv
  have he : (e : X.presheaf.stalk (j.base v) →+* V.presheaf.stalk v) = (j.stalkMap v).hom := rfl
  rw [← he] at h
  have h2 := congrArg (Ideal.map (e.symm : V.presheaf.stalk v →+* X.presheaf.stalk (j.base v))) h
  rwa [Ideal.map_map, Ideal.map_map, RingEquiv.symm_comp, Ideal.map_id, Ideal.map_id] at h2

theorem isInvertibleIdeal_map_stalkMap {V X : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j] (v : V)
    (I : Ideal (X.presheaf.stalk (j.base v))) (h : IsInvertibleIdeal _ I) :
    IsInvertibleIdeal (V.presheaf.stalk v) (I.map (j.stalkMap v).hom) := by
  obtain ⟨f, hf, rfl⟩ := h
  let e := (asIso (j.stalkMap v)).commRingCatIsoToRingEquiv
  have he : (j.stalkMap v).hom f = e f := rfl
  exact ⟨(j.stalkMap v).hom f, he ▸ map_mem_nonZeroDivisors e hf, by rw [Ideal.map_span, Set.image_singleton]⟩

theorem eq_top_of_span_eq_span_mul {O : Type u} [CommRing O] {g : O} (hg : g ∈ nonZeroDivisors O) (J : Ideal O)
    (h : Ideal.span {g} = Ideal.span {g} * J) : J = ⊤ := by
  have hmem : g ∈ Ideal.span {g} * J := h ▸ Ideal.mem_span_singleton_self g
  obtain ⟨z, hz, hgz⟩ := Ideal.mem_span_singleton_mul.1 hmem
  have h1 : (z - 1) * g = 0 := by rw [sub_mul, mul_comm z g, hgz, one_mul, sub_self]
  have h2 : z = 1 := sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hg).2 _ h1)
  exact (Ideal.eq_top_iff_one _).2 (h2 ▸ hz)

end InvertibleStalkIdeal

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution in
theorem existsLogResolutionOfRegularIntegral (hI : IsInvertibleAtOfIsIsoRestrict.{u}) (hC : IsInvertibleAtMapOfOpenImmersion.{u}) (hE : IsInvertibleAtIffIsEffectiveCartier.{u}) (hD : ExistsEqMulOfLeEffectiveCartier.{u}) (hB : IsBlowupOfIsBlowupMulCartier.{u}) :
    ExistsLogResolutionOfRegularIntegral.{u} := by
  intro k _ p _ _ hff X f _ _ _ _ hreg Bd Z hBd hZ _hZB hBne hsnc
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  obtain ⟨a₀, W, π, U, G, hπ, -, -, -, -, hU, hW, hG, hiso⟩ :=
    Desingularization.LogResolution.FFiniteRings.LogResolutionFiniteFrobenius.logResolutionOfFiniteFrobenius k p hff X f Bd hBd hBne
  have hπ' : Desingularization.Blowup.IsBlowupAlongIdealSheaf π a₀ := hπ
  have hinv₀ : ∀ x, IsSimpleNormalCrossingsAt X Bd x → IsInvertibleAt a₀ x := fun x hx =>
    hI X W π a₀ hπ' G hiso x ((hG x).2 hx)
  let V : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have : QuasiCompact V.ι := inferInstance
  have hinvV : ∀ v : V.toScheme, IsInvertibleAt (a₀.comap V.ι) v := by
    intro v
    unfold IsInvertibleAt
    rw [InvertibleStalkIdeal.stalkIdeal_comap]
    exact InvertibleStalkIdeal.isInvertibleIdeal_map_stalkMap V.ι v _ (hinv₀ _ (hsnc _ (show v.1 ∉ Z from v.2)))
  have hl : ∀ y, IsInvertibleAt ((a₀.comap V.ι).map V.ι) y := fun y =>
    hC V.toScheme X V.ι (a₀.comap V.ι) y (hreg y) (fun v _ => hinvV v)
  have hlEC : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((a₀.comap V.ι).map V.ι) := (hE X _).1 hl
  have hle : a₀ ≤ (a₀.comap V.ι).map V.ι := (Scheme.IdealSheafData.map_gc V.ι).le_u_l a₀
  obtain ⟨a', ha'⟩ := hD X a₀ _ hlEC hle
  have hπa' : Desingularization.Blowup.IsBlowupAlongIdealSheaf π a' := hB X W π _ a' hlEC (ha' ▸ hπ')
  refine ⟨a', W, π, hπa', ?_, ?_, ?_⟩
  · intro x hxa
    by_contra hxZ
    refine InvertibleStalkIdeal.not_mem_support_of_stalkIdeal_eq_top a' x ?_ hxa
    have hcomap : ((a₀.comap V.ι).map V.ι).comap V.ι = a₀.comap V.ι :=
      le_antisymm ((Scheme.IdealSheafData.map_gc V.ι).l_u_le _)
        ((Scheme.IdealSheafData.map_gc V.ι).monotone_l hle)
    let v : V.toScheme := ⟨x, hxZ⟩
    have hst : stalkIdeal ((a₀.comap V.ι).map V.ι) (V.ι.base v) = stalkIdeal a₀ (V.ι.base v) := by
      apply InvertibleStalkIdeal.eq_of_map_stalkMap_eq V.ι v
      rw [← InvertibleStalkIdeal.stalkIdeal_comap, ← InvertibleStalkIdeal.stalkIdeal_comap, hcomap]
    have hvx : V.ι.base v = x := rfl
    rw [hvx] at hst
    obtain ⟨g, hg, hgl⟩ := hl x
    have hm := InvertibleStalkIdeal.stalkIdeal_mul ((a₀.comap V.ι).map V.ι) a' x
    rw [← ha', ← hst, hgl] at hm
    exact InvertibleStalkIdeal.eq_top_of_span_eq_span_mul hg _ hm
  · intro x hx
    exact hI X W π a' hπa' G hiso x ((hG x).2 hx)
  · intro w
    obtain ⟨hr, m, z, S, hspan, hdim, hV⟩ := hW w
    refine ⟨hr, m, z, S, hspan, hdim, fun w' h => ?_⟩
    rw [← hV w' h]
    change π.base w' ∉ Bd ↔ π.base w' ∈ U
    rw [hU]
    exact ⟨fun h' => ⟨h', hreg _⟩, fun h' => h'.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
