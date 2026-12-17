import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.TotalTransform
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.MaximalContactHypersurfaces.StalkIdealSpreadOut
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.OrderPullback
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace StalkIdealRestriction

theorem stalkIdeal_eq_hironakaStalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  unfold stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
  exact iSup_subtype'

theorem stalkIdeal_le_of_restrictIdeal_le {X : Scheme.{u}} (I J : X.IdealSheafData) (V : X.Opens) (x : X) (hx : x ∈ V)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal I V ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal J V) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal J x := by
  obtain ⟨y, rfl⟩ : ∃ y : V.toScheme, V.ι.base y = x := ⟨⟨x, hx⟩, rfl⟩
  have h1 : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (I.comap V.ι) y ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (J.comap V.ι) y :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_mono h _
  rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap] at h1
  have hb : Function.Bijective (V.ι.stalkMap y).hom :=
    ConcreteCategory.bijective_of_isIso (V.ι.stalkMap y)
  have h2 := Ideal.comap_mono (f := (V.ι.stalkMap y).hom) h1
  rw [Ideal.comap_map_of_bijective _ hb, Ideal.comap_map_of_bijective _ hb] at h2
  exact h2

theorem stalkIdeal_eq_of_restrictIdeal_eq {X : Scheme.{u}} (I J : X.IdealSheafData) (V : X.Opens) (x : X) (hx : x ∈ V)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal I V = Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal J V) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal J x :=
  le_antisymm (stalkIdeal_le_of_restrictIdeal_le I J V x hx h.le) (stalkIdeal_le_of_restrictIdeal_le J I V x hx h.ge)

theorem stalkIdeal_eq_top_of_restrictIdeal_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) (V : X.Opens) (x : X) (hx : x ∈ V)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal I V = ⊤) : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x = ⊤ := by
  rw [stalkIdeal_eq_of_restrictIdeal_eq I ⊤ V x hx (by rw [h, Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal_eq_comap_ι, Scheme.IdealSheafData.comap_top]),
    Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_top]

theorem stalkIdeal_eq_mul_of_restrictIdeal_eq_mul {X : Scheme.{u}} (I A B : X.IdealSheafData) (V : X.Opens) (x : X) (hx : x ∈ V)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal I V = Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal A V * Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal B V) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal A x * Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal B x := by
  obtain ⟨y, rfl⟩ : ∃ y : V.toScheme, V.ι.base y = x := ⟨⟨x, hx⟩, rfl⟩
  have hb : Function.Bijective (V.ι.stalkMap y).hom :=
    ConcreteCategory.bijective_of_isIso (V.ι.stalkMap y)
  have h1 : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (I.comap V.ι) y =
      Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (A.comap V.ι) y * Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (B.comap V.ι) y := by
    rw [← Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_mul]
    exact congrArg (fun K => Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal K y) h
  rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap, ← Ideal.map_mul] at h1
  have h2 := congrArg (Ideal.comap (V.ι.stalkMap y).hom) h1
  rw [Ideal.comap_map_of_bijective _ hb, Ideal.comap_map_of_bijective _ hb] at h2
  exact h2

theorem exists_opens_support_subset_of_stalkIdeal_le {X : Scheme.{u}} [IsLocallyNoetherian X] (H C : X.IdealSheafData) (x : X)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal H x ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C x) :
    ∃ W : X.Opens, x ∈ W ∧ (↑C.support : Set X) ∩ (W : Set X) ⊆ (↑H.support : Set X) := by
  have h1 : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal (H ⊔ C) x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C x := by
    rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_sup]
    exact sup_eq_right.mpr h
  obtain ⟨W, hxW, hW⟩ := Desingularization.LogResolution.CharZeroEmbeddedResolution.exists_opens_stalkIdeal_eq (H ⊔ C) C x h1
  refine ⟨W, hxW, ?_⟩
  rintro y ⟨hyC, hyW⟩
  have h2 := hW y hyW
  rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_sup] at h2
  have h3 : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal H y ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C y := sup_eq_right.mp h2
  have hyC' : y ∈ C.support := hyC
  rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.mem_support_iff_stalkIdeal_le_maximalIdeal] at hyC'
  show y ∈ H.support
  rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.mem_support_iff_stalkIdeal_le_maximalIdeal]
  exact h3.trans hyC'

end StalkIdealRestriction

theorem strictTransform_isPrincipalTransform : StrictTransformIsPrincipalTransform.{u} := by
  intro k _ _ X p _ _ _ X' f C hf _ L hsnc H hComponentMem _ x'
  have : IsNoetherian X := Desingularization.LogResolution.CharZeroEmbeddedResolution.isNoetherian_of_locallyOfFiniteType p
  have : IsNoetherian X' := Desingularization.LogResolution.CharZeroEmbeddedResolution.isNoetherian_of_isBlowupAlongIdealSheaf hf
  have instQC : ∀ D : X.IdealSheafData, QuasiCompact (Desingularization.LogResolution.CharZeroEmbeddedResolution.strictTransformι f C D) :=
    fun D => Desingularization.LogResolution.CharZeroEmbeddedResolution.quasiCompact_strictTransformι_of_noetherianSpace f C D
  have hcond : (stalkIdeal H (f.base x') ≤ stalkIdeal C (f.base x')) ↔
      (Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal H (f.base x') ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C (f.base x')) := by
    rw [StalkIdealRestriction.stalkIdeal_eq_hironakaStalkIdeal, StalkIdealRestriction.stalkIdeal_eq_hironakaStalkIdeal]
  simp only [StalkIdealRestriction.stalkIdeal_eq_hironakaStalkIdeal]
  by_cases hx : f.base x' ∈ C.support
  · have hCne : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C (f.base x') ≠ ⊤ := (Desingularization.LogResolution.CharZeroEmbeddedResolution.mem_support_iff_stalkIdeal_ne_top C _).mp hx
    obtain ⟨U, hxU, m, c, a, S, _, hnone, hsome, hZU⟩ := hsnc.exists_etaleChart hx
    obtain ⟨i, hi, hDi⟩ := List.mem_iff_getElem.mp hComponentMem
    have hx'U : x' ∈ f ⁻¹ᵁ U := hxU
    obtain ⟨s, hs, hx'B⟩ := Desingularization.LogResolution.CharZeroEmbeddedResolution.exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf f c S hf hZU x' hx'U
    set B := Desingularization.LogResolution.CharZeroEmbeddedResolution.blowupChartOfIsBlowup f c S hf hZU s hs with hBdef
    have hE : Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal (C.comap f) B.domain = B.chart.coordIdeal {s} :=
      B.restrictIdeal_exceptionalIdeal C hs hZU
    cases hai : a i with
    | none =>
      have hDtop : Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal H U = ⊤ := by
        have h1 := hnone i hi hai
        rwa [hDi] at h1
      have hHx : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal H (f.base x') = ⊤ :=
        StalkIdealRestriction.stalkIdeal_eq_top_of_restrictIdeal_eq_top H U _ hxU hDtop
      have hnle : ¬ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal H (f.base x') ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C (f.base x') := by
        rw [hHx, top_le_iff]
        exact hCne
      rw [if_neg (mt hcond.mp hnle), Ideal.top_mul,
        StalkIdealRestriction.stalkIdeal_eq_top_of_restrictIdeal_eq_top _ B.domain x' hx'B (B.restrictIdeal_comap_top H hDtop),
        StalkIdealRestriction.stalkIdeal_eq_top_of_restrictIdeal_eq_top _ B.domain x' hx'B (B.restrictIdeal_strictTransform_of_eq_top C H hDtop)]
    | some t =>
      have hDU : Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal H U = c.coordIdeal {t} := by
        have h1 := hsome i hi t hai
        rwa [hDi] at h1
      by_cases htS : t ∈ S
      · have hle : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal H (f.base x') ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C (f.base x') := by
          refine StalkIdealRestriction.stalkIdeal_le_of_restrictIdeal_le H C U _ hxU ?_
          rw [hDU, hZU]
          exact c.coordIdeal_mono (Finset.singleton_subset_iff.mpr htS)
        rw [if_pos (hcond.mpr hle)]
        refine StalkIdealRestriction.stalkIdeal_eq_mul_of_restrictIdeal_eq_mul _ _ _ B.domain x' hx'B ?_
        by_cases hts : t = s
        · rw [hts] at hDU
          rw [B.restrictIdeal_comap_coordIdeal_self H hDU, B.restrictIdeal_strictTransform_coordIdeal_self C H hs hZU hDU, hE,
            Scheme.IdealSheafData.mul_top]
        · rw [B.restrictIdeal_comap_coordIdeal_of_mem H t htS hts hDU,
            B.restrictIdeal_strictTransform_of_mem_of_ne C H hs hZU t htS hts hDU, hE, mul_comm]
      · have hnle : ¬ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal H (f.base x') ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C (f.base x') := by
          intro hle
          obtain ⟨V, hxV, hsubV⟩ := StalkIdealRestriction.exists_opens_support_subset_of_stalkIdeal_le H C _ hle
          obtain ⟨W, hxW, hWle⟩ : ∃ W : X.affineOpens, f.base x' ∈ W.1 ∧ W.1 ≤ U ⊓ V := by
            apply Scheme.exists_affineOpens_mem_le
            exact (⟨hxU, hxV⟩ : f.base x' ∈ U ⊓ V)
          have hWU : W.1 ≤ U := hWle.trans inf_le_left
          have hWV : W.1 ≤ V := hWle.trans inf_le_right
          have hZW := Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal_eq_restrict_coordIdeal_of_le hWU c C S hZU
          have hDW := Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal_eq_restrict_coordIdeal_of_le hWU c H {t} hDU
          refine Desingularization.LogResolution.CharZeroEmbeddedResolution.not_inter_support_subset_support_of_notMem_coordIdeal p W.2
            (c.restrict hWU) C H S t htS hZW hDW (f.base x') hxW hx ?_
          intro w hw
          exact hsubV ⟨hw.1, SetLike.coe_subset_coe.mpr hWV hw.2⟩
        rw [if_neg (mt hcond.mp hnle), Ideal.top_mul]
        refine StalkIdealRestriction.stalkIdeal_eq_of_restrictIdeal_eq _ _ B.domain x' hx'B ?_
        rw [B.restrictIdeal_comap_coordIdeal_of_not_mem H t htS hDU,
          B.restrictIdeal_strictTransform_coordIdeal_of_notMem C H hs hZU t htS hDU]
  · have hCx : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C (f.base x') = ⊤ := by
      by_contra hne
      exact hx ((Desingularization.LogResolution.CharZeroEmbeddedResolution.mem_support_iff_stalkIdeal_ne_top C _).mpr hne)
    have hle : Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal H (f.base x') ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal C (f.base x') := by
      rw [hCx]
      exact le_top
    rw [if_pos (hcond.mpr hle), Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_comap f C, hCx, Ideal.map_top, Ideal.top_mul]
    refine (StalkIdealRestriction.stalkIdeal_eq_of_restrictIdeal_eq _ _ (f ⁻¹ᵁ C.support.compl) x' hx ?_).symm
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.restrictIdeal_strictTransform_eq_comap_of_le_compl f C H _ le_rfl

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
