import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.SncAtIsoStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.SimpleNormalCrossingsPreimage
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace BlowupAwayFromSupport

theorem isSncIdealFamily_iff_of_extend_top {O : Type u} [CommRing O] [IsLocalRing O] (P : Ideal O) {ι ι' : Type} (H : ι → Ideal O)
    (H' : ι' → Ideal O) (e : ι → ι') (he : Function.Injective e) (h1 : ∀ j, H' (e j) = H j)
    (h2 : ∀ j', j' ∉ Set.range e → H' j' = ⊤) : ElkikReduction.IsSncIdealFamily O P H' ↔ ElkikReduction.IsSncIdealFamily O P H := by
  classical
  constructor
  · rintro ⟨hr, n, z, b, a, hz, hP, hH, c1, c2, c3⟩
    exact ⟨hr, n, z, b, fun j => a (e j), hz, hP, fun j => (h1 j).symm.trans (hH (e j)), fun j => c1 _,
      fun j => c2 _, fun j j' k hb h h' => he (c3 _ _ k hb h h')⟩
  · rintro ⟨hr, n, z, b, a, hz, hP, hH, c1, c2, c3⟩
    let a' : ι' → Fin n → ℕ := fun j' => if h : ∃ j, e j = j' then a h.choose else 0
    have ha : ∀ j, a' (e j) = a j := by
      intro j
      have h : ∃ i, e i = e j := ⟨j, rfl⟩
      have hx : a' (e j) = a h.choose := dif_pos h
      rw [hx, he h.choose_spec]
    have ha0 : ∀ j', j' ∉ Set.range e → a' j' = 0 := fun j' hj => dif_neg hj
    refine ⟨hr, n, z, b, a', hz, hP, ?_, ?_, ?_, ?_⟩
    · intro j'
      by_cases hj : j' ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hj
        rw [ha, h1]; exact hH j
      · rw [ha0 j' hj, h2 j' hj]; simp
    · intro j' k hb
      by_cases hj : j' ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hj
        rw [ha]; exact c1 j k hb
      · rw [ha0 j' hj]; simp
    · intro j' k k' hb hb' hk hk'
      by_cases hj : j' ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hj
        rw [ha] at hk hk'; exact c2 j k k' hb hb' hk hk'
      · rw [ha0 j' hj] at hk; exact absurd rfl hk
    · intro j₁ j₂ k hb hk hk'
      by_cases hj : j₁ ∈ Set.range e
      · by_cases hj' : j₂ ∈ Set.range e
        · obtain ⟨i₁, rfl⟩ := hj
          obtain ⟨i₂, rfl⟩ := hj'
          rw [ha] at hk hk'
          exact congrArg e (c3 i₁ i₂ k hb hk hk')
        · rw [ha0 j₂ hj'] at hk'; exact absurd rfl hk'
      · rw [ha0 j₁ hj] at hk; exact absurd rfl hk

theorem isIso_stalkMap_of_not_mem_support {X X' : Scheme.{u}} {f : X' ⟶ X} {C : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C) (w : X')
    (hw : f.base w ∉ C.support) : IsIso (f.stalkMap w) := by
  have hI : IsIso (f ∣_ C.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter X X' f C h
  have e := morphismRestrictStalkMap f C.support.compl ⟨w, hw⟩
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).mp
    (((isIso_iff_isIso_stalkMap (f ∣_ C.support.compl)).mp hI).2 _)

theorem stalkIdeal_comap_eq_top_of_not_mem_support {X X' : Scheme.{u}} (f : X' ⟶ X) (C : X.IdealSheafData) (w : X') (hw : f.base w ∉ C.support) :
    stalkIdeal (C.comap f) w = ⊤ := by
  rw [ElkikReduction.InvertibleIdealPullback.stalkIdeal_comap, not_not.mp (fun h => hw ((ElkikReduction.memSupportIffStalkIdealNeTop X C (f.base w)).mpr h)), Ideal.map_top]

theorem stalkIdeal_eq_stalkIdeal_comap_of_not_mem_support {X X' : Scheme.{u}} {f : X' ⟶ X} {C H : X.IdealSheafData} {H' : X'.IdealSheafData} (h : IsPrincipalTransform f C H H')
    (w : X') (hw : f.base w ∉ C.support) : stalkIdeal H' w = stalkIdeal (H.comap f) w := by
  have hx := h w
  rw [stalkIdeal_comap_eq_top_of_not_mem_support f C w hw, ite_self, Ideal.top_mul] at hx
  exact hx.symm

theorem isSimpleNormalCrossingsAt_preimage_iff_of_not_mem_support {X X' : Scheme.{u}} {f : X' ⟶ X} {C : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C) (D : Set X) (w : X')
    (hw : f.base w ∉ C.support) : IsSimpleNormalCrossingsAt X' (f.base ⁻¹' D) w ↔ IsSimpleNormalCrossingsAt X D (f.base w) := by
  let V : X.Opens := C.support.compl
  have hI : IsIso (f ∣_ V) := Desingularization.Blowup.blowupIsIsoOffCenter X X' f C h
  let g := (f ⁻¹ᵁ V).ι
  have hcomp : g ≫ f = (f ∣_ V) ≫ V.ι := (morphismRestrict_ι f V).symm
  have hoi : IsOpenImmersion (g ≫ f) := by rw [hcomp]; infer_instance
  let u : (f ⁻¹ᵁ V).toScheme := ⟨w, hw⟩
  have h1 := ElkikReduction.SncOpenImmersionPreimage.isSimpleNormalCrossingsAt_preimage_iff g (f.base ⁻¹' D) u
  have h2 := ElkikReduction.SncOpenImmersionPreimage.isSimpleNormalCrossingsAt_preimage_iff (g ≫ f) D u
  exact h1.symm.trans h2

theorem isSimpleNormalCrossingsBoundaryAt_iff_of_not_mem_support {X X' : Scheme.{u}} {f : X' ⟶ X} {C : X.IdealSheafData} (h : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C) {ι : Type}
    (M : ι → X.IdealSheafData) (M' : ι → X'.IdealSheafData) (Ex : List X.IdealSheafData) (Ex' : List X'.IdealSheafData)
    (hM : ∀ i, IsPrincipalTransform f C (M i) (M' i)) (hE : List.Forall₂ (IsPrincipalTransform f C) Ex Ex') (w : X') (hw : f.base w ∉ C.support) :
    IsSimpleNormalCrossingsBoundaryAt M' (Ex' ++ [C.comap f]) w ↔ IsSimpleNormalCrossingsBoundaryAt M Ex (f.base w) := by
  have hiso := isIso_stalkMap_of_not_mem_support h w hw
  have hlen : Ex.length = Ex'.length := hE.length_eq
  unfold IsSimpleNormalCrossingsBoundaryAt
  rw [← (ElkikReduction.isSncAt_iff_of_isIso_stalkMap _ _ f w hiso).1 ⊤ _ (Sum.elim M (fun j : Fin Ex.length => Ex.get j)),
    Scheme.IdealSheafData.comap_top]
  unfold ElkikReduction.IsSncAt
  have hlt : ∀ j : Fin Ex.length, j.1 < (Ex' ++ [C.comap f]).length := fun j => by
    rw [List.length_append, ← hlen]; exact Nat.lt_add_right _ j.2
  refine isSncIdealFamily_iff_of_extend_top _ _ _ (Sum.map id (fun j : Fin Ex.length => (⟨j.1, hlt j⟩ : Fin (Ex' ++ [C.comap f]).length)))
    ?_ ?_ ?_
  · refine Function.injective_id.sumMap ?_
    intro j j' hjj
    have h3 : (⟨j.1, hlt j⟩ : Fin (Ex' ++ [C.comap f]).length) = ⟨j'.1, hlt j'⟩ := hjj
    exact Fin.ext (Fin.mk.inj_iff.mp h3)
  · rintro (i | j)
    · exact stalkIdeal_eq_stalkIdeal_comap_of_not_mem_support (hM i) w hw
    · have hj : j.1 < Ex'.length := hlen ▸ j.2
      have e1 : (Ex' ++ [C.comap f]).get ⟨j.1, hlt j⟩ = Ex'.get ⟨j.1, hj⟩ := by
        simp only [List.get_eq_getElem]
        exact List.getElem_append_left hj
      show stalkIdeal ((Ex' ++ [C.comap f]).get ⟨j.1, hlt j⟩) w = stalkIdeal ((Ex.get j).comap f) w
      rw [e1]
      exact stalkIdeal_eq_stalkIdeal_comap_of_not_mem_support (hE.get j.2 hj) w hw
  · rintro (i | j) hj
    · exact absurd ⟨Sum.inl i, rfl⟩ hj
    · have hge : Ex'.length ≤ j.1 := by
        by_contra hc
        exact hj ⟨Sum.inr ⟨j.1, hlen ▸ not_le.mp hc⟩, rfl⟩
      have e1 : (Ex' ++ [C.comap f]).get j = C.comap f := by
        simp only [List.get_eq_getElem]
        rw [List.getElem_append_right hge]
        simp
      show stalkIdeal ((Ex' ++ [C.comap f]).get j) w = ⊤
      rw [e1]
      exact stalkIdeal_comap_eq_top_of_not_mem_support f C w hw

end BlowupAwayFromSupport

theorem admissibleSequenceIsoOffCenter : AdmissibleBlowupsPreserveSncOffCenters.{u} := by
  intro k _ _ X p _ _ _ Z ι M Ex t h
  induction h with
  | refl => exact fun w _ => ⟨Iff.rfl, fun D => Iff.rfl⟩
  | @tail s t _ hst ih =>
    obtain ⟨C, f, hf, -, hC, hπ, hM, Ex', hE, hEx⟩ := hst
    intro w hw
    rw [hπ] at hw ⊢
    rw [hEx]
    have hw' : s.π.base (f.base w) ∉ Z := hw
    have hfw : f.base w ∉ C.support := fun hc => hw' (hC hc)
    obtain ⟨i1, i2⟩ := ih (f.base w) hw'
    exact ⟨(BlowupAwayFromSupport.isSimpleNormalCrossingsBoundaryAt_iff_of_not_mem_support hf s.M t.M s.Ex Ex' hM hE w hfw).trans i1,
      fun D => (BlowupAwayFromSupport.isSimpleNormalCrossingsAt_preimage_iff_of_not_mem_support hf (s.π.base ⁻¹' D) w hfw).trans (i2 D)⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
