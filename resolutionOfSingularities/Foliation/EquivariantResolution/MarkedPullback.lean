import Foliation.EquivariantResolution.OrderReductionLiftStatement
import ResolutionCharZero.Blowup.NoetherianBlowup
import Foliation.EquivariantResolution.StrictPullbackTransfer
import ResolutionCharZero.Charts.SmoothDivisorOps

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem isNoetherian_blowupSeq_obj {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] (s : BlowupSeq X) :
    ∀ i, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i)
  | 0, _ => isNoetherian_of_iso s.isoZero.symm
  | (i + 1), hi => by
      have : AlgebraicGeometry.IsNoetherian (s.obj i) := isNoetherian_blowupSeq_obj s i (by omega)
      exact isNoetherian_of_isBlowup (s.isBlowup_blowupMap i (by omega))

theorem isMarkedAlongSeqOfBlowupDataIsMarked : IsMarkedAlongSeqOfBlowupDataIsMarked.{u} := by
  intro k _ X p _ s W μ E h
  refine ⟨(BlowupData.ofSeq s).ctrlIdeal W μ, (BlowupData.ofSeq s).bdry E, rfl, ?_, ?_⟩
  · intro i hi
    have := isNoetherian_blowupSeq_obj s i hi
    infer_instance
  · intro i hi
    refine ⟨?_, h.center_order i hi, ?_⟩
    · have := h.center_snc i hi
      rw [BlowupData.ofSeq_proj] at this
      exact this
    · exact (BlowupData.ofSeq s).pow_mul_ctrlIdeal_succ W μ i (h.divisible i hi)

section Pullback

theorem isLocalIso_of_isPullback_blowupSeq {X X' : Scheme.{u}} (h : X' ⟶ X) (hloc : IsLocalIso h) (s : BlowupSeq X)
    (s' : BlowupSeq X') (σ : ∀ i : ℕ, i ≤ s'.length → (s'.obj i ⟶ s.obj i))
    (hσ0 : σ 0 (Nat.zero_le _) ≫ s.isoZero.hom = s'.isoZero.hom ≫ h)
    (hσpb : ∀ i : ℕ, ∀ hi : i < s'.length,
      IsPullback (σ (i + 1) hi) (s'.blowupMap i) (s.blowupMap i) (σ i hi.le)) :
    ∀ i (hi : i ≤ s'.length), IsLocalIso (σ i hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have e : σ 0 hi = (s'.isoZero.hom ≫ h) ≫ s.isoZero.inv := (Iso.eq_comp_inv _).mpr hσ0
    rw [e]
    exact isLocalIso_comp_openImmersion (isLocalIso_openImmersion_comp s'.isoZero.hom hloc) s.isoZero.inv
  | succ i ih =>
    intro hi
    exact isLocalIso_of_isPullback (hσpb i hi) (ih (Nat.le_of_succ_le hi))

theorem isLocallyNoetherian_of_isLocalIso {X Y : Scheme.{u}} (f : Y ⟶ X) (hf : IsLocalIso f)
    [IsLocallyNoetherian X] : IsLocallyNoetherian Y := by
  choose V hV hVo using hf
  have hcov : TopologicalSpace.IsOpenCover V :=
    eq_top_iff.mpr fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hV y⟩
  rw [isLocallyNoetherian_iff_openCover (Y.openCoverOfIsOpenCover V hcov)]
  intro y
  exact @isLocallyNoetherian_of_isOpenImmersion _ _ ((V y).ι ≫ f) (hVo y) _

theorem orderAt_comap_of_isLocalIso {X Y : Scheme.{u}} (f : Y ⟶ X) (hf : IsLocalIso f) (I : X.IdealSheafData)
    (y : Y) : orderAt (I.comap f) y = orderAt I (f.base y) := by
  obtain ⟨V, hyV, hV⟩ := hf y
  have h1 := orderAt_comap_of_isOpenImmersion V.ι (I.comap f) ⟨y, hyV⟩
  rw [← Scheme.IdealSheafData.comap_comp, orderAt_comap_of_isOpenImmersion (V.ι ≫ f) I ⟨y, hyV⟩] at h1
  exact h1.symm

theorem hasSNCWith_comap_of_isLocalIso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) (hf : IsLocalIso f) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (hZ : HasSNCWith q Z E) :
    HasSNCWith (f ≫ q) (Z.comap f) (E.map fun D => D.comap f) := by
  intro y hy
  have hy' : f.base y ∈ Z.support := by
    rw [Scheme.IdealSheafData.support_comap] at hy
    exact hy
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := hZ (f.base y) hy'
  obtain ⟨V, hyV, hV⟩ := hf y
  let W : Y.Opens := V ⊓ f ⁻¹ᵁ U
  have hWU : W ≤ f ⁻¹ᵁ U := inf_le_right
  have hoi : IsOpenImmersion (f.resLE U W hWU) := by
    have e : f.resLE U W hWU ≫ U.ι = Y.homOfLE (inf_le_left : W ≤ V) ≫ V.ι ≫ f := by simp [W]
    have : IsOpenImmersion (f.resLE U W hWU ≫ U.ι) := by rw [e]; infer_instance
    exact IsOpenImmersion.of_comp _ U.ι
  have he : AlgebraicGeometry.Etale (f.resLE U W hWU) := inferInstance
  refine ⟨W, ⟨hyV, hxU⟩, m, EtaleChart.comapAlong q f c W hWU he, a, S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t
    simp only [List.length_map] at hi hj
    exact h1 i hi j hj t
  · intro i hi hnone
    have hi' : i < E.length := by simpa using hi
    rw [List.getElem_map, restrictIdeal_comap_eq_comap_resLE_restrictIdeal f _ U W hWU,
      h2 i hi' hnone, Scheme.IdealSheafData.comap_top]
  · intro i hi t ht
    have hi' : i < E.length := by simpa using hi
    rw [List.getElem_map, restrictIdeal_comap_eq_comap_resLE_restrictIdeal f _ U W hWU,
      h3 i hi' t ht, EtaleChart.comapAlong_coordIdeal]
  · rw [restrictIdeal_comap_eq_comap_resLE_restrictIdeal f Z U W hWU, h4, EtaleChart.comapAlong_coordIdeal]

theorem isMarkedAlongSeqStrictPullbackOfLocalIso : IsMarkedAlongSeqStrictPullbackOfLocalIso.{u} := by
  intro k _ _ X X' p _ h hloc s s' W μ hs hm
  obtain ⟨hlen, σ, hσ0, hσpb, hσc⟩ := hs
  obtain ⟨Ws, Es, hW0, hN, hstep⟩ := hm
  have F1 := isLocalIso_of_isPullback_blowupSeq h hloc s s' σ hσ0 hσpb
  have F2 := structMap_of_isStrictPullbackSeq h s s' σ hσ0 hσpb
  refine ⟨fun i => if hi : i ≤ s'.length then (Ws i).comap (σ i hi) else ⊤,
    fun i => if hi : i ≤ s'.length then (Es i).map (fun D => D.comap (σ i hi)) else [], ?_, ?_, ?_⟩
  · simp only [dif_pos (Nat.zero_le s'.length)]
    rw [hW0, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hσ0]
  · intro i hi
    have := hN i (hlen ▸ hi)
    exact isLocallyNoetherian_of_isLocalIso (σ i hi) (F1 i hi)
  · intro i hi
    have hi' : i < s.length := hlen ▸ hi
    obtain ⟨hsnc, hco, hid⟩ := hstep i hi'
    have hi1 : i + 1 ≤ s'.length := hi
    simp only [dif_pos hi.le, dif_pos hi1]
    rw [hσc i hi]
    refine ⟨?_, ?_, ?_⟩
    · have e : s'.structMap i ≫ h ≫ p = σ i hi.le ≫ s.structMap i ≫ p := by
        rw [← Category.assoc, ← F2 i hi.le, Category.assoc]
      rw [e]
      exact hasSNCWith_comap_of_isLocalIso _ (σ i hi.le) (F1 i hi.le) _ _ hsnc
    · intro y hy
      rw [Scheme.IdealSheafData.support_comap] at hy
      have := hco hy
      rw [mem_coSupport_iff] at this ⊢
      rw [orderAt_comap_of_isLocalIso (σ i hi.le) (F1 i hi.le)]
      exact this
    · have hw := (hσpb i hi).w
      calc Desingularization.Blowup.exceptionalIdeal (s'.blowupMap i) ((s.center i).comap (σ i hi.le)) ^ μ *
            (Ws (i + 1)).comap (σ (i + 1) hi1)
          = (Desingularization.Blowup.exceptionalIdeal (s.blowupMap i) (s.center i) ^ μ * Ws (i + 1)).comap (σ (i + 1) hi1) := by
            rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow, Desingularization.Blowup.exceptionalIdeal_eq_comap,
              Desingularization.Blowup.exceptionalIdeal_eq_comap, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
        _ = ((Ws i).comap (s.blowupMap i)).comap (σ (i + 1) hi1) := by rw [hid]
        _ = ((Ws i).comap (σ i hi.le)).comap (s'.blowupMap i) := by
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]

end Pullback

end Foliation.EquivariantResolution
