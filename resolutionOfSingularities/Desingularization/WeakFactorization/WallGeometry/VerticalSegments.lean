import Desingularization.WeakFactorization.Fans.IsIsolatedWall.Setting
import Desingularization.WeakFactorization.Fans.CobordismSlice.UpperBoundary
import Desingularization.WeakFactorization.Fans.Covering.LinearIndependence
import Desingularization.WeakFactorization.StarSubdivision.BasisFrame.Cones
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.WallGeometry
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ}

private theorem isClosed_cone_of_linearIndependent {d : ℕ} (η : Finset (Fin d → ℤ))
    (hli : LinearIndependent ℚ (fun v : {v // v ∈ η} => toRatVec (v : Fin d → ℤ))) :
    IsClosed (rationalCone η) := by
  let f : ({v // v ∈ η} → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    ∑ i : {v // v ∈ η}, (LinearMap.proj i : ({v // v ∈ η} → ℚ) →ₗ[ℚ] ℚ).smulRight (toRatVec (i : Fin d → ℤ))
  have hf : ∀ c, f c = ∑ i : {v // v ∈ η}, c i • toRatVec (i : Fin d → ℤ) := by
    intro c
    simp [f, LinearMap.sum_apply]
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [hf] at hc
    funext i
    exact Fintype.linearIndependent_iff.1 hli c hc i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  have hgf : ∀ c, g (f c) = c := fun c => by
    rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
  have heq : rationalCone η = {x | f (g x) = x} ∩ ⋂ i : {v // v ∈ η}, {x | 0 ≤ g x i} := by
    ext x
    constructor
    · intro hx
      rw [StarSubdivision.cone_eq_setOf_nonneg_combination] at hx
      obtain ⟨c, hc0, rfl⟩ := hx
      have hsum : ∑ v ∈ η, c v • toRatVec v = f (fun i => c i) := by
        rw [hf]
        exact (Finset.sum_coe_sort η (fun v => c v • toRatVec v)).symm
      rw [hsum]
      refine ⟨?_, Set.mem_iInter.2 fun i => ?_⟩
      · show f (g (f _)) = f _
        rw [hgf]
      · show 0 ≤ g (f _) i
        rw [hgf]
        exact hc0 _
    · rintro ⟨h1, h2⟩
      rw [Set.mem_iInter] at h2
      have h1' : f (g x) = x := h1
      have hx : x = ∑ i : {v // v ∈ η}, g x i • toRatVec (i : Fin d → ℤ) := by
        rw [← hf]
        exact h1'.symm
      rw [hx]
      exact StarSubdivision.sum_mem_cone _ _ (fun i _ =>
        StarSubdivision.smul_mem_cone (StarSubdivision.cast_mem_cone_of_mem i.2) (h2 i))
  rw [heq]
  have hfc : Continuous f := LinearMap.continuous_on_pi f
  have hgc : Continuous g := LinearMap.continuous_on_pi g
  exact (isClosed_eq (hfc.comp hgc) continuous_id).inter
    (isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp hgc))

theorem exists_cone_containing_segment {x w : Fin (m + 1) → ℚ} {δ : ℚ} (hδ : 0 < δ)
    (hseg : ∀ s, 0 ≤ s → s ≤ δ → x + s • w ∈ S.support) :
    ∃ η ∈ S.cones, ∃ s, 0 < s ∧ s ≤ δ ∧ x ∈ rationalCone η ∧ x + s • w ∈ rationalCone η := by
  classical
  let A : Set (Fin (m + 1) → ℚ) := ⋃ η ∈ S.cones.filter (fun η => x ∉ rationalCone η), rationalCone η
  have hA : IsClosed A := isClosed_biUnion_finset (fun η hη =>
    isClosed_cone_of_linearIndependent η (S.3 η (Finset.mem_filter.1 hη).1))
  have hxA : x ∉ A := by
    simp only [A, Set.mem_iUnion, not_exists]
    intro η hη hxη
    exact (Finset.mem_filter.1 hη).2 hxη
  have hcont : Continuous (fun s : ℚ => x + s • w) := continuous_const.add (continuous_id.smul continuous_const)
  have htend : Filter.Tendsto (fun s : ℚ => x + s • w) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have h := hcont.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ s in nhdsWithin (0 : ℚ) (Set.Ioi 0), x + s • w ∈ Aᶜ := htend (hA.isOpen_compl.mem_nhds hxA)
  have e2 : ∀ᶠ s in nhdsWithin (0 : ℚ) (Set.Ioi 0), s ∈ Set.Ioi 0 := self_mem_nhdsWithin
  have e3 : ∀ᶠ s in nhdsWithin (0 : ℚ) (Set.Ioi 0), s ≤ δ := nhdsWithin_le_nhds (Iic_mem_nhds hδ)
  have hev : ∀ᶠ s in nhdsWithin (0 : ℚ) (Set.Ioi 0), x + s • w ∈ Aᶜ ∧ s ∈ Set.Ioi 0 ∧ s ≤ δ :=
    e1.and (e2.and e3)
  obtain ⟨s, hsA, hs0, hsδ⟩ := hev.exists
  have hs0' : 0 < s := hs0
  obtain ⟨η, hη, hsη⟩ := CobordismSlice.mem_support.1 (hseg s hs0'.le hsδ)
  refine ⟨η, hη, s, hs0', hsδ, ?_, hsη⟩
  by_contra hxη
  exact hsA (Set.mem_iUnion₂.2 ⟨η, Finset.mem_filter.2 ⟨hη, hxη⟩, hsη⟩)

theorem height_add_smul_vertical (x : Fin (m + 1) → ℚ) (s : ℚ) : heightCoord (x + s • vertical) = heightCoord x + s := by
  simp [heightCoord, vertical]

theorem projection_add_smul_vertical (x : Fin (m + 1) → ℚ) (s : ℚ) : projRat (x + s • vertical) = projRat x := by
  funext i
  simp [projRat, vertical, Fin.castSucc_ne_last]

private theorem projRat_add' (x y : Fin (m + 1) → ℚ) : projRat (x + y) = projRat x + projRat y := by
  funext i
  simp [projRat]

private theorem projRat_sub' (x y : Fin (m + 1) → ℚ) : projRat (x - y) = projRat x - projRat y := by
  funext i
  simp [projRat]

private theorem projRat_smul' (r : ℚ) (x : Fin (m + 1) → ℚ) : projRat (r • x) = r • projRat x := by
  funext i
  simp [projRat]

private theorem projRat_sum_smul' {ι : Type*} (s : Finset ι) (c : ι → ℚ) (w : ι → Fin (m + 1) → ℚ) :
    projRat (∑ i ∈ s, c i • w i) = ∑ i ∈ s, c i • projRat (w i) := by
  funext j
  simp [projRat, Finset.sum_apply]

private theorem heightCoord_smul' (r : ℚ) (x : Fin (m + 1) → ℚ) : heightCoord (r • x) = r * heightCoord x := by
  simp [heightCoord]

private theorem smul_mem_support' {x : Fin (m + 1) → ℚ} (hx : x ∈ S.support) {r : ℚ} (hr : 0 ≤ r) :
    r • x ∈ S.support := by
  obtain ⟨σ, hσ, hxσ⟩ := CobordismSlice.mem_support.1 hx
  exact CobordismSlice.mem_support.2 ⟨σ, hσ, CobordismSlice.smul_mem_cone hxσ hr⟩

private theorem apply_smul' (hF : IsProjectiveToricCobordism S Δ₀ F) {x : Fin (m + 1) → ℚ} (hx : x ∈ S.support)
    {r : ℚ} (hr : 0 ≤ r) : F (r • x) = r * F x := by
  obtain ⟨σ, hσ, hxσ⟩ := CobordismSlice.mem_support.1 hx
  obtain ⟨ℓ, hℓ⟩ := hF.2 σ hσ
  rw [hℓ _ (CobordismSlice.smul_mem_cone hxσ hr), hℓ x hxσ, map_smul, smul_eq_mul]

private theorem add_mem' (hF : IsProjectiveToricCobordism S Δ₀ F) {σ₀ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones)
    {p q : Fin (m + 1) → ℚ} (hp : p ∈ S.support) (hpp : projRat p ∈ rationalCone σ₀) (hq : q ∈ S.support)
    (hqp : projRat q ∈ rationalCone σ₀) : p + q ∈ S.support ∧ projRat (p + q) ∈ rationalCone σ₀ := by
  have hmid : (1 / 2 : ℚ) • p + (1 / 2 : ℚ) • q ∈ S.support ∩ projRat ⁻¹' rationalCone σ₀ :=
    hF.5 σ₀ h0 ⟨hp, hpp⟩ ⟨hq, hqp⟩ (by norm_num) (by norm_num) (by norm_num)
  have heq : p + q = (2 : ℚ) • ((1 / 2 : ℚ) • p + (1 / 2 : ℚ) • q) := by
    rw [smul_add, smul_smul, smul_smul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact smul_mem_support' hmid.1 (by norm_num)
  · rw [projRat_add']
    exact StarSubdivision.add_mem_cone hpp hqp

private theorem exists_cone_proj_subset (hF : IsProjectiveToricCobordism S Δ₀ F) {σ₀ : Finset (Fin m → ℤ)}
    (h0 : σ₀ ∈ Δ₀.cones) {z : Fin (m + 1) → ℚ} (hz : z ∈ S.support) (hzp : projRat z ∈ rationalCone σ₀) :
    ∃ τ ∈ S.cones, z ∈ rationalCone τ ∧ projRat '' rationalCone τ ⊆ rationalCone σ₀ := by
  classical
  obtain ⟨τ, hτ, hzτ⟩ := CobordismSlice.mem_support.1 hz
  have hzτ' := hzτ
  rw [StarSubdivision.cone_eq_setOf_nonneg_combination] at hzτ'
  obtain ⟨c, hc0, hzc⟩ := hzτ'
  let τ' := τ.filter (fun v => 0 < c v)
  have hτ'S : τ' ∈ S.cones := S.2 τ hτ τ' (Finset.filter_subset _ _)
  have hzc' : z = ∑ v ∈ τ', c v • toRatVec v := by
    rw [hzc, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs with h
    · rfl
    · have : c v = 0 := le_antisymm (not_lt.1 h) (hc0 v)
      simp [this]
  obtain ⟨σ₁, h1, hsub1⟩ := hF.1 τ hτ
  obtain ⟨Fr⟩ := Δ₀.nonempty_frame_of_mem_cones h1
  let Fr' : StarSubdivision.BasisFrame (σ₀ ∩ σ₁) :=
    ⟨Fr.generator, Fr.rationalBasis, Fr.rationalBasis_eq, fun v hv =>
      Fr.subset_range_generator (Finset.mem_coe.2 (Finset.mem_inter.1 (Finset.mem_coe.1 hv)).2)⟩
  have hpw : ∀ w ∈ τ, projRat (toRatVec w) ∈ rationalCone σ₁ := fun w hw =>
    hsub1 ⟨_, StarSubdivision.cast_mem_cone_of_mem hw, rfl⟩
  have hz01 : projRat z ∈ rationalCone (σ₀ ∩ σ₁) := by
    rw [← Δ₀.4 σ₀ h0 σ₁ h1]
    exact ⟨hzp, hsub1 ⟨z, hzτ, rfl⟩⟩
  have key : ∀ v ∈ τ', projRat (toRatVec v) ∈ rationalCone (σ₀ ∩ σ₁) := by
    intro v hv
    have hvτ : v ∈ τ := (Finset.mem_filter.1 hv).1
    have hcv : 0 < c v := (Finset.mem_filter.1 hv).2
    have hv1 := (Fr.mem_cone_iff _).1 (hpw v hvτ)
    refine (Fr'.mem_cone_iff _).2 ⟨fun u hu => hv1.1 u (Finset.mem_inter.1 hu).2, fun i hi => ?_⟩
    show Fr.coordinate _ (Fr.generator i) = 0
    by_cases hi1 : Fr.generator i ∈ σ₁
    · have hz0 : Fr.coordinate (projRat z) (Fr.generator i) = 0 := ((Fr'.mem_cone_iff _).1 hz01).2 i hi
      have hsum : Fr.coordinate (projRat z) (Fr.generator i) =
          ∑ w ∈ τ', c w * Fr.coordinate (projRat (toRatVec w)) (Fr.generator i) := by
        rw [hzc', projRat_sum_smul', ← StarSubdivision.BasisFrame.coordinateLinearMap_apply, map_sum]
        simp [map_smul, StarSubdivision.BasisFrame.coordinateLinearMap_apply]
      have hnn : ∀ w ∈ τ', 0 ≤ c w * Fr.coordinate (projRat (toRatVec w)) (Fr.generator i) := fun w hw =>
        mul_nonneg (hc0 w) (((Fr.mem_cone_iff _).1 (hpw w (Finset.mem_filter.1 hw).1)).1 _ hi1)
      have h00 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by rw [← hsum]; exact hz0) v hv
      exact (mul_eq_zero.1 h00).resolve_left hcv.ne'
    · exact hv1.2 i hi1
  refine ⟨τ', hτ'S, ?_, ?_⟩
  · rw [StarSubdivision.cone_eq_setOf_nonneg_combination]
    exact ⟨c, hc0, hzc'⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [StarSubdivision.cone_eq_setOf_nonneg_combination] at hy
    obtain ⟨e, he0, rfl⟩ := hy
    rw [projRat_sum_smul']
    exact StarSubdivision.cone_mono Finset.inter_subset_left
      (StarSubdivision.sum_mem_cone _ _ (fun v hv => StarSubdivision.smul_mem_cone (key v hv) (he0 v)))

private theorem add_le' (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F)
    {σ₀ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones)
    {p q : Fin (m + 1) → ℚ} (hp : p ∈ S.support) (hpp : projRat p ∈ rationalCone σ₀) (hq : q ∈ S.support)
    (hqp : projRat q ∈ rationalCone σ₀) : F p + F q ≤ F (p + q) := by
  obtain ⟨hz, hzp⟩ := add_mem' hF h0 hp hpp hq hqp
  obtain ⟨τ, hτ, hzτ, hτsub⟩ := exists_cone_proj_subset hF h0 hz hzp
  rcases σ₀.eq_empty_or_nonempty with hemp | hne
  · subst hemp
    have hzero : ∀ w ∈ S.support, projRat w ∈ rationalCone (∅ : Finset (Fin m → ℤ)) → w = 0 := by
      intro w hw hwp
      obtain ⟨τw, hτw, hwτ, hτwsub⟩ := exists_cone_proj_subset hF h0 hw hwp
      have hpw : projRat w = 0 := by
        have h := hτwsub ⟨w, hwτ, rfl⟩
        rw [StarSubdivision.cone_eq_setOf_nonneg_combination] at h
        obtain ⟨c, -, hc'⟩ := h
        simpa using hc'
      exact (hc.1 τw hτw w hwτ w hwτ (by rw [hpw, neg_zero])).1
    have hp0 := hzero p hp hpp
    have hq0 := hzero q hq hqp
    subst hp0 hq0
    obtain ⟨ℓ, hℓ⟩ := hF.2 τ hτ
    have hF0 : F 0 = 0 := by rw [hℓ 0 (CobordismSlice.zero_mem_cone τ), map_zero]
    simp [hF0]
  · obtain ⟨σ', hσ', hτσ', hσ'sub, hcard⟩ := hF.4 σ₀ h0 hne τ hτ hτsub
    obtain ⟨ℓ, hℓ⟩ := hF.3 σ₀ h0 σ' hσ' hσ'sub hcard
    have h1 := (hℓ p hp hpp).1
    have h2 := (hℓ q hq hqp).1
    have h3 := ((hℓ (p + q) hz hzp).2).2 (StarSubdivision.cone_mono hτσ' hzτ)
    rw [h3, map_add]
    linarith

theorem exists_vertical_segment_of_not_mem_upper (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) {t : ℚ} {x : Fin (m + 1) → ℚ} (hx : x ∈ S.support)
    (hnt : x ∉ fiberMaxLocus S F t) :
    ∃ η ∈ S.cones, ∃ s : ℚ, s ≠ 0 ∧ x ∈ rationalCone η ∧ x + s • vertical ∈ rationalCone η ∧
      ∀ ℓ, LinearOnCone F η ℓ → 0 < s * (ℓ vertical - t) := by
  have hnot : ∃ y ∈ S.support, projRat y = projRat x ∧ F x - t * heightCoord x < F y - t * heightCoord y := by
    by_contra hcon
    push Not at hcon
    apply hnt
    rw [fiberMaxLocus.eq_1]
    exact ⟨hx, fun y hy hpy => hcon y hy hpy⟩
  obtain ⟨y, hy, hpy, hlt⟩ := hnot
  have hyx : y = x + (heightCoord y - heightCoord x) • vertical := CobordismSlice.eq_add_smul_vertical hpy
  obtain ⟨s', hs'def⟩ : ∃ s', s' = heightCoord y - heightCoord x := ⟨_, rfl⟩
  rw [← hs'def] at hyx
  have hs' : s' ≠ 0 := by
    intro h
    rw [h, zero_smul, add_zero] at hyx
    rw [hyx] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨τx, hτx, hxτ⟩ := CobordismSlice.mem_support.1 hx
  obtain ⟨σ₀, h0, hsub⟩ := hF.1 τx hτx
  have hxp : projRat x ∈ rationalCone σ₀ := hsub ⟨x, hxτ, rfl⟩
  have hyp : projRat y ∈ rationalCone σ₀ := hpy ▸ hxp
  have hpt : ∀ l : ℚ, x + l • (s' • vertical) = (1 - l) • x + l • y := by
    intro l
    rw [hyx, smul_add, sub_smul, one_smul]
    abel
  have hmem : ∀ l : ℚ, 0 ≤ l → l ≤ 1 → ((1 - l) • x ∈ S.support ∧ projRat ((1 - l) • x) ∈ rationalCone σ₀) ∧
      (l • y ∈ S.support ∧ projRat (l • y) ∈ rationalCone σ₀) := by
    intro l hl0 hl1
    refine ⟨⟨smul_mem_support' hx (sub_nonneg.2 hl1), ?_⟩, ⟨smul_mem_support' hy hl0, ?_⟩⟩
    · rw [projRat_smul']
      exact CobordismSlice.smul_mem_cone hxp (sub_nonneg.2 hl1)
    · rw [projRat_smul']
      exact CobordismSlice.smul_mem_cone hyp hl0
  have hconc : ∀ l : ℚ, 0 ≤ l → l ≤ 1 → (1 - l) * F x + l * F y ≤ F (x + l • (s' • vertical)) := by
    intro l hl0 hl1
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hmem l hl0 hl1
    rw [hpt l, ← apply_smul' hF hx (sub_nonneg.2 hl1), ← apply_smul' hF hy hl0]
    exact add_le' hc hF h0 h1 h2 h3 h4
  have hseg : ∀ l : ℚ, 0 ≤ l → l ≤ 1 → x + l • (s' • vertical) ∈ S.support := by
    intro l hl0 hl1
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hmem l hl0 hl1
    rw [hpt l]
    exact (add_mem' hF h0 h1 h2 h3 h4).1
  obtain ⟨η, hη, l, hl0, hl1, hxη, hxlη⟩ := exists_cone_containing_segment one_pos hseg
  refine ⟨η, hη, l * s', mul_ne_zero hl0.ne' hs', hxη, by rwa [mul_smul], fun ℓ hℓ => ?_⟩
  have hFx := hℓ x hxη
  have hFxl := hℓ _ hxlη
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hFxl
  have hc1 := hconc l hl0.le hl1
  have hpos : 0 < F y - F x - t * s' := by rw [hs'def]; linarith
  nlinarith [mul_pos hl0 hpos]

theorem apply_smul_of_projective (hF : IsProjectiveToricCobordism S Δ₀ F) {x : Fin (m + 1) → ℚ} (hx : x ∈ S.support) {r : ℚ} (hr : 0 ≤ r) :
    F (r • x) = r * F x := by
  exact apply_smul' hF hx hr

theorem smul_mem_support {x : Fin (m + 1) → ℚ} (hx : x ∈ S.support) {r : ℚ} (hr : 0 ≤ r) : r • x ∈ S.support := by
  exact smul_mem_support' hx hr

theorem add_mem_support_and_projection (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) {σ₀ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones)
    {p q : Fin (m + 1) → ℚ} (hp : p ∈ S.support) (hpp : projRat p ∈ rationalCone σ₀) (hq : q ∈ S.support)
    (hqp : projRat q ∈ rationalCone σ₀) : p + q ∈ S.support ∧ projRat (p + q) ∈ rationalCone σ₀ := by
  exact add_mem' hF h0 hp hpp hq hqp

theorem add_le_apply_add (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) {σ₀ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones)
    {p q : Fin (m + 1) → ℚ} (hp : p ∈ S.support) (hpp : projRat p ∈ rationalCone σ₀) (hq : q ∈ S.support)
    (hqp : projRat q ∈ rationalCone σ₀) : F p + F q ≤ F (p + q) := by
  exact add_le' hc hF h0 hp hpp hq hqp

theorem smul_mem_upper (hF : IsProjectiveToricCobordism S Δ₀ F) {t : ℚ} {x : Fin (m + 1) → ℚ} (hx : x ∈ fiberMaxLocus S F t) {r : ℚ} (hr : 0 < r) :
    r • x ∈ fiberMaxLocus S F t := by
  rw [fiberMaxLocus.eq_1] at hx ⊢
  refine ⟨smul_mem_support' hx.1 hr.le, fun y hy hpy => ?_⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = r • y' := ⟨r⁻¹ • y, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
  have hy' : y' ∈ S.support := by
    have h := smul_mem_support' hy (inv_nonneg.2 hr.le)
    rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h
  have hpy' : projRat y' = projRat x := by
    rw [projRat_smul', projRat_smul'] at hpy
    exact smul_right_injective _ hr.ne' hpy
  have key := hx.2 y' hy' hpy'
  rw [apply_smul' hF hy' hr.le, apply_smul' hF hx.1 hr.le, heightCoord_smul', heightCoord_smul']
  nlinarith [mul_le_mul_of_nonneg_left key hr.le]

theorem independent_of_cone_subset_upper (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) {t : ℚ} (hw : ¬ IsWallValue S F t)
    {ζ : Finset (Fin (m + 1) → ℤ)} (hζ : ζ ∈ S.cones) (htop : rationalCone ζ ⊆ fiberMaxLocus S F t) : ProjectionIndependent ζ := by
  by_contra hni
  obtain ⟨σ, hσζ, hcirc⟩ := CobordismSlice.exists_circuit_subset ζ.card ζ rfl hζ hni
  apply hw
  obtain ⟨ℓ, hℓ⟩ := hF.2 ζ hζ
  refine ⟨σ, ℓ, hcirc, fun x hx => hℓ x (StarSubdivision.cone_mono hσζ hx), ?_⟩
  have hσS : σ ∈ S.cones := hcirc.1
  have hdep : ¬ ProjectionIndependent σ := hcirc.2.1
  rw [ProjectionIndependent.eq_1, Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, i, hi⟩ := hdep
  have hmax : ∀ q : ℚ, max q 0 - max (-q) 0 = q := fun q => by
    rcases le_total 0 q with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      ring
  let a : Fin (m + 1) → ℚ := ∑ j, max (g j) 0 • toRatVec (j : Fin (m + 1) → ℤ)
  let b : Fin (m + 1) → ℚ := ∑ j, max (-g j) 0 • toRatVec (j : Fin (m + 1) → ℤ)
  have ha : a ∈ rationalCone σ := StarSubdivision.sum_mem_cone _ _ (fun j _ =>
    StarSubdivision.smul_mem_cone (StarSubdivision.cast_mem_cone_of_mem j.2) (le_max_right _ _))
  have hb : b ∈ rationalCone σ := StarSubdivision.sum_mem_cone _ _ (fun j _ =>
    StarSubdivision.smul_mem_cone (StarSubdivision.cast_mem_cone_of_mem j.2) (le_max_right _ _))
  have hab : a - b = ∑ j, g j • toRatVec (j : Fin (m + 1) → ℤ) := by
    simp only [a, b]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← sub_smul, hmax]
  have hpab : projRat a = projRat b := by
    have h : projRat (a - b) = 0 := by
      rw [hab, projRat_sum_smul']
      exact hg
    rw [projRat_sub'] at h
    exact sub_eq_zero.1 h
  have hne : a ≠ b := by
    intro h
    have h0 : ∑ j, g j • toRatVec (j : Fin (m + 1) → ℤ) = 0 := by rw [← hab, h, sub_self]
    exact hi (Fintype.linearIndependent_iff.1 (S.3 σ hσS) g h0 i)
  have hA := htop (StarSubdivision.cone_mono hσζ ha)
  have hB := htop (StarSubdivision.cone_mono hσζ hb)
  rw [fiberMaxLocus.eq_1] at hA hB
  have e1 := hA.2 b hB.1 hpab.symm
  have e2 := hB.2 a hA.1 hpab
  have hFa := hℓ a (StarSubdivision.cone_mono hσζ ha)
  have hFb := hℓ b (StarSubdivision.cone_mono hσζ hb)
  have hv : a = b + (heightCoord a - heightCoord b) • vertical := CobordismSlice.eq_add_smul_vertical hpab
  have hhne : heightCoord a - heightCoord b ≠ 0 := by
    intro h0
    apply hne
    rw [hv, h0, zero_smul, add_zero]
  have hℓa : ℓ a = ℓ b + (heightCoord a - heightCoord b) * ℓ vertical := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, smul_eq_mul]
  have heq : F a - t * heightCoord a = F b - t * heightCoord b := le_antisymm e2 e1
  rw [hFa, hFb, hℓa] at heq
  have hprod : (heightCoord a - heightCoord b) * (ℓ vertical - t) = 0 := by linear_combination heq
  exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left hhne)

end Desingularization.WeakFactorization.WallGeometry
