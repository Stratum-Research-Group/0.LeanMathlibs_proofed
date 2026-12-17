import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.UnimodularVertices
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem cone_mono {τ τ' : Finset (Fin m → ℤ)} (h : τ ⊆ τ') : rationalCone τ ⊆ rationalCone τ' := by
  classical
  rintro x ⟨a, ha, rfl⟩
  refine ⟨fun v => if v ∈ τ then a v else 0, fun v => by dsimp only; split_ifs <;> simp [ha v], ?_⟩
  rw [← Finset.sum_subset h (f := fun v => (if v ∈ τ then a v else 0) • (fun i => ((v i : ℤ) : ℚ)))
    (fun v _ hv => by simp [hv])]
  exact Finset.sum_congr rfl (fun v hv => by simp [hv])

theorem smul_mem_cone {τ : Finset (Fin m → ℤ)} {x : Fin m → ℚ} (hx : x ∈ rationalCone τ) {a : ℚ} (ha : 0 ≤ a) :
    a • x ∈ rationalCone τ := by
  obtain ⟨b, hb, rfl⟩ := hx
  refine ⟨fun v => a * b v, fun v => mul_nonneg ha (hb v), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun v _ => by rw [smul_smul])

theorem toRat_mem_cone {τ : Finset (Fin m → ℤ)} {v : Fin m → ℤ} (hv : v ∈ τ) : toRat v ∈ rationalCone τ := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [hw]) (fun h => absurd hv h)]
  funext i
  simp [toRat]

def IsNewtonVertex (F : NewtonData m) (S : Finset (Fin m)) (g : Fin m → ℤ) : Prop :=
  S ∈ F.strata ∧ g ∈ F.exponents S ∧ IsPointedAt S (F.exponents S) g

theorem IsNewtonVertex.isUnimodularVertex {F : NewtonData m} {S : Finset (Fin m)} {g : Fin m → ℤ} (h : IsNewtonVertex F S g) :
    IsUnimodularVertex S (F.exponents S) g (F.ray S g) (F.dualRay S g) := by
  exact F.isUnimodularVertex S h.1 g h.2.1 h.2.2

theorem IsNewtonVertex.mem_cone_iff {F : NewtonData m} {S : Finset (Fin m)} {g : Fin m → ℤ} (h : IsNewtonVertex F S g) (w : Fin m → ℚ) :
    w ∈ rationalCone (F.vertexRays S g) ↔ (∀ l, 0 ≤ w l) ∧ (∀ l, l ∉ S → w l = 0) ∧ pairing g w = supportFunction (F.exponents S) w := by
  have hF := h.isUnimodularVertex
  have hsupp := F.exponents_supportedIn_nonneg S h.1
  unfold NewtonData.vertexRays
  rw [hF.mem_cone_rays_iff (fun γ hγ => (hsupp γ hγ).1) (hsupp g h.2.1).1 w, pairing_eq_supportFunction_iff h.2.1 w]

noncomputable def minimalFace (F : NewtonData m) (S : Finset (Fin m)) (g : Fin m → ℤ) (v : Fin m → ℚ) : Finset (Fin m → ℤ) := by
  classical
  exact (S.filter (fun i => 0 < pairing (F.dualRay S g i) v)).image (F.ray S g)

theorem minimalFace_subset_vertexRays (F : NewtonData m) (S : Finset (Fin m)) (g : Fin m → ℤ) (v : Fin m → ℚ) : minimalFace F S g v ⊆ F.vertexRays S g := by
  unfold minimalFace NewtonData.vertexRays
  exact Finset.image_subset_image (Finset.filter_subset _ _)

theorem ray_mem_minimalFace_iff {F : NewtonData m} {S : Finset (Fin m)} {g : Fin m → ℤ} (h : IsNewtonVertex F S g) (v : Fin m → ℚ)
    {i : Fin m} (hi : i ∈ S) : F.ray S g i ∈ minimalFace F S g v ↔ 0 < pairing (F.dualRay S g i) v := by
  have hF := h.isUnimodularVertex
  unfold minimalFace
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨hj, hpos⟩, hji⟩
    rwa [← hF.ray_injective hj hi hji]
  · intro hpos
    exact ⟨i, ⟨hi, hpos⟩, rfl⟩

theorem mem_cone_minimalFace {F : NewtonData m} {S : Finset (Fin m)} {g : Fin m → ℤ} (h : IsNewtonVertex F S g) {v : Fin m → ℚ}
    (hv : v ∈ rationalCone (F.vertexRays S g)) : v ∈ rationalCone (minimalFace F S g v) := by
  have hF := h.isUnimodularVertex
  have hc := (hF.mem_cone_iff (F.vertexRays S g) (fun y hy => hy) v).1 hv
  refine (hF.mem_cone_iff _ (minimalFace_subset_vertexRays F S g v) v).2
    ⟨hc.1, fun i hi => ⟨(hc.2 i hi).1, fun hn => ?_⟩⟩
  rw [ray_mem_minimalFace_iff h v hi] at hn
  exact le_antisymm (not_lt.1 hn) (hc.2 i hi).1

theorem minimalFace_subset_of_mem_cone {F : NewtonData m} {S : Finset (Fin m)} {g : Fin m → ℤ} (h : IsNewtonVertex F S g)
    {τ : Finset (Fin m → ℤ)} (hτ : τ ⊆ F.vertexRays S g) {v : Fin m → ℚ} (hv : v ∈ rationalCone τ) : minimalFace F S g v ⊆ τ := by
  have hF := h.isUnimodularVertex
  have hc := (hF.mem_cone_iff τ hτ v).1 hv
  intro x hx
  unfold minimalFace at hx
  simp only [Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨i, ⟨hi, hpos⟩, rfl⟩ := hx
  by_contra hn
  exact hpos.ne' ((hc.2 i hi).2 hn)

private theorem supportFunction_eq_of_mem_both {F : NewtonData m} {S S' : Finset (Fin m)} {g g' : Fin m → ℤ}
    (h : IsNewtonVertex F S g) (h' : IsNewtonVertex F S' g') {y : Fin m → ℚ}
    (hy : y ∈ rationalCone (F.vertexRays S g)) (hy' : ∀ l, l ∉ S' → y l = 0) :
    supportFunction (F.exponents S') y = pairing g y := by
  obtain ⟨hnn, hS, heq⟩ := (h.mem_cone_iff y).1 hy
  have hT : ∀ l, l ∉ S ∩ S' → y l = 0 := by
    intro l hl
    rw [Finset.mem_inter, not_and_or] at hl
    rcases hl with hl | hl
    · exact hS l hl
    · exact hy' l hl
  rw [heq, F.supportFunction_compat S h.1 (S ∩ S') Finset.inter_subset_left y hnn hT,
    F.supportFunction_compat S' h'.1 (S ∩ S') Finset.inter_subset_right y hnn hT]

theorem ray_mem_cone_minimalFace {F : NewtonData m} {S S' : Finset (Fin m)} {g g' : Fin m → ℤ} (h : IsNewtonVertex F S g) (h' : IsNewtonVertex F S' g')
    {v : Fin m → ℚ} (hv : v ∈ rationalCone (F.vertexRays S g)) (hv' : v ∈ rationalCone (F.vertexRays S' g')) {i : Fin m} (hi : i ∈ S)
    (hpos : 0 < pairing (F.dualRay S g i) v) : toRat (F.ray S g i) ∈ rationalCone (minimalFace F S' g' v) := by
  have hF := h.isUnimodularVertex
  have hF' := h'.isUnimodularVertex
  have hcone := (hF.mem_cone_iff (F.vertexRays S g) (fun y hy => hy) v).1 hv
  have hx : toRat (F.ray S g i) ∈ rationalCone (F.vertexRays S g) := toRat_mem_cone (Finset.mem_image_of_mem _ hi)
  have hw : v - pairing (F.dualRay S g i) v • toRat (F.ray S g i) ∈ rationalCone (F.vertexRays S g) := by
    refine (hF.mem_cone_iff (F.vertexRays S g) (fun y hy => hy) _).2
      ⟨fun l hl => ?_, fun j hj => ⟨?_, fun hn => absurd (Finset.mem_image_of_mem (F.ray S g) hj) hn⟩⟩
    · have h0 : F.ray S g i l = 0 := hF.ray_supportedIn i hi l hl
      simp [toRat, h0, hcone.1 l hl]
    · rw [pairing_sub, pairing_smul, hF.pairing_dualRay_ray hj hi]
      split_ifs with hji
      · subst hji
        simp
      · simpa using (hcone.2 j hj).1
  have hvw : v = (v - pairing (F.dualRay S g i) v • toRat (F.ray S g i)) +
      pairing (F.dualRay S g i) v • toRat (F.ray S g i) := (sub_add_cancel _ _).symm
  generalize pairing (F.dualRay S g i) v = a at hpos hw hvw
  generalize toRat (F.ray S g i) = x at hx hw hvw ⊢
  generalize v - a • x = w at hw hvw
  have hvS' := (h'.mem_cone_iff v).1 hv'
  have hwnn := ((h.mem_cone_iff w).1 hw).1
  have hxnn := ((h.mem_cone_iff x).1 hx).1
  have hsuppw : ∀ l, l ∉ S' → w l = 0 := by
    intro l hl
    have e := congrFun hvw l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvS'.2.1 l hl] at e
    linarith [hwnn l, mul_nonneg hpos.le (hxnn l)]
  have hsuppx : ∀ l, l ∉ S' → x l = 0 := by
    intro l hl
    have e := congrFun hvw l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvS'.2.1 l hl] at e
    have hax : a * x l = 0 := by linarith [hwnn l, mul_nonneg hpos.le (hxnn l)]
    exact (mul_eq_zero.1 hax).resolve_left hpos.ne'
  have hSFw := supportFunction_eq_of_mem_both h h' hw hsuppw
  have hSFx := supportFunction_eq_of_mem_both h h' hx hsuppx
  have hSFv := supportFunction_eq_of_mem_both h h' hv hvS'.2.1
  have hgv : pairing g' v = supportFunction (F.exponents S') v := hvS'.2.2
  have hlw := supportFunction_le h'.2.1 w
  have hlx := supportFunction_le h'.2.1 x
  have hlin' : pairing g' v = pairing g' w + a * pairing g' x := by rw [hvw, pairing_add, pairing_smul]
  have hlin : pairing g v = pairing g w + a * pairing g x := by rw [hvw, pairing_add, pairing_smul]
  have hsum : (pairing g' w - supportFunction (F.exponents S') w) +
      a * (pairing g' x - supportFunction (F.exponents S') x) = 0 := by
    rw [hSFw, hSFx]
    linear_combination -hlin' + hlin + hgv + hSFv
  have hXn := sub_nonneg.2 hlx
  have hWn := sub_nonneg.2 hlw
  have haX : a * (pairing g' x - supportFunction (F.exponents S') x) = 0 := by
    linarith [mul_nonneg hpos.le hXn]
  have hX0 := (mul_eq_zero.1 haX).resolve_left hpos.ne'
  have hW0 : pairing g' w - supportFunction (F.exponents S') w = 0 := by linarith
  have hxS' : x ∈ rationalCone (F.vertexRays S' g') := (h'.mem_cone_iff x).2 ⟨hxnn, hsuppx, sub_eq_zero.1 hX0⟩
  have hwS' : w ∈ rationalCone (F.vertexRays S' g') := (h'.mem_cone_iff w).2 ⟨hwnn, hsuppw, sub_eq_zero.1 hW0⟩
  have hxc := (hF'.mem_cone_iff (F.vertexRays S' g') (fun y hy => hy) x).1 hxS'
  have hwc := (hF'.mem_cone_iff (F.vertexRays S' g') (fun y hy => hy) w).1 hwS'
  refine (hF'.mem_cone_iff _ (minimalFace_subset_vertexRays F S' g' v) x).2
    ⟨hxc.1, fun k hk => ⟨(hxc.2 k hk).1, fun hn => ?_⟩⟩
  rw [ray_mem_minimalFace_iff h' v hk, not_lt] at hn
  have e : pairing (F.dualRay S' g' k) v = pairing (F.dualRay S' g' k) w + a * pairing (F.dualRay S' g' k) x := by
    rw [hvw, pairing_add, pairing_smul]
  have h1 := (hwc.2 k hk).1
  have h2 := (hxc.2 k hk).1
  have hax : a * pairing (F.dualRay S' g' k) x = 0 := by linarith [mul_nonneg hpos.le h2]
  exact (mul_eq_zero.1 hax).resolve_left hpos.ne'

theorem minimalFace_subset {F : NewtonData m} {S S' : Finset (Fin m)} {g g' : Fin m → ℤ} (h : IsNewtonVertex F S g) (h' : IsNewtonVertex F S' g')
    {v : Fin m → ℚ} (hv : v ∈ rationalCone (F.vertexRays S g)) (hv' : v ∈ rationalCone (F.vertexRays S' g')) : minimalFace F S g v ⊆ minimalFace F S' g' v := by
  have hF := h.isUnimodularVertex
  have hF' := h'.isUnimodularVertex
  intro y hy
  have hy0 := hy
  unfold minimalFace at hy0
  simp only [Finset.mem_image, Finset.mem_filter] at hy0
  obtain ⟨i, ⟨hi, hpos⟩, rfl⟩ := hy0
  have hxm := ray_mem_cone_minimalFace h h' hv hv' hi hpos
  have hxc := (hF'.mem_cone_iff _ (minimalFace_subset_vertexRays F S' g' v) _).1 hxm
  have hsupp : SupportedIn S' (F.ray S g i) := fun l hl => by
    have := hxc.1 l hl
    simpa [toRat] using this
  have hexp := hF'.eq_sum_intPairing_smul (F.ray S g i) hsupp
  have hb : ∀ k ∈ S', 0 ≤ intPairing (F.dualRay S' g' k) (F.ray S g i) := fun k hk => by
    have := (hxc.2 k hk).1
    rw [pairing_toRat] at this
    exact_mod_cast this
  have hbpos : ∀ k ∈ S', intPairing (F.dualRay S' g' k) (F.ray S g i) ≠ 0 →
      0 < pairing (F.dualRay S' g' k) v := fun k hk hne => by
    by_contra hn
    rw [← ray_mem_minimalFace_iff h' v hk] at hn
    apply hne
    have := (hxc.2 k hk).2 hn
    rw [pairing_toRat] at this
    exact_mod_cast this
  have hc : ∀ k ∈ S', 0 < pairing (F.dualRay S' g' k) v →
      SupportedIn S (F.ray S' g' k) ∧ ∀ j ∈ S, 0 ≤ intPairing (F.dualRay S g j) (F.ray S' g' k) := fun k hk hk0 => by
    have hm := ray_mem_cone_minimalFace h' h hv' hv hk hk0
    have hmc := (hF.mem_cone_iff _ (minimalFace_subset_vertexRays F S g v) _).1 hm
    refine ⟨fun l hl => by simpa [toRat] using hmc.1 l hl, fun j hj => ?_⟩
    have := (hmc.2 j hj).1
    rw [pairing_toRat] at this
    exact_mod_cast this
  have hkey : ∀ j ∈ S, intPairing (F.dualRay S g j) (F.ray S g i) = ∑ k ∈ S',
      intPairing (F.dualRay S' g' k) (F.ray S g i) * intPairing (F.dualRay S g j) (F.ray S' g' k) := by
    intro j _
    conv_lhs => rw [hexp]
    rw [intPairing_sum_right]
    exact Finset.sum_congr rfl (fun k _ => by rw [intPairing_smul_right])
  have hterm : ∀ j ∈ S, ∀ k ∈ S', 0 ≤ intPairing (F.dualRay S' g' k) (F.ray S g i) *
      intPairing (F.dualRay S g j) (F.ray S' g' k) := fun j hj k hk => by
    by_cases hb0 : intPairing (F.dualRay S' g' k) (F.ray S g i) = 0
    · rw [hb0, zero_mul]
    · exact mul_nonneg (hb k hk) ((hc k hk (hbpos k hk hb0)).2 j hj)
  have hti := hkey i hi
  rw [hF.dual_pairing i hi i hi, if_pos rfl] at hti
  obtain ⟨k, hk, hk1⟩ : ∃ k ∈ S', intPairing (F.dualRay S' g' k) (F.ray S g i) *
      intPairing (F.dualRay S g i) (F.ray S' g' k) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    rw [Finset.sum_eq_zero hall] at hti
    exact one_ne_zero hti
  have hle := Finset.single_le_sum (f := fun k => intPairing (F.dualRay S' g' k) (F.ray S g i) *
      intPairing (F.dualRay S g i) (F.ray S' g' k)) (fun k hk => hterm i hi k hk) hk
  rw [← hti] at hle
  have hbk0 : intPairing (F.dualRay S' g' k) (F.ray S g i) ≠ 0 := fun h0 => hk1 (by rw [h0, zero_mul])
  have hck0 : intPairing (F.dualRay S g i) (F.ray S' g' k) ≠ 0 := fun h0 => hk1 (by rw [h0, mul_zero])
  have hkS := hc k hk (hbpos k hk hbk0)
  have hbge : 1 ≤ intPairing (F.dualRay S' g' k) (F.ray S g i) := by
    have := hb k hk
    omega
  have hcge : 1 ≤ intPairing (F.dualRay S g i) (F.ray S' g' k) := by
    have := hkS.2 i hi
    omega
  have hb1 : intPairing (F.dualRay S' g' k) (F.ray S g i) = 1 := by nlinarith
  have hcj : ∀ j ∈ S, j ≠ i → intPairing (F.dualRay S g j) (F.ray S' g' k) = 0 := by
    intro j hj hji
    have h0 := hkey j hj
    rw [hF.dual_pairing j hj i hi, if_neg hji] at h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => hterm j hj k hk)).1 h0.symm k hk
    rw [hb1, one_mul] at hz
    exact hz
  have hci : intPairing (F.dualRay S g i) (F.ray S' g' k) = 1 := by nlinarith
  have hray : F.ray S' g' k = F.ray S g i := by
    rw [hF.eq_sum_intPairing_smul (F.ray S' g' k) hkS.1,
      Finset.sum_eq_single i (fun j hj hji => by rw [hcj j hj hji, zero_smul]) (fun h => absurd hi h), hci, one_smul]
  rw [← hray]
  exact (ray_mem_minimalFace_iff h' v hk).2 (hbpos k hk hbk0)

theorem minimalFace_eq {F : NewtonData m} {S S' : Finset (Fin m)} {g g' : Fin m → ℤ} (h : IsNewtonVertex F S g) (h' : IsNewtonVertex F S' g')
    {v : Fin m → ℚ} (hv : v ∈ rationalCone (F.vertexRays S g)) (hv' : v ∈ rationalCone (F.vertexRays S' g')) : minimalFace F S g v = minimalFace F S' g' v := by
  exact Finset.Subset.antisymm (minimalFace_subset h h' hv hv') (minimalFace_subset h' h hv' hv)

end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
