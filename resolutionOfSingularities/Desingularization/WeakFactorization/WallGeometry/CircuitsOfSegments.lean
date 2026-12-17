import Desingularization.WeakFactorization.WallGeometry.VerticalSegments
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.WallGeometry
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ}

private lemma cs_mem_iff {k : ℕ} {s : Finset (Fin k → ℤ)} {x : Fin k → ℚ} :
    x ∈ rationalCone s ↔ ∃ c : (Fin k → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • toRatVec v := by
  have h : ∀ v : Fin k → ℤ, toRatVec v = fun i => (v i : ℚ) := fun v => funext fun i => toRatVec.eq_1 v i
  simp only [rationalCone.eq_1, Set.mem_ofPred_eq, h]

private lemma cs_sum_mem {k : ℕ} {s : Finset (Fin k → ℤ)} {a : (Fin k → ℤ) → ℚ} (ha : ∀ v ∈ s, 0 ≤ a v) :
    ∑ v ∈ s, a v • toRatVec v ∈ rationalCone s := by
  refine cs_mem_iff.2 ⟨fun v => if v ∈ s then a v else 0, fun v => ?_, ?_⟩
  · by_cases h : v ∈ s
    · simp only [if_pos h]; exact ha v h
    · simp only [if_neg h]; exact le_refl 0
  · exact Finset.sum_congr rfl fun v hv => by simp only [if_pos hv]

private lemma cs_sum_ite {k : ℕ} {ζ η : Finset (Fin k → ℤ)} (hζ : ζ ⊆ η) (c : (Fin k → ℤ) → ℚ) :
    ∑ v ∈ η, (if v ∈ ζ then c v else 0) • toRatVec v = ∑ v ∈ ζ, c v • toRatVec v := by
  symm
  calc ∑ v ∈ ζ, c v • toRatVec v = ∑ v ∈ ζ, (if v ∈ ζ then c v else 0) • toRatVec v :=
        Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
    _ = _ := Finset.sum_subset hζ fun v _ hv => by rw [if_neg hv, zero_smul]

private lemma cs_gen_mem {k : ℕ} {s : Finset (Fin k → ℤ)} {u : Fin k → ℤ} (hu : u ∈ s) :
    toRatVec u ∈ rationalCone s := by
  have h := cs_sum_mem (s := s) (a := fun v => if v = u then 1 else 0)
    (fun v _ => by by_cases h : v = u <;> simp [h])
  have e : ∑ v ∈ s, (if v = u then (1 : ℚ) else 0) • toRatVec v = toRatVec u := by
    rw [Finset.sum_eq_single u (fun v _ hv => by rw [if_neg hv, zero_smul])
      (fun h => absurd hu h), if_pos rfl, one_smul]
  rw [e] at h
  exact h

private lemma cs_cone_mono {k : ℕ} {κ η : Finset (Fin k → ℤ)} (h : κ ⊆ η) {x : Fin k → ℚ}
    (hx : x ∈ rationalCone κ) : x ∈ rationalCone η := by
  obtain ⟨c, hc, rfl⟩ := cs_mem_iff.1 hx
  rw [← cs_sum_ite h c]
  exact cs_sum_mem fun v _ => by by_cases hv : v ∈ κ <;> simp [hv, hc v]

private lemma cs_li_zero {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V] {η : Finset (Fin k → ℤ)}
    {f : (Fin k → ℤ) → V} (h : LinearIndependent ℚ fun v : ((η : Set (Fin k → ℤ))) => f v)
    {g : (Fin k → ℤ) → ℚ} (hg : ∑ v ∈ η, g v • f v = 0) : ∀ v ∈ η, g v = 0 := by
  intro v hv
  have := (Fintype.linearIndependent_iff.1 h) (fun i => g i)
    (by rw [← hg]; exact Finset.sum_coe_sort η (fun i => g i • f i))
  exact this ⟨v, hv⟩

private lemma cs_coeff_eq {k : ℕ} {η : Finset (Fin k → ℤ)} (hη : Covering.LinearIndependentGens η)
    {a b : (Fin k → ℤ) → ℚ} (h : ∑ v ∈ η, a v • toRatVec v = ∑ v ∈ η, b v • toRatVec v) :
    ∀ v ∈ η, a v = b v := by
  rw [Covering.LinearIndependentGens.eq_1] at hη
  have h0 := cs_li_zero (f := toRatVec) (g := fun v => a v - b v) hη (by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact fun v hv => sub_eq_zero.1 (h0 v hv)

private lemma cs_proj_sum {ι : Type*} (s : Finset ι) (c : ι → ℚ) (w : ι → Fin (m + 1) → ℚ) :
    projRat (∑ v ∈ s, c v • w v) = ∑ v ∈ s, c v • projRat (w v) := by
  funext j
  simp [projRat, Finset.sum_apply]

private lemma cs_proj_smul (c : ℚ) (x : Fin (m + 1) → ℚ) : projRat (c • x) = c • projRat x := by
  funext j
  simp [projRat]

private lemma cs_proj_neg (x : Fin (m + 1) → ℚ) : projRat (-x) = -projRat x := by
  funext j
  simp [projRat]

private lemma cs_proj_vertical : projRat (vertical : Fin (m + 1) → ℚ) = 0 := by
  funext j
  simp [projRat, vertical, Pi.single_apply, Fin.castSucc_ne_last]

private lemma cs_vertical_ne : (vertical : Fin (m + 1) → ℚ) ≠ 0 := by
  intro h
  have h1 : (vertical : Fin (m + 1) → ℚ) (Fin.last m) = 1 := by simp [vertical]
  rw [h] at h1
  simp at h1

private lemma cs_mem_support {d : ℕ} {T : SimplicialFan d} {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ T.cones)
    {w : Fin d → ℚ} (hw : w ∈ rationalCone σ) : w ∈ T.support := by
  rw [SimplicialFan.support.eq_1]
  exact Set.mem_iUnion₂.2 ⟨σ, hσ, hw⟩

theorem not_independent_of_segment {η : Finset (Fin (m + 1) → ℤ)} {x : Fin (m + 1) → ℚ} {s : ℚ} (hs : s ≠ 0)
    (hx : x ∈ rationalCone η) (hxs : x + s • vertical ∈ rationalCone η) : ¬ ProjectionIndependent η := by
  intro hind
  obtain ⟨a, -, ha⟩ := cs_mem_iff.1 hx
  obtain ⟨b, -, hb⟩ := cs_mem_iff.1 hxs
  have key : s • (vertical : Fin (m + 1) → ℚ) = ∑ v ∈ η, (b v - a v) • toRatVec v := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hb, ← ha, add_sub_cancel_left]
  have hp := congrArg projRat key
  rw [cs_proj_smul, cs_proj_vertical, smul_zero, cs_proj_sum] at hp
  have hz := cs_li_zero (f := fun v => projRat (toRatVec v)) (g := fun v => b v - a v) hind hp.symm
  have h0 : s • (vertical : Fin (m + 1) → ℚ) = 0 := by
    rw [key]
    exact Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_smul]
  rcases smul_eq_zero.1 h0 with h | h
  · exact hs h
  · exact cs_vertical_ne h

theorem exists_circuit_of_segment {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones)
    {x : Fin (m + 1) → ℚ} {s : ℚ} (hs : s ≠ 0) (hx : x ∈ rationalCone η) (hxs : x + s • vertical ∈ rationalCone η)
    {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hℓ : LinearOnCone F η ℓ) : ∃ κ ⊆ η, IsFanCircuit S κ ∧ LinearOnCone F κ ℓ := by
  have hni := not_independent_of_segment hs hx hxs
  obtain ⟨κ, hκmem, hκmin⟩ := Finset.exists_min_image
    (η.powerset.filter fun τ => ¬ ProjectionIndependent τ) Finset.card
    ⟨η, Finset.mem_filter.2 ⟨Finset.mem_powerset_self η, hni⟩⟩
  obtain ⟨hκη, hκni⟩ := Finset.mem_filter.1 hκmem
  rw [Finset.mem_powerset] at hκη
  have hcirc : IsFanCircuit S κ := by
    rw [IsFanCircuit.eq_1]
    refine ⟨S.2 η hη κ hκη, hκni, fun τ hτ => ?_⟩
    by_contra hτi
    have := hκmin τ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hτ.subset.trans hκη), hτi⟩)
    exact absurd (Finset.card_lt_card hτ) (not_lt.2 this)
  have hlin : LinearOnCone F κ ℓ := by
    rw [LinearOnCone.eq_1] at hℓ ⊢
    exact fun y hy => hℓ y (cs_cone_mono hκη hy)
  exact ⟨κ, hκη, hcirc, hlin⟩

theorem isWall_of_segment (hF : IsProjectiveToricCobordism S Δ₀ F) {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones)
    {x : Fin (m + 1) → ℚ} {s : ℚ} (hs : s ≠ 0) (hx : x ∈ rationalCone η) (hxs : x + s • vertical ∈ rationalCone η)
    {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hℓ : LinearOnCone F η ℓ) : IsWallValue S F (ℓ vertical) := by
  obtain ⟨κ, -, hκ, hℓκ⟩ := exists_circuit_of_segment hη hs hx hxs hℓ
  rw [IsWallValue.eq_1]
  exact ⟨κ, ℓ, hκ, hℓκ, rfl⟩

theorem circuit_subset_of_segment (hF : IsProjectiveToricCobordism S Δ₀ F) (hg : IsGenericFunction S F) {σ : Finset (Fin (m + 1) → ℤ)} (hcirc : IsFanCircuit S σ)
    {ℓ₀ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hℓ₀ : LinearOnCone F σ ℓ₀) {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones)
    {x : Fin (m + 1) → ℚ} {s : ℚ} (hs : s ≠ 0) (hx : x ∈ rationalCone η) (hxs : x + s • vertical ∈ rationalCone η)
    {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hℓ : LinearOnCone F η ℓ) (he : ℓ vertical = ℓ₀ vertical) : σ ⊆ η := by
  obtain ⟨κ, hκη, hκ, hℓκ⟩ := exists_circuit_of_segment hη hs hx hxs hℓ
  by_cases h : σ = κ
  · rw [h]; exact hκη
  · exfalso
    rw [IsGenericFunction.eq_1] at hg
    exact hg σ κ hcirc hκ h ℓ₀ ℓ hℓ₀ hℓκ he.symm

theorem sum_ite_mem_smul {ζ η : Finset (Fin (m + 1) → ℤ)} (hζ : ζ ⊆ η) (c : (Fin (m + 1) → ℤ) → ℚ) :
    ∑ v ∈ η, (if v ∈ ζ then c v else 0) • toRatVec v = ∑ v ∈ ζ, c v • toRatVec v := by
  exact cs_sum_ite hζ c

theorem mem_of_coeff_ne_zero {η ζ : Finset (Fin (m + 1) → ℤ)} (hη : Covering.LinearIndependentGens η) (hζ : ζ ⊆ η) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ rationalCone ζ) {d : (Fin (m + 1) → ℤ) → ℚ} (hd : x = ∑ v ∈ η, d v • toRatVec v) {u : Fin (m + 1) → ℤ}
    (hu : u ∈ η) (hdu : d u ≠ 0) : u ∈ ζ := by
  by_contra hu'
  obtain ⟨c, -, hc⟩ := cs_mem_iff.1 hx
  have := cs_coeff_eq hη (a := d) (b := fun v => if v ∈ ζ then c v else 0) (by
    show ∑ v ∈ η, d v • toRatVec v = ∑ v ∈ η, (if v ∈ ζ then c v else 0) • toRatVec v
    rw [← hd, cs_sum_ite hζ, hc])
  rw [this u hu, if_neg hu'] at hdu
  exact hdu rfl

theorem mem_of_mul_coeff_neg {η ζ σ : Finset (Fin (m + 1) → ℤ)} {β : (Fin (m + 1) → ℤ) → ℚ} (hη : Covering.LinearIndependentGens η)
    (hζ : ζ ⊆ η) (hσ : σ ⊆ η) (hrel : vertical = ∑ u ∈ σ, β u • toRatVec u) {x : Fin (m + 1) → ℚ} {s : ℚ}
    (hx : x ∈ rationalCone ζ) (hxs : x + s • vertical ∈ rationalCone η) {u : Fin (m + 1) → ℤ} (hu : u ∈ σ) (hneg : s * β u < 0) :
    u ∈ ζ := by
  by_contra hu'
  obtain ⟨c, -, hc⟩ := cs_mem_iff.1 hx
  obtain ⟨b, hb0, hb⟩ := cs_mem_iff.1 hxs
  have key : ∑ v ∈ η, b v • toRatVec v =
      ∑ v ∈ η, ((if v ∈ ζ then c v else 0) + s * (if v ∈ σ then β v else 0)) • toRatVec v := by
    rw [← hb]
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    rw [cs_sum_ite hζ, cs_sum_ite hσ, ← hc, ← hrel]
  have h := cs_coeff_eq hη key u (hσ hu)
  rw [if_neg hu', if_pos hu, zero_add] at h
  have := hb0 u
  linarith

theorem subset_of_sum_mem_cone {η ζ : Finset (Fin (m + 1) → ℤ)} (hη : Covering.LinearIndependentGens η) (hζ : ζ ⊆ η)
    (hx : ∑ v ∈ η, toRatVec v ∈ rationalCone ζ) : η ⊆ ζ := by
  intro u hu
  exact mem_of_coeff_ne_zero hη hζ hx (d := fun _ => 1) (by simp) hu one_ne_zero

theorem apply_le_tangent (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) {θ σ : Finset (Fin (m + 1) → ℤ)} (hθ : θ ∈ S.cones)
    (hσθ : σ ⊆ θ) {β : (Fin (m + 1) → ℤ) → ℚ} (hrel : vertical = ∑ u ∈ σ, β u • toRatVec u)
    {ℓ₀ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hℓ₀ : LinearOnCone F σ ℓ₀) {z : Fin (m + 1) → ℚ} (hz : z ∈ rationalCone θ)
    {y : Fin (m + 1) → ℚ} (hy : y ∈ S.support) (hpy : projRat y = projRat z) :
    F y ≤ F z + (heightCoord y - heightCoord z) * ℓ₀ vertical := by
  have hy' : y = z + (heightCoord y - heightCoord z) • vertical := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [heightCoord, vertical]
    | cast j =>
      have hj := congrFun hpy j
      simp only [projRat] at hj
      simp [vertical, hj, Pi.single_apply, Fin.castSucc_ne_last]
  obtain ⟨σ₀, hσ₀, hθσ₀⟩ := hF.1 θ hθ
  by_cases hne : σ₀.Nonempty
  · obtain ⟨θ', hθ', hθθ', hθ'σ₀, hcard⟩ := hF.4 σ₀ hσ₀ hne θ hθ hθσ₀
    obtain ⟨ℓ', hℓ'⟩ := hF.3 σ₀ hσ₀ θ' hθ' hθ'σ₀ hcard
    have hEq : ∀ w ∈ rationalCone θ', F w = ℓ' w := fun w hw =>
      ((hℓ' w (cs_mem_support hθ' hw) (hθ'σ₀ ⟨w, hw, rfl⟩)).2).2 hw
    have hℓe : ℓ' vertical = ℓ₀ vertical := by
      rw [hrel, map_sum, map_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [map_smul, map_smul]
      congr 1
      have hu' : toRatVec u ∈ rationalCone σ := cs_gen_mem hu
      rw [← hEq _ (cs_cone_mono (hσθ.trans hθθ') hu'), hℓ₀ _ hu']
    have hyF := (hℓ' y hy (by rw [hpy]; exact hθσ₀ ⟨z, hz, rfl⟩)).1
    rw [hEq z (cs_cone_mono hθθ' hz), ← hℓe]
    calc F y ≤ ℓ' y := hyF
      _ = ℓ' z + (heightCoord y - heightCoord z) * ℓ' vertical := by
        conv_lhs => rw [hy']
        rw [map_add, map_smul, smul_eq_mul]
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    apply cs_vertical_ne (m := m)
    rw [hrel]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu' : toRatVec u ∈ rationalCone θ := cs_gen_mem (hσθ hu)
    have hp : projRat (toRatVec u) ∈ rationalCone (∅ : Finset (Fin m → ℤ)) := hθσ₀ ⟨_, hu', rfl⟩
    have hp0 : projRat (toRatVec u) = 0 := by
      obtain ⟨c, -, hcc⟩ := cs_mem_iff.1 hp
      simpa using hcc
    have h0 := (hc.1 θ hθ _ hu' _ hu' (by rw [hp0, neg_zero])).1
    rw [h0, smul_zero]

theorem sum_add_smul_vertical_mem_cone {σ K : Finset (Fin (m + 1) → ℤ)} (hK : K ⊆ σ) {β : (Fin (m + 1) → ℤ) → ℚ}
    (hrel : vertical = ∑ u ∈ σ, β u • toRatVec u) {s : ℚ} (h1 : ∀ u ∈ σ, u ∉ K → 0 ≤ s * β u)
    (h2 : ∀ u ∈ K, 0 ≤ 1 + s * β u) : ∑ u ∈ K, toRatVec u + s • vertical ∈ rationalCone σ := by
  have key : ∑ u ∈ K, toRatVec u + s • vertical =
      ∑ u ∈ σ, ((if u ∈ K then 1 else 0) + s * β u) • toRatVec u := by
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    rw [cs_sum_ite hK, ← hrel]
    simp only [one_smul]
  rw [key]
  refine cs_sum_mem fun u hu => ?_
  by_cases huK : u ∈ K
  · rw [if_pos huK]; exact h2 u huK
  · rw [if_neg huK, zero_add]; exact h1 u hu huK

noncomputable def stepBound (σ : Finset (Fin (m + 1) → ℤ)) (β : (Fin (m + 1) → ℤ) → ℚ) : ℚ :=
  1 / (1 + ∑ u ∈ σ, |β u|)

theorem stepBound_pos (σ : Finset (Fin (m + 1) → ℤ)) (β : (Fin (m + 1) → ℤ) → ℚ) : 0 < stepBound σ β := by
  unfold stepBound
  have : 0 ≤ ∑ u ∈ σ, |β u| := Finset.sum_nonneg fun u _ => abs_nonneg (β u)
  exact one_div_pos.2 (by linarith)

theorem one_add_mul_coeff_nonneg {σ : Finset (Fin (m + 1) → ℤ)} {β : (Fin (m + 1) → ℤ) → ℚ} {s : ℚ} (hs : |s| ≤ stepBound σ β)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ σ) : 0 ≤ 1 + s * β u := by
  unfold stepBound at hs
  have hT : 0 ≤ ∑ v ∈ σ, |β v| := Finset.sum_nonneg fun v _ => abs_nonneg (β v)
  have hb : |β u| ≤ ∑ v ∈ σ, |β v| := Finset.single_le_sum (fun v _ => abs_nonneg (β v)) hu
  have hs' : |s| * (1 + ∑ v ∈ σ, |β v|) ≤ 1 := by
    rwa [le_div_iff₀ (by linarith)] at hs
  have h1 : |s * β u| ≤ 1 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg s), abs_nonneg s]
  have h2 := neg_abs_le (s * β u)
  linarith

theorem coeff_pos_and_neg_nonempty (hc : IsToricCobordism S Δ Δ') {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones)
    {β : (Fin (m + 1) → ℤ) → ℚ} (hrel : vertical = ∑ u ∈ σ, β u • toRatVec u) (hne : ∀ u ∈ σ, β u ≠ 0) :
    (σ.filter (fun u => 0 < β u)).Nonempty ∧ (σ.filter (fun u => β u < 0)).Nonempty := by
  constructor
  · by_contra hP
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hP
    have hmem : -(vertical : Fin (m + 1) → ℚ) ∈ rationalCone σ := by
      have h' : -(vertical : Fin (m + 1) → ℚ) = ∑ u ∈ σ, (-β u) • toRatVec u := by
        rw [hrel, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ => (neg_smul (β u) (toRatVec u)).symm
      rw [h']
      exact cs_sum_mem fun u hu => neg_nonneg.2 (not_lt.1 (hP hu))
    have hp : projRat (-(vertical : Fin (m + 1) → ℚ)) = 0 := by
      rw [cs_proj_neg, cs_proj_vertical, neg_zero]
    exact cs_vertical_ne (neg_eq_zero.1 (hc.1 σ hσ _ hmem _ hmem (by rw [hp, neg_zero])).1)
  · by_contra hN
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hN
    have hmem : (vertical : Fin (m + 1) → ℚ) ∈ rationalCone σ := by
      rw [hrel]
      exact cs_sum_mem fun u hu => not_lt.1 (hN hu)
    exact cs_vertical_ne ((hc.1 σ hσ _ hmem _ hmem (by rw [cs_proj_vertical, neg_zero])).1)

end Desingularization.WeakFactorization.WallGeometry
