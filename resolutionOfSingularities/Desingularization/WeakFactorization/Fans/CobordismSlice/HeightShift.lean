import Desingularization.WeakFactorization.Fans.CobordismSlice.VerticalSlopes
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

def heightShiftedFunction {m : ℕ} (F : (Fin (m + 1) → ℚ) → ℚ) (a : ℚ) (x : Fin (m + 1) → ℚ) : ℚ := F x - a * heightCoord x

section
variable {d : ℕ}

theorem cast_basis_linearIndependent (b : Module.Basis (Fin d) ℤ (Fin d → ℤ)) :
    LinearIndependent ℚ (fun i => toRatVec (b i)) := by
  let f : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℚ) :=
    LinearMap.pi fun i => (Algebra.linearMap ℤ ℚ).comp (LinearMap.proj i)
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u w huw
    funext i
    have := congrFun huw i
    simpa [f] using this
  have h := b.linearIndependent.map' f hf
  have e : (fun i => toRatVec (b i)) = f ∘ b := by
    funext i j
    simp [f, toRatVec]
  have h' : LinearIndependent ℤ (fun i => toRatVec (b i)) := by
    rw [e]; exact h
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp h'

theorem regularFan_linearIndependent (Δ : RegularFan d) {σ : Finset (Fin d → ℤ)} (hσ : σ ∈ Δ.cones) :
    LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)) := by
  obtain ⟨b, hb⟩ := Δ.unimodular σ hσ
  have hmem : ∀ v : (σ : Set (Fin d → ℤ)), ∃ i, b i = (v : Fin d → ℤ) := fun v => hb v.2
  choose g hg using hmem
  have hinj : Function.Injective g := by
    intro v w h
    apply Subtype.ext
    rw [← hg v, ← hg w, h]
  have e : (fun v : (σ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)) = (fun i => toRatVec (b i)) ∘ g := by
    funext v
    simp only [Function.comp, hg v]
  rw [e]
  exact (cast_basis_linearIndependent b).comp g hinj

private theorem hsCone_zero (s : Finset (Fin d → ℤ)) : (0 : Fin d → ℚ) ∈ rationalCone s :=
  ⟨fun _ => 0, fun _ => le_refl 0, by simp⟩

private theorem hsCone_add {s : Finset (Fin d → ℤ)} {x y : Fin d → ℚ}
    (hx : x ∈ rationalCone s) (hy : y ∈ rationalCone s) : x + y ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  refine ⟨fun v => c v + c' v, fun v => add_nonneg (hc v) (hc' v), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib]

private theorem hsCone_smul {s : Finset (Fin d → ℤ)} {x : Fin d → ℚ} {t : ℚ} (ht : 0 ≤ t)
    (hx : x ∈ rationalCone s) : t • x ∈ rationalCone s := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun v => t * c v, fun v => mul_nonneg ht (hc v), ?_⟩
  simp only [Finset.smul_sum, smul_smul]

private theorem hsCone_gen {s : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ s) :
    toRatVec v ∈ rationalCone s := by
  refine ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, hv]
  rfl

private theorem hsCone_sum {α : Type*} {s : Finset (Fin d → ℤ)} {ρ : Finset α} (c : α → ℚ)
    (hc : ∀ v, 0 ≤ c v) (u : α → (Fin d → ℚ)) (hu : ∀ v ∈ ρ, u v ∈ rationalCone s) :
    ∑ v ∈ ρ, c v • u v ∈ rationalCone s :=
  Finset.sum_induction _ (· ∈ rationalCone s) (fun _ _ => hsCone_add) (hsCone_zero s)
    fun v hv => hsCone_smul (hc v) (hu v hv)

private theorem hsCone_mono {ρ σ : Finset (Fin d → ℤ)} (h : ρ ⊆ σ) :
    rationalCone ρ ⊆ rationalCone σ := by
  rintro x ⟨c, hc, rfl⟩
  exact hsCone_sum c hc (fun v => toRatVec v) fun v hv => hsCone_gen (h hv)

theorem mem_face_of_add_mem {σ₁ ρ : Finset (Fin d → ℤ)}
    (hi : LinearIndependent ℚ (fun v : (σ₁ : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ))) (hρ : ρ ⊆ σ₁)
    {y z : Fin d → ℚ} (hy : y ∈ rationalCone σ₁) (hz : z ∈ rationalCone σ₁) (hyz : y + z ∈ rationalCone ρ) : y ∈ rationalCone ρ := by
  obtain ⟨c, hc, rfl⟩ := hy
  obtain ⟨e, he, rfl⟩ := hz
  obtain ⟨f, hf, hyz'⟩ := hyz
  rw [Fintype.linearIndependent_iff] at hi
  have h3 : ∑ v ∈ σ₁, (if v ∈ ρ then f v else 0) • (fun i => ((v i : ℤ) : ℚ)) =
      ∑ v ∈ ρ, f v • (fun i => ((v i : ℤ) : ℚ)) := by
    simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hρ]
  have hsum' : ∑ v ∈ σ₁, (c v + e v - if v ∈ ρ then f v else 0) • (fun i => ((v i : ℤ) : ℚ)) = 0 := by
    simp only [sub_smul, add_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h3, hyz', sub_self]
  have key : ∀ v ∈ σ₁, v ∉ ρ → c v = 0 := by
    intro v hv hvρ
    have := hi (fun v => c v + e v - if (v : Fin d → ℤ) ∈ ρ then f v else 0)
      ((Finset.sum_finset_coe (fun v => (c v + e v - if v ∈ ρ then f v else 0) •
        (fun i => ((v i : ℤ) : ℚ))) σ₁).trans hsum') ⟨v, hv⟩
    simp only [hvρ, if_false, sub_zero] at this
    linarith [hc v, he v]
  refine ⟨c, hc, ?_⟩
  exact (Finset.sum_subset hρ fun v hv hvρ => by rw [key v hv hvρ, zero_smul]).symm

end

variable {m : ℕ}

private theorem hsProjRat_sum {τ : Finset (Fin (m + 1) → ℤ)} (c : (Fin (m + 1) → ℤ) → ℚ) :
    projRat (∑ v ∈ τ, c v • fun i => ((v i : ℤ) : ℚ)) = ∑ v ∈ τ, c v • projRat (toRatVec v) := by
  ext i
  simp [projRat, toRatVec, Finset.sum_apply]

theorem projection_cone_subset {τ : Finset (Fin (m + 1) → ℤ)} {C : Finset (Fin m → ℤ)}
    (h : ∀ v ∈ τ, projRat (toRatVec v) ∈ rationalCone C) : projRat '' rationalCone τ ⊆ rationalCone C := by
  rintro _ ⟨x, ⟨c, hc, rfl⟩, rfl⟩
  rw [hsProjRat_sum]
  exact hsCone_sum c hc _ h

theorem exists_cone_over {S : SimplicialFan (m + 1)} {Δ₀ : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} (hF : IsProjectiveToricCobordism S Δ₀ F)
    {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones) (hne : σ₀.Nonempty) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ S.support) (hxp : projRat x ∈ rationalCone σ₀) :
    ∃ T ∈ S.cones, x ∈ rationalCone T ∧ projRat '' rationalCone T ⊆ rationalCone σ₀ ∧ T.card = σ₀.card + 1 := by
  obtain ⟨σ, hσ, hxσ⟩ : ∃ σ ∈ S.cones, x ∈ rationalCone σ := by
    simpa [SimplicialFan.support] using hx
  obtain ⟨σ₁, hσ₁, hover⟩ := hF.lies_over σ hσ
  obtain ⟨c, hc, hxc⟩ := hxσ
  have hgen : ∀ v ∈ σ, projRat (toRatVec v) ∈ rationalCone σ₁ := fun v hv =>
    hover ⟨toRatVec v, hsCone_gen hv, rfl⟩
  have hpx : projRat x = ∑ v ∈ σ, c v • projRat (toRatVec v) := by
    rw [hxc, hsProjRat_sum]
  have hint : projRat x ∈ rationalCone (σ₀ ∩ σ₁) := by
    rw [← Δ₀.cone_inter σ₀ hσ₀ σ₁ hσ₁]
    exact ⟨hxp, hpx ▸ hsCone_sum c hc _ hgen⟩
  have hpos : ∀ v ∈ σ, c v ≠ 0 → projRat (toRatVec v) ∈ rationalCone σ₀ := by
    intro v hv hcv
    have hsplit : c v • projRat (toRatVec v) + ∑ w ∈ σ.erase v, c w • projRat (toRatVec w) = projRat x :=
      (Finset.add_sum_erase σ (fun w => c w • projRat (toRatVec w)) hv).trans hpx.symm
    have hface := mem_face_of_add_mem (regularFan_linearIndependent Δ₀ hσ₁) Finset.inter_subset_right
      (hsCone_smul (hc v) (hgen v hv))
      (hsCone_sum c hc _ fun w hw => hgen w (Finset.mem_of_mem_erase hw))
      (hsplit ▸ hint)
    have h2 := hsCone_mono Finset.inter_subset_left hface
    have h3 := hsCone_smul (inv_nonneg.mpr (hc v)) h2
    rwa [smul_smul, inv_mul_cancel₀ hcv, one_smul] at h3
  have hρS : σ.filter (fun v => c v ≠ 0) ∈ S.cones := S.subset_mem σ hσ _ (Finset.filter_subset _ _)
  have hxρ : x ∈ rationalCone (σ.filter fun v => c v ≠ 0) := by
    refine ⟨c, hc, ?_⟩
    rw [hxc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · simp [not_not.mp h]
  have hproj : projRat '' rationalCone (σ.filter fun v => c v ≠ 0) ⊆ rationalCone σ₀ :=
    projection_cone_subset fun v hv => by
      rw [Finset.mem_filter] at hv
      exact hpos v hv.1 hv.2
  obtain ⟨T, hT, hsub, hTover, hTcard⟩ := hF.exists_full_cone_over σ₀ hσ₀ hne _ hρS hproj
  exact ⟨T, hT, hsCone_mono hsub hxρ, hTover, hTcard⟩

theorem exists_linear_of_mem_support {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} (hc : IsToricCobordism S Δ Δ')
    (hF : IsProjectiveToricCobordism S Δ₀ F) {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ S.support) (hxp : projRat x ∈ rationalCone σ₀) :
    ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, F x = ℓ x ∧ ∀ y ∈ S.support, projRat y ∈ rationalCone σ₀ → F y ≤ ℓ y := by
  rcases σ₀.eq_empty_or_nonempty with h0 | hne
  · subst h0
    obtain ⟨σ, hσ, hxσ⟩ : ∃ σ ∈ S.cones, x ∈ rationalCone σ := by
      simpa [SimplicialFan.support] using hx
    obtain ⟨ℓ, hℓ⟩ := hF.linear_on_cones σ hσ
    have hzero : ∀ z ∈ S.support, projRat z ∈ rationalCone (∅ : Finset (Fin m → ℤ)) → z = 0 := by
      intro z hz hzp
      obtain ⟨τ, hτ, hzτ⟩ : ∃ τ ∈ S.cones, z ∈ rationalCone τ := by
        simpa [SimplicialFan.support] using hz
      have hp : projRat z = 0 := by
        obtain ⟨c, -, hcz⟩ := hzp
        simpa using hcz
      have hneg : projRat z = -projRat (0 : Fin (m + 1) → ℚ) := by
        rw [hp]
        ext i
        simp [projRat]
      exact (hc.eq_zero_of_projRat_eq_neg τ hτ z hzτ 0 (hsCone_zero τ) hneg).1
    refine ⟨ℓ, hℓ x hxσ, fun y hy hyp => ?_⟩
    have hyx : y = x := (hzero y hy hyp).trans (hzero x hx hxp).symm
    subst hyx
    exact (hℓ _ hxσ).le
  · obtain ⟨T, hT, hxT, hTover, hTcard⟩ := exists_cone_over hF hσ₀ hne hx hxp
    obtain ⟨ℓ, hℓ⟩ := hF.supporting_linear σ₀ hσ₀ T hT hTover hTcard
    exact ⟨ℓ, ((hℓ x hx hxp).2).mpr hxT, fun y hy hyp => (hℓ y hy hyp).1⟩

theorem heightShiftedFunction_concave {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} (a : ℚ)
    (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones)
    {x y : Fin (m + 1) → ℚ} (hx : x ∈ S.support) (hxp : projRat x ∈ rationalCone σ₀) (hy : y ∈ S.support)
    (hyp : projRat y ∈ rationalCone σ₀) {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t • x + (1 - t) • y ∈ S.support ∧ projRat (t • x + (1 - t) • y) ∈ rationalCone σ₀ ∧
      t * heightShiftedFunction F a x + (1 - t) * heightShiftedFunction F a y ≤ heightShiftedFunction F a (t • x + (1 - t) • y) := by
  have hconv := hF.convex_support_over σ₀ hσ₀
  have hz : t • x + (1 - t) • y ∈ S.support ∩ projRat ⁻¹' rationalCone σ₀ :=
    hconv ⟨hx, hxp⟩ ⟨hy, hyp⟩ h0 (by linarith) (by ring)
  refine ⟨hz.1, hz.2, ?_⟩
  obtain ⟨ℓ, hℓz, hℓ⟩ := exists_linear_of_mem_support hc hF hσ₀ hz.1 hz.2
  have hFx := hℓ x hx hxp
  have hFy := hℓ y hy hyp
  have hlin : ℓ (t • x + (1 - t) • y) = t * ℓ x + (1 - t) * ℓ y := by
    simp [map_add, map_smul, smul_eq_mul]
  have hh : heightCoord (t • x + (1 - t) • y) = t * heightCoord x + (1 - t) * heightCoord y := by
    simp [heightCoord, smul_eq_mul]
  simp only [heightShiftedFunction]
  rw [hh, hℓz, hlin]
  have h1' : 0 ≤ 1 - t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hFx h0, mul_le_mul_of_nonneg_left hFy h1']

end Desingularization.WeakFactorization.Fans.CobordismSlice
