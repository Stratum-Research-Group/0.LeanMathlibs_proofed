import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Invariant.ReductionLemma
import LargeCharacteristic.Invariant.SpecialisationParameters
import LargeCharacteristic.Invariant.SpecialisationSetting
import LargeCharacteristic.Invariant.SpecialisationUniversal
import LargeCharacteristic.LimitLemma.SettingFacts

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open MvPowerSeries LimitLemma
open scoped ENNReal

universe u

section Translate

variable {V ι : Type*} [CommRing V]

def specTranslate (F : MonicSystem V ι) (c : ι → V) : MonicSystem V ι where
  deg := F.deg
  f i := Polynomial.taylor (c i) (F.f i)
  monic i := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_taylor,
      Polynomial.coeff_taylor_natDegree]
    exact F.monic i
  natDegree_eq i := by rw [Polynomial.natDegree_taylor, F.natDegree_eq i]
  deg_pos := F.deg_pos

theorem specTranslate_map {V' : Type*} [CommRing V'] [Nontrivial V'] (F : MonicSystem V ι)
    (c : ι → V) (φ : V →+* V') :
    (specTranslate F c).map φ = specTranslate (F.map φ) (fun i => φ (c i)) := by
  unfold specTranslate MonicSystem.map
  congr 1
  funext i
  exact Polynomial.map_taylor _ _ _

variable {σ k : Type*} [Fintype σ] [Field k]

theorem specTranslate_admissible_iff (F : MonicSystem (MvPowerSeries σ k) ι)
    (c d : ι → MvPowerSeries σ k) (v : Centre σ k) :
    (specTranslate F c).Admissible d v ↔ F.Admissible (d + c) v := by
  simp only [Admissible, specTranslate, Polynomial.taylor_taylor, Pi.add_apply]

theorem specTranslate_inv {N : ℕ} (F : MonicSystem (MvPowerSeries σ k) ι)
    (c : ι → MvPowerSeries σ k) (g : Gauge N) : (specTranslate F c).inv g = F.inv g := by
  apply le_antisymm
  · refine le_iInf₂ fun d v => le_iInf fun h => ?_
    have h' : (specTranslate F c).Admissible (d - c) v := by
      rw [specTranslate_admissible_iff]
      simpa using h
    exact (specTranslate F c).inv_le g h'
  · refine le_iInf₂ fun d v => le_iInf fun h => ?_
    exact F.inv_le g ((specTranslate_admissible_iff F c d v).1 h)

end Translate

section ParametersOfB

variable {τ ρ κ K : Type*} [Fintype τ] [Fintype ρ] [Field κ] [Field K]

def specLinIdeal (W : Submodule K (ρ → K)) : Ideal (MvPowerSeries ρ K) where
  carrier := {x | x ∈ seriesMaximalIdeal ρ K ∧ linearPart x ∈ W}
  add_mem' {x y} hx hy := by
    refine ⟨Ideal.add_mem _ hx.1 hy.1, ?_⟩
    rw [← linearPartMap_apply, map_add]
    exact W.add_mem hx.2 hy.2
  zero_mem' := ⟨Ideal.zero_mem _, by
    rw [← linearPartMap_apply, map_zero]
    exact W.zero_mem⟩
  smul_mem' c x hx := by
    refine ⟨Ideal.mul_mem_left _ _ hx.1, ?_⟩
    show linearPart (c * x) ∈ W
    rw [specParams_linearPart_mul _ _ (mem_seriesMaximalIdeal.1 hx.1)]
    exact W.smul_mem _ hx.2

theorem specAsm_span_top {σ k : Type*} [Fintype σ] [Field k] (q : Ideal (MvPowerSeries σ k))
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ) (hθq : ∀ a ∈ q, θ a ∈ seriesMaximalIdeal τ κ)
    (β : MvPowerSeries τ κ →+* MvPowerSeries ρ K)
    (hβ : ∀ y ∈ seriesMaximalIdeal τ κ, β y ∈ seriesMaximalIdeal ρ K)
    {Y : τ → MvPowerSeries τ κ} (hY : IsParameters Y) {ℓ : MvPowerSeries ρ K}
    (hℓ : ℓ ∈ seriesMaximalIdeal ρ K)
    (hgen : ∀ i : ρ, (X i : MvPowerSeries ρ K) ∈
      Ideal.span ((β.comp θ) '' (q : Set (MvPowerSeries σ k))) ⊔ Ideal.span {ℓ}) :
    Submodule.span K (Set.range fun o : Option τ => linearPart (o.elim ℓ fun t => β (Y t))) = ⊤ := by
  classical
  set W := Submodule.span K (Set.range fun o : Option τ => linearPart (o.elim ℓ fun t => β (Y t)))
  have hcard : Fintype.card τ = Module.finrank κ (τ → κ) := by
    rw [Module.finrank_fintype_fun_eq_card]
  have hspanY : ∀ x : τ → κ, x ∈ Submodule.span κ (Set.range fun t => linearPart (Y t)) := by
    rcases isEmpty_or_nonempty τ with hτ | hτ
    · intro x
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    · rw [hY.linearIndependent.span_eq_top_of_card_eq_finrank hcard]
      exact fun _ => Submodule.mem_top
  have hsq : ∀ z ∈ seriesMaximalIdeal τ κ ^ 2, β z ∈ seriesMaximalIdeal ρ K ^ 2 := by
    intro z hz
    have : Ideal.map β (seriesMaximalIdeal τ κ ^ 2) ≤ seriesMaximalIdeal ρ K ^ 2 := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun y hy => Ideal.mem_comap.2 (hβ y hy)) 2
    exact this (Ideal.mem_map_of_mem _ hz)
  have h1 : ∀ y ∈ seriesMaximalIdeal τ κ, β y ∈ specLinIdeal W := by
    intro y hy
    refine ⟨hβ y hy, ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun κ).1
      (hspanY (linearPart y))
    have hsum : linearPart y = ∑ t, c t • linearPart (Y t) := hc.symm
    let z := y - ∑ t, C (c t) * Y t
    have hz : z ∈ seriesMaximalIdeal τ κ ^ 2 := by
      refine specParams_mem_sq_of_linearPart_eq_zero ?_ ?_
      · have hs : ∑ t, C (c t) * Y t ∈ seriesMaximalIdeal τ κ :=
          Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (hY.mem_maximalIdeal t)
        exact mem_seriesMaximalIdeal.1 (Ideal.sub_mem _ hy hs)
      · show linearPart (y - ∑ t, C (c t) * Y t) = 0
        rw [← linearPartMap_apply, map_sub, map_sum]
        simp only [linearPartMap_apply, specParams_linearPart_C_mul]
        rw [← hsum, sub_self]
    have hyz : y = ∑ t, C (c t) * Y t + z := by simp [z]
    have hlz := specParams_linearPart_eq_zero_of_mem_sq (hsq z hz)
    rw [hyz, map_add, map_sum, ← linearPartMap_apply, map_add, map_sum]
    simp only [linearPartMap_apply, map_mul]
    rw [hlz, add_zero]
    refine W.sum_mem fun t _ => ?_
    rw [specParams_linearPart_mul _ _ (mem_seriesMaximalIdeal.1 (hβ _ (hY.mem_maximalIdeal t)))]
    exact W.smul_mem _ (Submodule.subset_span ⟨some t, rfl⟩)
  have h2 : Ideal.span ((β.comp θ) '' (q : Set (MvPowerSeries σ k))) ⊔ Ideal.span {ℓ} ≤
      specLinIdeal W := by
    refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨a, ha, rfl⟩
      exact h1 _ (hθq a ha)
    · rintro _ rfl
      exact ⟨hℓ, Submodule.subset_span ⟨none, rfl⟩⟩
  rw [eq_top_iff, ← (Pi.basisFun K ρ).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply, ← linearPart_X]
  exact (h2 (hgen i)).2

end ParametersOfB

section CentreOfB

variable {τ ρ κ K : Type*} [Fintype τ] [Fintype ρ] [Field κ] [Field K]

def specCentreB (β : MvPowerSeries τ κ →+* MvPowerSeries ρ K) (v : Centre τ κ)
    (ℓ : MvPowerSeries ρ K) (e : ρ ≃ Option τ)
    (hpar : IsParameters fun i => (e i).elim ℓ fun t => β (v.Y t)) : Centre ρ K :=
  ⟨fun i => (e i).elim ℓ fun t => β (v.Y t), fun i => (e i).elim 0 fun t => v.w t, hpar,
    fun i => by cases h : e i <;> simp [v.nonneg]⟩

theorem specCentreB_ideal (β : MvPowerSeries τ κ →+* MvPowerSeries ρ K) (v : Centre τ κ)
    (ℓ : MvPowerSeries ρ K) (e : ρ ≃ Option τ)
    (hpar : IsParameters fun i => (e i).elim ℓ fun t => β (v.Y t)) (a : ℝ) {x : MvPowerSeries τ κ}
    (hx : x ∈ v.ideal a) : β x ∈ (specCentreB β v ℓ e hpar).ideal a := by
  classical
  set CB := specCentreB β v ℓ e hpar
  have hle : v.ideal a ≤ (CB.ideal a).comap β := by
    rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    let b' : ρ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (e i).elim 0 fun t => b t)
    have hw : exponentWeight CB.w b' = exponentWeight v.w b := by
      unfold exponentWeight
      rw [Fintype.sum_equiv e _ (fun o => ((o.elim 0 fun t => b t : ℕ) : ℝ) *
        o.elim 0 fun t => v.w t) (fun i => by simp [b', CB, specCentreB]), Fintype.sum_option]
      simp
    have hm : familyMonomial CB.Y b' = β (familyMonomial v.Y b) := by
      unfold familyMonomial
      rw [Fintype.prod_equiv e _ (fun o => (o.elim ℓ fun t => β (v.Y t)) ^ (o.elim 0 fun t => b t))
        (fun i => by simp [b', CB, specCentreB]), Fintype.prod_option, map_prod]
      simp
    rw [← hm]
    exact CB.familyMonomial_mem_ideal (by rw [hw]; exact hb)
  exact hle hx

theorem specCentreB_psi {N : ℕ} (g : Gauge N) (β : MvPowerSeries τ κ →+* MvPowerSeries ρ K)
    (v : Centre τ κ) (ℓ : MvPowerSeries ρ K) (e : ρ ≃ Option τ)
    (hpar : IsParameters fun i => (e i).elim ℓ fun t => β (v.Y t))
    (hτ : Fintype.card τ + 1 ≤ N) : g.psi (specCentreB β v ℓ e hpar).w = g.psi v.w := by
  have h : (specCentreB β v ℓ e hpar).w = (fun o : Option τ => o.elim 0 v.w) ∘ e := by
    funext i
    simp only [specCentreB, Function.comp_apply]
  rw [h, g.psi_comp_equiv, transport_psi_option_zero g hτ]

theorem specAsm_admissible_map {ι : Type*} {G : MonicSystem (MvPowerSeries τ κ) ι}
    {c : ι → MvPowerSeries τ κ} {v : Centre τ κ} (h : G.Admissible c v)
    (β : MvPowerSeries τ κ →+* MvPowerSeries ρ K) (C' : Centre ρ K)
    (hI : ∀ a x, x ∈ v.ideal a → β x ∈ C'.ideal a) (hw : ∀ i, C'.w i ≤ 1) :
    (G.map β).Admissible (fun i => β (c i)) C' := by
  refine ⟨hw, fun i l hl1 hl => ?_⟩
  simp only [map_f, map_deg] at hl ⊢
  rw [← Polynomial.map_taylor, Polynomial.coeff_map]
  exact hI _ _ (h.2 i l hl1 hl)

end CentreOfB

section Main

variable {p N : ℕ} [Fact p.Prime] {σ τ ι : Type*} {k κ : Type u} [Fintype σ] [Fintype τ]
  [Field k] [CharP k p] [Field κ] [CharP κ p]

theorem specAsm_red_comp_lamMap (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k) :
    S.red.comp (specLamMap S j₀) =
      (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom.comp (MvPowerSeries.map j₀) := by
  apply RingHom.ext
  intro x
  have hc : (PowerSeries.constantCoeff (R := S.k)).comp ((PowerSeries.C (R := S.k)).comp j₀) = j₀ := by
    ext a
    simp
  change MvPowerSeries.map (PowerSeries.constantCoeff (R := S.k))
      (rename (Fintype.equivFin σ) (MvPowerSeries.map ((PowerSeries.C (R := S.k)).comp j₀) x)) =
    rename (Fintype.equivFin σ) (MvPowerSeries.map j₀ x)
  rw [← rename_map, ← RingHom.comp_apply (MvPowerSeries.map _) (MvPowerSeries.map _),
    ← MvPowerSeries.map_comp, hc]

set_option maxHeartbeats 1000000 in
theorem specAsm_setup [NeZero N] [Finite ι] (F : MonicSystem (MvPowerSeries σ k) ι)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ + 1 ≤ N)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q)
    {c : ι → MvPowerSeries τ κ} {v : Centre τ κ} (hadm : (F.map θ).Admissible c v) :
    ∃ (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k) (κc : ι → S.Lam) (c'' : ι → S.BB),
      IsPSeparable p j₀ ∧
      (∀ x ∉ q, constantCoeff (S.io (specLamMap S j₀ x)) ≠ 0) ∧
      ((specTranslate (F.map (specLamMap S j₀)) κc).map S.red).IsWeierstrass ∧
      ((specTranslate (F.map (specLamMap S j₀)) κc).map S.io).Admissible c'' S.centre ∧
      (∀ i, S.centre.w i ≤ 1) ∧ g.psi S.centre.w = g.psi v.w ∧
      ((specTranslate (F.map (specLamMap S j₀)) κc).map S.red).inv g = F.inv g := by
  classical
  obtain ⟨S, j₀, hj₀, hρq, hρu, hℓ, hgen⟩ := specSetting_exists (p := p) q hq z hz hinj hfin hG
  obtain ⟨β, hβθ, hβm, -⟩ := specUniv_exists q θ hθ (S.io.comp (specLamMap S j₀)) hρq hρu
  have hθq : ∀ a ∈ q, θ a ∈ seriesMaximalIdeal τ κ := fun a ha => by
    rw [← hθ.1] at ha
    exact ha
  have hcard₁ : Fintype.card τ + 1 ≤ Fintype.card σ :=
    specParams_card_add_one_le q hq θ hθ.1 (hθ.2 2).1
  set ℓ : S.BB := S.io (C (PowerSeries.X (R := S.k)) - specLamMap S j₀ z) with hℓdef
  have hgen' : ∀ i, (X i : S.BB) ∈
      Ideal.span ((β.comp θ) '' (q : Set (MvPowerSeries σ k))) ⊔ Ideal.span {ℓ} := by
    intro i
    rw [hβθ, RingHom.coe_comp, Set.image_comp]
    exact hgen i
  have hspan := specAsm_span_top q θ hθq β hβm v.isParameters hℓ hgen'
  have hcardeq : Fintype.card (Option τ) = Fintype.card (Fin (Fintype.card σ)) := by
    have h1 : Fintype.card (Fin (Fintype.card σ)) ≤ Fintype.card (Option τ) := by
      have h2 := finrank_range_le_card (R := S.K')
        (fun o : Option τ => linearPart (o.elim ℓ fun t => β (v.Y t)))
      have h3 : Module.finrank S.K' (Submodule.span S.K'
          (Set.range fun o : Option τ => linearPart (o.elim ℓ fun t => β (v.Y t)))) =
          Fintype.card (Fin (Fintype.card σ)) := by
        rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card]
      exact h3 ▸ h2
    rw [Fintype.card_option, Fintype.card_fin] at h1 ⊢
    omega
  let e : Fin (Fintype.card σ) ≃ Option τ := (Fintype.equivOfCardEq hcardeq).symm
  have hli : LinearIndependent S.K'
      (fun o : Option τ => linearPart (o.elim ℓ fun t => β (v.Y t))) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan])
      (by rw [hcardeq, Module.finrank_fintype_fun_eq_card])
  have hpar : IsParameters fun i => (e i).elim ℓ fun t => β (v.Y t) := by
    refine ⟨fun i => ?_, hli.comp e e.injective⟩
    rcases h : e i with _ | t
    · simpa [h] using hℓ
    · simpa [h] using hβm _ (v.isParameters.mem_maximalIdeal t)
  set CB := specCentreB β v ℓ e hpar with hCB
  have hCBw : ∀ i, CB.w i ≤ 1 := by
    intro i
    show (e i).elim 0 (fun t => v.w t) ≤ 1
    rcases e i with _ | t
    · exact zero_le_one
    · exact hadm.1 t
  let S' : Setting.{u} p (Fintype.card σ) := { S with centre := CB }
  have hio : S'.io = S.io := by
    have h := Setting.io_isExpansion S'
    exact Setting.isExpansion_eq S ⟨h.apply_C, h.apply_X, h.isIntegral_coeff⟩
      (Setting.io_isExpansion S)
  let F' : MonicSystem S.Lam ι := F.map (specLamMap S j₀)
  have hF'io : F'.map S'.io = (F.map θ).map β := by
    simp only [F', map_map]
    rw [hβθ, hio]
  have hadm' : (F'.map S'.io).Admissible (fun i => β (c i)) S'.centre := by
    rw [hF'io]
    exact specAsm_admissible_map hadm β CB (fun a x hx => specCentreB_ideal β v ℓ e hpar a hx) hCBw
  choose cb hcb using fun i => reduction_eq_pow_mod_maximalIdeal S' F' (fun i => β (c i)) hadm' i
  let κc : ι → S.Lam := fun i => C (PowerSeries.C (R := S.k) (cb i))
  let F'' : MonicSystem S.Lam ι := specTranslate F' κc
  have hπ : (MvPowerSeries.constantCoeff (σ := Fin (Fintype.card σ)) (R := S.k)).comp S.red =
      (PowerSeries.constantCoeff (R := S.k)).comp MvPowerSeries.constantCoeff := by
    ext x
    simp [Setting.red, MvPowerSeries.constantCoeff_map]
  have hW : (F''.map S'.red).IsWeierstrass := by
    intro i
    show ((Polynomial.taylor (κc i) (F'.f i)).map S.red).map MvPowerSeries.constantCoeff =
      Polynomial.X ^ F'.deg
    rw [Polynomial.map_map, hπ, Polynomial.map_taylor, hcb i]
    simp [κc]
  have hadm'' : (F''.map S'.io).Admissible (fun i => β (c i) - S.io (κc i)) S'.centre := by
    rw [specTranslate_map, specTranslate_admissible_iff]
    convert hadm' using 1
    funext i
    simp [hio]
  have hred : F''.map S'.red = specTranslate ((F.map (MvPowerSeries.map j₀)).map
      (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom) (fun i => S.red (κc i)) := by
    rw [specTranslate_map]
    change specTranslate (F'.map S.red) (fun i => S.red (κc i)) = _
    apply congrArg (fun G => specTranslate G (fun i => S.red (κc i)))
    simp only [F', map_map]
    rw [← specAsm_red_comp_lamMap]
  have hinv : (F''.map S'.red).inv g = F.inv g := by
    rw [hred, specTranslate_inv, inv_map_ringEquiv _ _ (Fintype.equivFin σ),
      F.inv_map_of_isPSeparable g hg (by omega) j₀ hj₀]
  refine ⟨S', j₀, κc, fun i => β (c i) - S.io (κc i), hj₀, fun x hx => ?_, hW, hadm'', hCBw,
    specCentreB_psi g β v ℓ e hpar (by omega), hinv⟩
  rw [hio]
  exact hρu x hx

theorem specAsm_inv_le_of_coords [NeZero N] [Finite ι] (F : MonicSystem (MvPowerSeries σ k) ι)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ + 1 ≤ N)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q) :
    F.inv g ≤ (F.map θ).inv g := by
  refine le_iInf₂ fun c v => le_iInf fun hadm => ?_
  obtain ⟨S, j₀, κc, c'', -, -, hW, hadm'', -, hpsi, hinv⟩ :=
    specAsm_setup F g hg hσ q hq θ hθ z hz hinj hfin hG hadm
  have hLL : ((specTranslate (F.map (specLamMap S j₀)) κc).map S.red).inv g ≤
      ENNReal.ofReal (g.psi S.centre.w) := by
    rcases reduction_alternative g hg (by omega) S _ hW _ hadm'' with
      hlt | ⟨Xc, -, -, -, ĉ, -, -, ⟨V, -, hVw, hVadm⟩, -⟩
    · exact hlt.le
    · exact (((specTranslate (F.map (specLamMap S j₀)) κc).map S.red).inv_le g hVadm).trans_eq
        (by rw [hVw])
  rw [← hinv, ← hpsi]
  exact hLL

include p in

theorem specAsm_reduce (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n)) :
    ∃ (α : MvPowerSeries σ k ≃+* MvPowerSeries σ k) (z : MvPowerSeries σ k)
      (hz : constantCoeff z = 0),
      ringKrullDim (MvPowerSeries σ k ⧸ q.comap α.toRingHom) = 1 ∧
      ((seriesMaximalIdeal τ κ).comap (θ.comp α.toRingHom) = q.comap α.toRingHom ∧ ∀ n : ℕ,
        (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q.comap α.toRingHom ∧
          (θ.comp α.toRingHom) s * y - (θ.comp α.toRingHom) a ∈ seriesMaximalIdeal τ κ ^ n) ∧
        ∀ a : MvPowerSeries σ k, ((θ.comp α.toRingHom) a ∈ seriesMaximalIdeal τ κ ^ n ↔
          ∃ s ∉ q.comap α.toRingHom, s * a ∈ (q.comap α.toRingHom) ^ n)) ∧
      Function.Injective ((Ideal.Quotient.mk (q.comap α.toRingHom)).comp (specZMap z hz)) ∧
      ((Ideal.Quotient.mk (q.comap α.toRingHom)).comp (specZMap z hz)).Finite ∧
      ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
        (G.map (specZMap z hz)).eval (X s) ∈ q.comap α.toRingHom ∧
        (G.derivative.map (specZMap z hz)).eval (X s) ∉ q.comap α.toRingHom := by
  classical
  obtain ⟨α, z, hz, hinj, hfin, hG⟩ := specCG_exists (p := p) q hq
  set q₁ := q.comap α.toRingHom with hq₁def
  have hq₁map : q₁.map α.toRingHom = q := Ideal.map_comap_of_surjective _ α.surjective q
  have hq₁ : ringKrullDim (MvPowerSeries σ k ⧸ q₁) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv q₁ q α hq₁map.symm), hq]
  have hcm : ∀ I : Ideal (MvPowerSeries σ k), I.comap α.toRingHom = I.map α.symm.toRingHom :=
    fun I => (Ideal.map_symm (f := α)).symm
  have hpow : ∀ n : ℕ, q₁ ^ n = (q ^ n).comap α.toRingHom := fun n => by
    rw [hq₁def, hcm, hcm, Ideal.map_pow]
  refine ⟨α, z, hz, hq₁, ⟨?_, fun n => ⟨fun y => ?_, fun a => ?_⟩⟩, hinj, hfin, hG⟩
  · show Ideal.comap (θ.comp α.toRingHom) _ = Ideal.comap α.toRingHom q
    rw [← Ideal.comap_comap, hθ.1]
  · obtain ⟨a, s, hs, h⟩ := (hθ.2 n).1 y
    refine ⟨α.symm a, α.symm s, ?_, ?_⟩
    · rw [Ideal.mem_comap]
      simpa using hs
    · simpa using h
  · rw [← hq₁def, hpow]
    constructor
    · intro h
      obtain ⟨s, hs, hsa⟩ := ((hθ.2 n).2 (α a)).1 h
      refine ⟨α.symm s, ?_, ?_⟩
      · rw [Ideal.mem_comap]
        simpa using hs
      · rw [Ideal.mem_comap]
        simpa using hsa
    · rintro ⟨s, hs, hsa⟩
      rw [Ideal.mem_comap, map_mul] at hsa
      rw [Ideal.mem_comap] at hs
      exact ((hθ.2 n).2 (α a)).2 ⟨α s, hs, hsa⟩

theorem specAsm_inv_le [NeZero N] [Finite ι] (F : MonicSystem (MvPowerSeries σ k) ι)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ + 1 ≤ N)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n)) :
    F.inv g ≤ (F.map θ).inv g := by
  obtain ⟨α, z, hz, hq₁, hθ₁, hinj, hfin, hG⟩ := specAsm_reduce (p := p) q hq θ hθ
  have hF : (F.map α.symm.toRingHom).map (θ.comp α.toRingHom) = F.map θ := by
    rw [map_map]
    congr 1
    ext x
    simp
  have hFinv : (F.map α.symm.toRingHom).inv g = F.inv g :=
    F.inv_map_ringEquiv α.symm (Equiv.refl σ) g
  rw [← hFinv, ← hF]
  exact specAsm_inv_le_of_coords (F.map α.symm.toRingHom) g hg hσ (q.comap α.toRingHom) hq₁
    (θ.comp α.toRingHom) hθ₁ z hz hinj hfin hG

end Main

section Equality

theorem specAsm_ideal_le_plusIdeal {ρ K : Type*} [Fintype ρ] [Field K] (C' : Centre ρ K) {a : ℝ}
    (ha : 0 < a) : C'.ideal a ≤ C'.plusIdeal := by
  classical
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨s, hbs, hws⟩ : ∃ s, b s ≠ 0 ∧ 0 < C'.w s := by
    by_contra hc
    push Not at hc
    have : exponentWeight C'.w b ≤ 0 := by
      unfold exponentWeight
      refine Finset.sum_nonpos fun s _ => ?_
      by_cases h : b s = 0
      · simp [h]
      · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hc s h)
    linarith
  unfold familyMonomial
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  refine Ideal.mul_mem_right _ _ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hbs
  rw [hm, pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, hws, rfl⟩)

theorem specAsm_extendVar_eq_rename {ρ K : Type*} [Finite ρ] [Field K] (x : MvPowerSeries ρ K) :
    extendVar ρ K x = MvPowerSeries.rename (Function.Embedding.some : ρ ↪ Option ρ) x := by
  rw [MvPowerSeries.rename_eq_subst, extendVar, MvPowerSeries.coe_substAlgHom]
  rfl

variable {p N : ℕ} [Fact p.Prime] {σ τ ι : Type*} {k κ : Type u} [Fintype σ] [Fintype τ]
  [Field k] [CharP k p] [Field κ] [CharP κ p]

theorem specAsm_lamEquiv_comp (S : Setting.{u} p (Fintype.card σ)) (j₀ : k →+* S.k)
    (eΛ : MvPowerSeries (Fin (Fintype.card σ)) (PowerSeries S.k) ≃+*
      MvPowerSeries (Option (Fin (Fintype.card σ))) S.k)
    (heΛ : ∀ (g : MvPowerSeries (Fin (Fintype.card σ)) (PowerSeries S.k))
      (d : Option (Fin (Fintype.card σ)) →₀ ℕ),
      coeff d (eΛ g) = PowerSeries.coeff (d none) (coeff d.some g)) :
    eΛ.toRingHom.comp (specLamMap S j₀) = (extendVar (Fin (Fintype.card σ)) S.k).toRingHom.comp
      ((renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom.comp (MvPowerSeries.map j₀)) := by
  classical
  apply RingHom.ext
  intro x
  set h := rename (Fintype.equivFin σ) (MvPowerSeries.map j₀ x) with hh
  have hj : specLamMap S j₀ x = MvPowerSeries.map (PowerSeries.C (R := S.k)) h := by
    change rename (Fintype.equivFin σ) (MvPowerSeries.map ((PowerSeries.C (R := S.k)).comp j₀) x) = _
    rw [MvPowerSeries.map_comp, RingHom.comp_apply, rename_map]
  change eΛ (specLamMap S j₀ x) = extendVar (Fin (Fintype.card σ)) S.k h
  rw [hj, specAsm_extendVar_eq_rename]
  ext d
  rw [heΛ, MvPowerSeries.coeff_map, PowerSeries.coeff_C]
  by_cases hd : d none = 0
  · rw [if_pos hd]
    have hdd : d = Finsupp.embDomain Function.Embedding.some d.some := by
      ext o
      cases o with
      | none => simp [hd]
      | some i => simp [Finsupp.some_apply]
    rw [hdd, MvPowerSeries.coeff_embDomain_rename, Finsupp.some_embDomain_some]
  · rw [if_neg hd, MvPowerSeries.coeff_rename_eq_zero]
    rintro ⟨y, rfl⟩
    apply hd
    rw [Finsupp.mapDomain_of_notMem_range]
    simp

end Equality

section EqualityMain

variable {p N : ℕ} [Fact p.Prime] {σ τ ι : Type*} {k κ : Type u} [Fintype σ] [Fintype τ]
  [Field k] [CharP k p] [Field κ] [CharP κ p]

theorem specAsm_isParameters_lam {n : ℕ} (S : Setting.{u} p n)
    (eΛ : MvPowerSeries (Fin n) (PowerSeries S.k) ≃+* MvPowerSeries (Option (Fin n)) S.k)
    (heΛ : ∀ (g : MvPowerSeries (Fin n) (PowerSeries S.k)) (d : Option (Fin n) →₀ ℕ),
      coeff d (eΛ g) = PowerSeries.coeff (d none) (coeff d.some g))
    {Xc : Fin n → S.Lam} (hXc : S.IsCoordinates Xc) :
    IsParameters (fun o : Option (Fin n) => o.elim (X none) fun i => eΛ (Xc i)) := by
  classical
  have hlin : ∀ i j, linearPart (eΛ (Xc i)) (some j) = linearPart (S.red (Xc i)) j := by
    intro i j
    simp only [linearPart, heΛ, Finsupp.some_single_some, Setting.red, MvPowerSeries.coeff_map]
    rw [Finsupp.single_apply, if_neg (by simp)]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hXn : ∀ j, linearPart (X none : MvPowerSeries (Option (Fin n)) S.k) (some j) = 0 := by
    intro j
    simp [linearPart_X]
  have hXnn : linearPart (X none : MvPowerSeries (Option (Fin n)) S.k) none = 1 := by
    simp [linearPart_X]
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none => exact X_mem_seriesMaximalIdeal none
    | some i =>
      have h0 := mem_seriesMaximalIdeal.1 (hXc.mem_maximalIdeal i)
      rw [mem_seriesMaximalIdeal]
      show constantCoeff (eΛ (Xc i)) = 0
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, heΛ]
      simpa [Setting.red, MvPowerSeries.constantCoeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsome : ∀ i, c (some i) = 0 := by
      have h1 : ∑ i, c (some i) • linearPart (S.red (Xc i)) = 0 := by
        funext j
        have := congrFun hc (some j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option,
          Option.elim_none, Option.elim_some, hXn, mul_zero, zero_add, hlin,
          Pi.zero_apply] at this
        simpa [Finset.sum_apply] using this
      exact (Fintype.linearIndependent_iff.1 hXc.linearIndependent) _ h1
    intro o
    cases o with
    | some i => exact hsome i
    | none =>
      have := congrFun hc none
      simpa [Fintype.sum_option, hXnn, hsome] using this

theorem specAsm_mem_of_coords [NeZero N] [Finite ι] (F : MonicSystem (MvPowerSeries σ k) ι)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ + 1 ≤ N)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q)
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (hopt : F.IsOptimal g c v)
    (heq : (F.map θ).inv g = F.inv g) (s : σ) (hs : 0 < v.w s) : v.Y s ∈ q := by
  classical
  have hcard₁ : Fintype.card τ + 1 ≤ Fintype.card σ :=
    specParams_card_add_one_le q hq θ hθ.1 (hθ.2 2).1
  have htop : (F.map θ).inv g ≠ ⊤ := heq ▸ hopt.inv_ne_top
  obtain ⟨c₂, v₂, hopt₂⟩ := (F.map θ).exists_isOptimal g hg (by omega) htop
  obtain ⟨S, j₀, κc, c'', hj₀, hρu, hW, hadm'', hw1, hpsi, hinv⟩ :=
    specAsm_setup F g hg hσ q hq θ hθ z hz hinj hfin hG hopt₂.1
  have hinvF : F.inv g = ENNReal.ofReal (g.psi S.centre.w) := by rw [hpsi, hopt₂.2, heq]
  rcases reduction_alternative g hg (by omega) S _ hW c'' hadm'' with
    hlt | ⟨Xc, hXc, hev, -, ĉ, -, -, -, hcoef⟩
  · exfalso
    rw [hinv, ← hinvF] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨eΛ, heΛ⟩ := specLam_exists_equiv S.k (Fintype.card σ)
  have hparN := specAsm_isParameters_lam S eΛ heΛ hXc
  let Cn : Centre (Option (Fin (Fintype.card σ))) S.k :=
    ⟨fun o => o.elim (X none) fun i => eΛ (Xc i), fun o => o.elim 0 S.centre.w, hparN,
      fun o => by cases o <;> simp [S.centre.nonneg]⟩
  have hpush : ∀ (l : ℕ) (x : S.Lam), x ∈ Ideal.span {h | ∃ b : Fin (Fintype.card σ) →₀ ℕ,
      (l : ℝ) ≤ exponentWeight S.centre.w b ∧ ∏ s, Xc s ^ b s = h} →
      eΛ.toRingHom x ∈ Cn.ideal l := by
    intro l x hx
    have hle : Ideal.span {h | ∃ b : Fin (Fintype.card σ) →₀ ℕ,
        (l : ℝ) ≤ exponentWeight S.centre.w b ∧ ∏ s, Xc s ^ b s = h} ≤
        (Cn.ideal l).comap eΛ.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      have hm : familyMonomial Cn.Y (Finsupp.optionElim 0 b) =
          eΛ.toRingHom (∏ s, Xc s ^ b s) := by
        unfold familyMonomial
        rw [Fintype.prod_option, map_prod]
        simp [Cn]
      rw [← hm]
      refine Cn.familyMonomial_mem_ideal ?_
      unfold exponentWeight at hb ⊢
      rw [Fintype.sum_option]
      simpa [Cn, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some] using hb
    exact hle hx
  set F'' := specTranslate (F.map (specLamMap S j₀)) κc with hF''
  have hadmN : (F''.map eΛ.toRingHom).Admissible (fun i => eΛ.toRingHom (ĉ i)) Cn := by
    refine ⟨fun o => ?_, fun i l hl1 hl => ?_⟩
    · cases o with
      | none => exact zero_le_one
      | some j => exact hw1 j
    · simp only [map_f, map_deg] at hl ⊢
      rw [← Polynomial.map_taylor, Polynomial.coeff_map]
      exact hpush l _ (hcoef i l hl1 hl)
  let Φ : MvPowerSeries σ k →+* MvPowerSeries (Option (Fin (Fintype.card σ))) S.k :=
    (extendVar (Fin (Fintype.card σ)) S.k).toRingHom.comp
      ((renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom.comp (MvPowerSeries.map j₀))
  have hΦ : eΛ.toRingHom.comp (specLamMap S j₀) = Φ := specAsm_lamEquiv_comp S j₀ eΛ heΛ
  have hF''Φ : F''.map eΛ.toRingHom = specTranslate (F.map Φ) (fun i => eΛ.toRingHom (κc i)) := by
    rw [hF'', specTranslate_map, map_map, hΦ]
  rw [hF''Φ, specTranslate_admissible_iff] at hadmN
  have hσ' : Fintype.card σ ≤ N := by omega
  have hn : Fintype.card (Fin (Fintype.card σ)) ≤ N := by simp only [Fintype.card_fin]; omega
  have hn1 : Fintype.card (Fin (Fintype.card σ)) + 1 ≤ N := by simp only [Fintype.card_fin]; omega
  obtain ⟨v1, -, -, hI1, hopt1⟩ := IsOptimal.map_of_isPSeparable F g hg hσ' j₀ hj₀ hopt
  obtain ⟨v2, hopt2, hI2⟩ := IsOptimal.map_ringEquiv (F.map (MvPowerSeries.map j₀))
    (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv (Fintype.equivFin σ) g hopt1
  obtain ⟨v3, -, -, hI3, hopt3⟩ := IsOptimal.extendVar ((F.map (MvPowerSeries.map j₀)).map
    (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom) g hg hn hn1 hopt2
  rw [map_map, map_map] at hopt3
  have hinvΦ : (F.map Φ).inv g = F.inv g := by
    have h1 := inv_extendVar ((F.map (MvPowerSeries.map j₀)).map
      (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom) g hg hn hn1
    rw [map_map, map_map] at h1
    rw [show (F.map Φ).inv g = ((F.map (MvPowerSeries.map j₀)).map
      (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom).inv g from h1,
      inv_map_ringEquiv _ _ (Fintype.equivFin σ), F.inv_map_of_isPSeparable g hg hσ' j₀ hj₀]
  have hψN : g.psi Cn.w = g.psi S.centre.w := transport_psi_option_zero g hn1 S.centre.w
  have hoptN : (F.map Φ).IsOptimal g
      ((fun i => eΛ.toRingHom (ĉ i)) + fun i => eΛ.toRingHom (κc i)) Cn :=
    ⟨hadmN, by rw [hψN, hinvΦ, hinvF]⟩
  have hO : Fintype.card (Option (Fin (Fintype.card σ))) ≤ N := by
    rw [Fintype.card_option]
    exact hn1
  have hpe := IsOptimal.pairEquiv (F.map Φ) g hg hO hopt3 hoptN
  have hI : ∀ a, Cn.ideal a = (v.ideal a).map Φ := by
    intro a
    rw [← hpe.1 a, hI3, hI2, hI1, Ideal.map_map, Ideal.map_map]
    rfl
  have hmem : Φ (v.Y s) ∈ Cn.plusIdeal := by
    apply specAsm_ideal_le_plusIdeal Cn hs
    rw [hI]
    exact Ideal.mem_map_of_mem _ (v.Y_mem_ideal s)
  have hker : Cn.plusIdeal ≤
      RingHom.ker ((MvPowerSeries.constantCoeff).comp (S.io.comp eΛ.symm.toRingHom)) := by
    rw [Centre.plusIdeal, Ideal.span_le]
    rintro _ ⟨o, ho, rfl⟩
    cases o with
    | none =>
      exfalso
      exact lt_irrefl _ (show (0 : ℝ) < 0 from ho)
    | some i =>
      have hwi : 0 < S.centre.w i := ho
      rw [SetLike.mem_coe, RingHom.mem_ker]
      show MvPowerSeries.constantCoeff (S.io (eΛ.symm (eΛ (Xc i)))) = 0
      rw [RingEquiv.symm_apply_apply]
      exact hev i hwi
  have h0 := hker hmem
  rw [RingHom.mem_ker] at h0
  have hΦx : eΛ.symm.toRingHom (Φ (v.Y s)) = specLamMap S j₀ (v.Y s) := by
    rw [← hΦ]
    simp
  change MvPowerSeries.constantCoeff (S.io (eΛ.symm.toRingHom (Φ (v.Y s)))) = 0 at h0
  rw [hΦx] at h0
  by_contra hq'
  exact hρu _ hq' h0

theorem specAsm_plusIdeal_le [NeZero N] [Finite ι] (F : MonicSystem (MvPowerSeries σ k) ι)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ + 1 ≤ N)
    (q : Ideal (MvPowerSeries σ k)) [q.IsPrime] (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (hopt : F.IsOptimal g c v)
    (heq : (F.map θ).inv g = F.inv g) : v.plusIdeal ≤ q := by
  obtain ⟨α, z, hz, hq₁, hθ₁, hinj, hfin, hG⟩ := specAsm_reduce (p := p) q hq θ hθ
  obtain ⟨v', hY', hw', -, hadm'⟩ := F.transport_admissible_ringEquiv α.symm (Equiv.refl σ) hopt.1
  have hF : (F.map α.symm.toRingHom).map (θ.comp α.toRingHom) = F.map θ := by
    rw [map_map]
    congr 1
    ext x
    simp
  have hFinv : (F.map α.symm.toRingHom).inv g = F.inv g :=
    F.inv_map_ringEquiv α.symm (Equiv.refl σ) g
  have hw'' : v'.w = v.w := by
    rw [hw']
    rfl
  have hopt' : (F.map α.symm.toRingHom).IsOptimal g (fun i => α.symm (c i)) v' :=
    ⟨hadm', by rw [hw'', hFinv]; exact hopt.2⟩
  have heq' : ((F.map α.symm.toRingHom).map (θ.comp α.toRingHom)).inv g =
      (F.map α.symm.toRingHom).inv g := by
    rw [hF, hFinv, heq]
  have key := specAsm_mem_of_coords (F.map α.symm.toRingHom) g hg hσ (q.comap α.toRingHom) hq₁
    (θ.comp α.toRingHom) hθ₁ z hz hinj hfin hG hopt' heq'
  rw [Centre.plusIdeal, Ideal.span_le]
  rintro _ ⟨s, hs, rfl⟩
  have h1 := key s (by rw [hw'']; exact hs)
  rw [hY', Ideal.mem_comap] at h1
  simpa using h1

end EqualityMain

end MonicSystem

end LargeCharacteristic
